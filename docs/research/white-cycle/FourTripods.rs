use std::time::Instant;

const N: usize = 12;
const ALL_VERTICES: u16 = (1 << N) - 1;
const PERMUTATIONS: [[u8; 3]; 6] = [
    [1, 2, 3], [1, 3, 2], [2, 1, 3], [2, 3, 1], [3, 1, 2], [3, 2, 1],
];

type Tripods = [[usize; 3]; 4];
type Coloring = [u8; 2 * N];
type Flow = [i32; 2 * N];

#[derive(Clone, Copy)]
struct Outcome {
    rim_white: u32,
    total_white: u32,
    example: (Flow, usize, Flow),
}

fn graph_edges(tripods: &Tripods) -> [(usize, usize); 2 * N] {
    let mut edges = [(0, 0); 2 * N];
    for i in 0..N {
        edges[i] = (i, (i + 1) % N);
    }
    for (branch, leaves) in tripods.iter().enumerate() {
        for &leaf in leaves {
            edges[N + leaf] = (leaf, N + branch);
        }
    }
    edges
}

fn integer_witness(
    edges: &[(usize, usize); 2 * N],
    colors: &[u8; 2 * N],
    deleted: Option<usize>,
) -> [i32; 2 * N] {
    let mut flow = [0; 2 * N];
    for bit in [1u8, 2] {
        let mut remaining = [false; 2 * N];
        for (i, color) in colors.iter().enumerate() {
            remaining[i] = color & bit != 0;
        }
        for first in 0..2 * N {
            if !remaining[first] {
                continue;
            }
            let (start, mut current) = edges[first];
            remaining[first] = false;
            flow[first] += i32::from(bit);
            while current != start {
                let i = edges.iter().enumerate().find_map(|(i, &(a, b))| {
                    (remaining[i] && (a == current || b == current)).then_some(i)
                }).expect("each coordinate support is a union of cycles");
                let (a, b) = edges[i];
                let (next, sign) = if a == current { (b, 1) } else { (a, -1) };
                flow[i] += sign * i32::from(bit);
                remaining[i] = false;
                current = next;
            }
        }
    }
    let mut balances = [0; N + 4];
    for (i, &(a, b)) in edges.iter().enumerate() {
        if Some(i) == deleted {
            assert_eq!(flow[i], 0);
        } else {
            assert!((1..=3).contains(&flow[i].abs()));
            balances[a] += flow[i];
            balances[b] -= flow[i];
        }
    }
    assert!(balances.iter().all(|&balance| balance == 0));
    flow
}

fn apply_color(spokes: &mut [u8; N], triple: [usize; 3], permutation: [u8; 3]) {
    for (index, color) in triple.into_iter().zip(permutation) {
        spokes[index] = color;
    }
}

fn prefix_weights(spokes: &[u8; N]) -> ([u8; N], [u8; 4]) {
    let mut prefix = [0; N];
    let mut counts = [0; 4];
    let mut sum = 0;
    for (i, &color) in spokes.iter().enumerate() {
        sum ^= color;
        prefix[i] = sum;
        counts[sum as usize] += 1;
    }
    assert_eq!(sum, 0);
    (prefix, counts)
}

fn colors_for_flow(spokes: &[u8; N], offset: u8, prefix: &[u8; N]) -> [u8; 2 * N] {
    let mut colors = [0; 2 * N];
    for (i, bound) in prefix.iter().enumerate() {
        colors[i] = offset ^ bound;
        colors[N + i] = spokes[i];
    }
    colors
}

fn spoke_deletion(tripods: Tripods, leaf: usize) -> Option<Coloring> {
    let deleted_tripod = tripods.iter().position(|triple| triple.contains(&leaf)).unwrap();
    let mut others = (0..4).filter(|&i| i != deleted_tripod);
    let first = tripods[others.next().unwrap()];
    let second = tripods[others.next().unwrap()];
    let third = tripods[others.next().unwrap()];
    let mut spokes = [0; N];
    apply_color(&mut spokes, first, PERMUTATIONS[0]);
    for color in [1, 2, 3] {
        for other_leaf in tripods[deleted_tripod] {
            if other_leaf != leaf {
                spokes[other_leaf] = color;
            }
        }
        for second_colors in PERMUTATIONS {
            apply_color(&mut spokes, second, second_colors);
            for third_colors in PERMUTATIONS {
                apply_color(&mut spokes, third, third_colors);
                let (prefix, counts) = prefix_weights(&spokes);
                if let Some(offset) = counts.iter().position(|&count| count == 0) {
                    return Some(colors_for_flow(&spokes, offset as u8, &prefix));
                }
            }
        }
    }
    None
}

fn component(parents: &[usize; N + 4], mut v: usize) -> usize {
    while parents[v] != v {
        v = parents[v];
    }
    v
}

fn contains_cycle(edges: &[(usize, usize); 2 * N], mask: u32) -> bool {
    let mut parents = std::array::from_fn(|v| v);
    for (i, &(a, b)) in edges.iter().enumerate() {
        if mask & (1 << i) == 0 {
            continue;
        }
        let a = component(&parents, a);
        let b = component(&parents, b);
        if a == b {
            return true;
        }
        parents[a] = b;
    }
    false
}

fn nonplanar_subdivision(tripods: &Tripods) -> Option<[usize; 6]> {
    let mut branch = [0; N];
    for (i, triple) in tripods.iter().enumerate() {
        for &leaf in triple {
            branch[leaf] = i;
        }
    }
    for mask in 0..=ALL_VERTICES {
        if mask.count_ones() != 6 {
            continue;
        }
        let mut vertices = (0..N).filter(|&i| mask & (1 << i) != 0);
        let v: [usize; 6] = std::array::from_fn(|_| vertices.next().unwrap());
        let [a, b, c, d, e, f] = v.map(|i| branch[i]);
        if a != b && a != c && b != c && a == d && b == e && c == f {
            return Some(v);
        }
    }
    None
}

fn nonbipartite(tripods: &Tripods) -> bool {
    tripods.iter().any(|t| t[0] % 2 != t[1] % 2 || t[0] % 2 != t[2] % 2)
}

fn girth_at_least_five(tripods: &Tripods) -> bool {
    tripods.iter().all(|&[a, b, c]| b - a >= 3 && c - b >= 3 && N + a - c >= 3)
}

fn analyze(tripods: Tripods) -> Option<Outcome> {
    let mut spokes = [0; N];
    apply_color(&mut spokes, tripods[0], PERMUTATIONS[0]);
    let mut feasible = None;
    let mut rim_deletions = [None; N];
    for second in PERMUTATIONS {
        apply_color(&mut spokes, tripods[1], second);
        for third in PERMUTATIONS {
            apply_color(&mut spokes, tripods[2], third);
            for fourth in PERMUTATIONS {
                apply_color(&mut spokes, tripods[3], fourth);
                let (prefix, counts) = prefix_weights(&spokes);
                if feasible.is_none() {
                    if let Some(offset) = counts.iter().position(|&count| count == 0) {
                        feasible = Some(colors_for_flow(&spokes, offset as u8, &prefix));
                    }
                }
                for (edge, &value) in prefix.iter().enumerate() {
                    if counts[value as usize] == 1 && rim_deletions[edge].is_none() {
                        rim_deletions[edge] = Some(colors_for_flow(&spokes, value, &prefix));
                    }
                }
            }
        }
    }
    let full = feasible?;
    let edges = graph_edges(&tripods);
    let full_flow = integer_witness(&edges, &full, None);
    let mut first_witness = None;
    let mut white = 0u32;
    for (edge, color) in rim_deletions.into_iter().enumerate() {
        if let Some(color) = color {
            let flow = integer_witness(&edges, &color, Some(edge));
            first_witness.get_or_insert((full_flow, edge, flow));
            white |= 1 << edge;
        }
    }
    let rim_white = white.count_ones();
    let example = first_witness.unwrap_or_else(|| {
        panic!("colorable host has an all-black marked cycle: {tripods:?}")
    });
    for leaf in 0..N {
        if let Some(color) = spoke_deletion(tripods, leaf) {
            let edge = N + leaf;
            integer_witness(&edges, &color, Some(edge));
            white |= 1 << edge;
        }
    }
    let black = ((1 << (2 * N)) - 1) ^ white;
    assert!(contains_cycle(&edges, white), "white forest for {tripods:?}");
    assert!(!contains_cycle(&edges, black), "black cycle for {tripods:?}");
    Some(Outcome { rim_white, total_white: white.count_ones(), example })
}

fn visit_partitions<F: FnMut(Tripods)>(
    remaining: u16,
    tripods: &mut Tripods,
    branch: usize,
    visit: &mut F,
) {
    if remaining == 0 {
        assert_eq!(branch, 4);
        visit(*tripods);
        return;
    }
    let a = remaining.trailing_zeros() as usize;
    for b in a + 1..N {
        if remaining & (1 << b) == 0 {
            continue;
        }
        for c in b + 1..N {
            if remaining & (1 << c) != 0 {
                tripods[branch] = [a, b, c];
                visit_partitions(remaining ^ (1 << a) ^ (1 << b) ^ (1 << c), tripods, branch + 1, visit);
            }
        }
    }
}

fn main() {
    let started = Instant::now();
    let mut visited = 0;
    let mut colorable = 0;
    let mut minimum: Option<(Tripods, Outcome)> = None;
    let mut rim_histogram = [0; N + 1];
    let mut whole_histogram = [0; 2 * N + 1];
    let mut qualified = 0;
    let mut qualified_histogram = [0; N + 1];
    let mut qualified_example = None;
    visit_partitions(ALL_VERTICES, &mut [[0; 3]; 4], 0, &mut |tripods| {
        visited += 1;
        if let Some(outcome) = analyze(tripods) {
            colorable += 1;
            rim_histogram[outcome.rim_white as usize] += 1;
            whole_histogram[outcome.total_white as usize] += 1;
            if minimum.is_none_or(|(_, old)| outcome.rim_white < old.rim_white) {
                minimum = Some((tripods, outcome));
            }
            if girth_at_least_five(&tripods) && nonbipartite(&tripods) {
                if let Some(subdivision) = nonplanar_subdivision(&tripods) {
                    qualified += 1;
                    qualified_histogram[outcome.rim_white as usize] += 1;
                    qualified_example.get_or_insert((tripods, subdivision));
                }
            }
        }
    });
    assert_eq!(visited, 15_400);
    let (tripods, minimum) = minimum.unwrap();
    let (full, deleted, retained) = minimum.example;
    println!("stop=complete partitions={visited} colorable={colorable} both_conclusions={colorable}");
    println!("white_rim_edge_histogram={rim_histogram:?}");
    println!("white_total_edge_histogram={whole_histogram:?}");
    println!("minimum_white_rim={} tripods={tripods:?}", minimum.rim_white);
    println!("full_integer_flow={full:?}");
    println!("deleted_cycle_edge={deleted} retained_integer_flow={retained:?}");
    println!("witnessed_nonplanar_nonbipartite_girth_at_least_five={qualified} white_rim_edge_histogram={qualified_histogram:?}");
    println!("witnessed_high_girth_example={qualified_example:?}");
    println!("elapsed={:?}", started.elapsed());
}
