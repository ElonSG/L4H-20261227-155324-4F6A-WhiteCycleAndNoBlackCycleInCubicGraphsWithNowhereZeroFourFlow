const EDGES: [(usize, usize); 18] = [
    (8, 11), (1, 6), (5, 9), (4, 10), (0, 7), (2, 3),
    (1, 10), (0, 3), (2, 11), (5, 7), (6, 9), (4, 8),
    (6, 8), (2, 9), (4, 5), (0, 10), (7, 11), (1, 3),
];
const HOST: [i32; 18] = [1, 1, 1, -1, -1, 1, 2, 2, 2, -2, 2, 2, -1, -3, -1, -1, -3, -3];
const DELETION: [i32; 18] = [3, 0, 2, -1, 1, 2, -1, -3, -1, -3, -1, 2, 1, -1, -1, 2, -2, 1];
const ORDER: usize = 12;
const DISTINGUISHED: usize = 1;

fn check_flow(values: [i32; EDGES.len()], absent: Option<usize>) {
    let mut net = [0; ORDER];
    for (edge, ((a, b), value)) in EDGES.into_iter().zip(values).enumerate() {
        if Some(edge) == absent {
            assert_eq!(value, 0);
            continue;
        }
        assert!((1..=3).contains(&value.abs()));
        net[a] += value;
        net[b] -= value;
    }
    assert_eq!(net, [0; ORDER]);
}

fn matching_and_complement(mask: u32) -> Option<[[usize; 2]; ORDER]> {
    let mut matching_degree = [0; ORDER];
    let mut complementary_degree = [0; ORDER];
    let mut neighbors = [[0; 2]; ORDER];
    for (index, (a, b)) in EDGES.into_iter().enumerate() {
        if mask & (1 << index) != 0 {
            matching_degree[a] += 1;
            matching_degree[b] += 1;
        } else {
            if complementary_degree[a] == 2 || complementary_degree[b] == 2 {
                return None;
            }
            neighbors[a][complementary_degree[a]] = b;
            neighbors[b][complementary_degree[b]] = a;
            complementary_degree[a] += 1;
            complementary_degree[b] += 1;
        }
    }
    if matching_degree == [1; ORDER] && complementary_degree == [2; ORDER] {
        Some(neighbors)
    } else {
        None
    }
}

fn cycles(neighbors: [[usize; 2]; ORDER]) -> (Vec<usize>, [usize; ORDER]) {
    let mut component = [usize::MAX; ORDER];
    let mut sizes = Vec::new();
    for start in 0..ORDER {
        if component[start] != usize::MAX {
            continue;
        }
        let mut previous = start;
        let mut vertex = neighbors[start][0];
        let mut length = 1;
        component[start] = sizes.len();
        while vertex != start {
            assert_eq!(component[vertex], usize::MAX);
            component[vertex] = sizes.len();
            length += 1;
            let [first, second] = neighbors[vertex];
            let next = if first == previous { second } else { first };
            previous = vertex;
            vertex = next;
        }
        sizes.push(length);
    }
    (sizes, component)
}

fn main() {
    let mut degrees = [0; ORDER];
    for (a, b) in EDGES {
        assert_ne!(a, b);
        degrees[a] += 1;
        degrees[b] += 1;
    }
    assert_eq!(degrees, [3; ORDER]);
    check_flow(HOST, None);
    check_flow(DELETION, Some(DISTINGUISHED));

    let (a, b) = EDGES[DISTINGUISHED];
    let mut count = 0;
    let mut same_even = 0;
    let mut across_odd = 0;
    for mask in 0u32..1 << EDGES.len() {
        if mask & (1 << DISTINGUISHED) == 0 || mask.count_ones() != 6 {
            continue;
        }
        let Some(neighbors) = matching_and_complement(mask) else {
            continue;
        };
        let (sizes, component) = cycles(neighbors);
        let left = component[a];
        let right = component[b];
        count += 1;
        if sizes.iter().all(|n| n % 2 == 0) && left == right {
            same_even += 1;
        }
        if left != right
            && sizes.iter().enumerate().all(|(i, n)| (n % 2 == 1) == (i == left || i == right))
        {
            across_odd += 1;
        }
        println!("matching={mask:#07x} cycles={sizes:?} endpoints={left},{right}");
    }
    assert_eq!((count, same_even, across_odd), (3, 0, 2));
    println!("both signed integer flows verified; perfect matchings: {count}, same-even branch: {same_even}, odd-pair branch: {across_odd}");
}
