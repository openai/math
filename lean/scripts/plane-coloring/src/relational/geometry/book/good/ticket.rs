//! Link ticket squares to deduplicated source squares.

use super::*;

pub(super) fn write(pack: &Pack, squares: &[I]) {
    let mut index = canonical_frame::Index::new();
    for (i, &id) in squares.iter().enumerate() {
        assert!(index.insert(&book().sq[id], i));
    }
    let low = palette_obstruction::Low::new();
    let mut dead = vec![];
    let mut maps = vec![];
    for &row in &book().tickets {
        let s = book().ticket_square(row);
        if let Some((i, m)) = index.lookup(&s) {
            maps.push((i, m));
        } else {
            let violation = low.violation(&s).expect("unclassified ticket");
            maps.push((squares.len() + dead.len(), canonical_frame::Map { i: 0, j: 0, g: ID }));
            dead.push((s, violation));
        }
    }

    pack.lut("all", 148, squares.len() + dead.len(), |w, i| {
        if i < squares.len() {
            w.square(&book().sq[squares[i]]);
        } else {
            w.square(&dead[i - squares.len()].0);
        }
    });
    pack.table("dead", 8, &dead, |w, &(_, (corner, mask))| {
        w.put(2, corner);
        w.put(6, mask);
    });
    pack.table("map", 32, &maps, |w, &(i, m)| {
        w.put(18, i);
        w.put(2, m.i);
        w.put(1, m.j);
        w.put(11, m.g.0);
    });
}
