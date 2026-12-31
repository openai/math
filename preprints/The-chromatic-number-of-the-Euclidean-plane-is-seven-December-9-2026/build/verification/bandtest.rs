#![forbid(unsafe_code)]

include!("base.rs");
include!("scoredata.rs");
include!("harpnotes.rs");
include!("worlds.rs");
include!("rhythm.rs");
include!("sheets.rs");
include!("band.rs");
include!("chordal.rs");
include!("sweep.rs");
include!("shapes.rs");
include!("scope.rs");
include!("air.rs");
include!("schedule.rs");
include!("knots.rs");

fn main(){
   open();
   knots(&solve());
}
