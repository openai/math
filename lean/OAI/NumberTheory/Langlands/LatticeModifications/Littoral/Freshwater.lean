module

public import OAI.NumberTheory.Langlands.LatticeModifications.Littoral.Law
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CastSolution
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GlassStone

/-!
# Freshwater: viewing solver cuts

For the bare experiment use the single solution cut on source:
pull-back by the aim column of the range of the via matrix.
It commutes at any exact seam.

* Over glass on bounded values: solved means negligible shortage.
* In particular a stamp can be stripped from a trial.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Littoral

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

section

variable {C : Ac.{0}} [Abel C] {J K : Type} [Fintype J] [Fintype K]

/-- A snapshot of a solver challenge. -/
structure Scan (C : Ac.{0}) (J K : Type) where
  x : C
  p : J → C
  q : K → C
  aim (k : K) : Mor x (q k)
  via (k : K) (j : J) : Mor (p j) (q k)

def Scan.cut (a : Scan C J K) : Sb a.x :=
  (bipro.lift a.aim).pull (bipro.matrix a.via).range

open Fuse.Seam in
theorem scan_cut {B : I → Ac.{0}} [∀ i, Abel (B i)] {F : Fuse B C}
    (a : ∀ i, Scan (B i) J K) (b : Scan C J K)
    (x : F.Seam (fun i => (a i).x) b.x)
    (p : ∀ j, F.Seam (fun i => (a i).p j) (b.p j))
    (q : ∀ k, F.Seam (fun i => (a i).q k) (b.q k))
    (f : ∀ k, x.Arrow (q k) (fun i => (a i).aim k) (b.aim k))
    (g : ∀ k j, (p j).Arrow (q k) (fun i => (a i).via k j) (b.via k j)) :
    x.Cut (fun i => (a i).cut) b.cut :=
  (arrow_lift q _ f).pull (arrow_matrix p q g).range

end

variable {t : Term I Idle} {s : Station I} {v : Viewer M}
variable {c : Challenge M t} {p : Sheet M.N Idle}

def scan (c : Challenge M t) (p : Sheet M.N Idle) {C : Ac.{0}}
    (obj : Sheet M.N Idle → C)
    (map : (a b : Sheet M.N Idle) → MX M a.box b.box → Mor (obj a) (obj b)) :
    Scan C c.src c.tgt where
  x := obj (p*t.sheet M)
  p j := obj (p*c.port j)
  q k := obj (p*c.dest k)
  aim k := map _ _ ((c.aim k).wl p.box)
  via k j := map _ _ ((c.via j k).wl p.box)

abbrev localScan (v : Viewer M) (c : Challenge M t) (p : Sheet M.N Idle) (i : I) :=
  scan c p (fun a => v.obj a.box i) (fun _ _ f => v.map f i)

/-- The shortage at a year. -/
abbrev shortage (v : Viewer M) (c : Challenge M t) (p : Sheet M.N Idle) (i : I) :=
  (v.lamp i).ν (Sb.defect ⊤ (localScan v c p i).cut)

variable [Serre.Available.{0}]
variable (d : Bare.Dock s v.lamp)

omit [Serre.Available.{0}] in
theorem dock_cost (d : Bare.Dock s v.lamp) (i X) : (v.lamp i).ν X = len _ X :=
  d.clearGlass.path.cost i X

include d in
theorem Seen.bounded (a : Seen s v p) : v.Bounded s p.box := by
  apply (haze.finite_iff ..).mpr
  obtain ⟨b,h⟩ := a
  exact ⟨b,h.mono fun i x => le_trans (dock_cost d i _).le x⟩

/-- The beam from glass down to air. -/
def outflow (a : Seen s v p) :
    (Fuse.single (d.clearGlass.path.beam_exact s.U)).Seam
      (fun _ => (v.reader s.U).obj p) (v.airObj s p.box) :=
  ⟨(d.clearGlass.iso s p (a.bounded d)).symm⟩

theorem outflow_map {q} (a : Seen s v p) (b : Seen s v q) (f : MX M p.box q.box) :
    (outflow d a).Arrow (outflow d b)
      (fun _ => (v.reader s.U).map p q f) (v.airMap s f) := by
  rw [Fuse.Seam.arrow_iff]
  let i := d.clearGlass.iso s p (a.bounded d)
  let j := d.clearGlass.iso s q (b.bounded d)
  change (d.clearGlass.af s).map ((v.reader s.U).map p q f) ≫ₐ j.inv = i.inv ≫ₐ _
  apply i.hom_epic.cancel.mp
  rw [← Mor.seq_assoc, ← d.clearGlass.natural s (a.bounded d) (b.bounded d)]
  rw [Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid, ← Mor.seq_assoc, IsoA.hom_inv, Mor.aid_seq]

abbrev airScan (s : Station I) (v : Viewer M) (c : Challenge M t) (p : Sheet M.N Idle) :=
  scan c p (fun a => v.airObj s a.box) (fun _ _ f => v.airMap s f)

include d in
theorem Solved.air_eq {x} (h : Solved s v c x) :
    (airScan s v c x.sheet).cut = ⊤ := by
  have b := scan_cut
    (fun _ => scan c x.sheet (v.reader s.U).obj (v.reader s.U).map)
    (airScan s v c x.sheet)
    (outflow d h.start) (fun j => outflow d (h.port j)) (fun k => outflow d (h.dest k))
    (fun _ => outflow_map ..) (fun _ _ => outflow_map ..)
  refine b.eq_of_eq (outflow d h.start).top_cut fun _ => ?_
  refine top_unique ((Mor.gc ..).mp ?_)
  rw [Mor.push_top]
  exact h.good

open scoped Topology

include d in
theorem Solved.small {x} (h : Solved s v c x) :
    Tendsto (shortage v c x.sheet) s.U.f (𝓝 0) := by
  let f := (air s v.lamp).fuse
  have b := scan_cut (localScan v c x.sheet) (airScan s v c x.sheet)
    (f.link _) (fun _ => f.link _) (fun _ => f.link _)
    (fun _ => f.arrow_map _) (fun _ _ => f.arrow_map _)
  apply (subtle_iff_air s v.lamp (fun _ => ⊤)
    (fun i => (localScan v c x.sheet i).cut)).mpr
  rw [← b.eq (f.cut_cut _),h.air_eq d]
  exact le_top

/-- Stripping the spectator stamp from a positive trial. -/
theorem strip (d : Bare.Dock s v.lamp) {x : TestCase M Idle}
    (n : x.stamp.Normal s) (fr : ∀ᶠ i in s.U.f, x.Fresh i)
    (h : Solved s v c x.ctx) :
    Tendsto (fun i => shortage v c (x.caster.sheet M) i / s.unit x.stamp.mark i)
      s.U.f (𝓝 0) := by
  refine (n.normalize ?_).mpr (h.small d)
  filter_upwards [fr] with i g
  obtain ⟨w⟩ := (d.aboard.full i).runs
  have b := scan_cut
    (fun _ => localScan v c (x.caster.sheet M) i)
    (localScan v c x.ctx.sheet i)
    (x.skein g v w (t.sheet M).box)
    (fun j => x.skein g v w (c.port j).box)
    (fun k => x.skein g v w (c.dest k).box)
    (fun k => x.skein_map g v w (c.aim k))
    (fun k j => x.skein_map g v w (c.via j k))
  exact x.skein_cost g v w (d.aboard.full i) (x.skein g v w _).top_cut b

end OAI.NumberTheory.Langlands.LatticeModifications.Littoral
