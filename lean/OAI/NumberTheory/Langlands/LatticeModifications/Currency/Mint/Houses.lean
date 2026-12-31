module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.PackDefs
import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Drop

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open Pair
open scoped Ac

/-! Stamped tests are good booths; Rooms suffice for coverage. -/

variable {R S E : Ac.{0}} [Tensor R] [Abel R] [Measured R]
  [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
variable {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}
variable {t : Tax R S} {s : Pocketlet T r} {v w : Venue.{0} d r}

namespace Mint

open CategoryTheory.Langlands

private theorem liftEdge {z : Venue d r} (x : Mint t z) {i j : x.ix}
    (e : Mor (x.wire i) (x.wire j))
    (c : Mor (z.hall.wire (x.idx i)) (z.hall.wire (x.idx j)))
    {b : AT (z.hall.view (x.idx i)) (z.hall.view (x.idx j))}
    (h : (x.twist i).hom ≫ₐ F.map c = F.map (t.map e) ≫ₐ (x.twist j).hom)
    (hc : Bus.Edge (z.hall.bus (x.idx i)) (z.hall.bus (x.idx j)) c b) :
    Bus.Edge (x.lodge.up.bus i) (x.lodge.up.bus j) (t.map e) b := by
  intro a
  change (A.wr (x.twist i).hom a ≫ₐ _) ≫ₐ _ =
    F.map (t.map e ▷ₐ a) ≫ₐ A.wr (x.twist j).hom a ≫ₐ _
  erw [Mor.seq_assoc, hc a, ← Mor.seq_assoc, ← A.wr_passive, ← A.wr_seq,
    h, A.wr_seq, A.wr_passive, Mor.seq_assoc]
  rfl

theorem packUp (x : Mint.{0,0} t (s.shrink v)) (hv : v.hall.Good) : x.pack.lodge.up.Good := by
  apply x.pack.up_good
  apply s.hall_good
  rw [Venue.batch_hall]
  have a : v.hall.Adapted := by
    erw [Venue.hall_eq]
    exact v.stage.adapted v.peel (show F.Scales 1 from hv.scale) (fun i => (hv.atom i).pos)
  exact a.batch.good

variable {ι : Type} {a : ι → ℕ} {p : Panel a}
variable [Finite ι] {x : Mint.{0,0} t (s.shrink v)}
  {m : Mosaic v.hall p} {σ : x.Stamp m} {b : Budget} {P : Price v.cat}

variable [TensorExact R] [TensorExact S]
theorem Stamp.Fits.good (fit : σ.Fits b P) (hv : v.hall.Good) : (σ.booth b P).Good := by
  have project : (σ.booth b P).screen.Projects P := by
    erw [σ.booth_screen]
    exact fit.projects
  refine x.pack.lodge.goodBooth (x.packUp hv) _ ?_
  refine Booth.good _ (x.packUp hv) project ?_
  rcases m with ⟨tile,edge,printArrow⟩
  rcases σ with ⟨slot,which,arrow⟩
  change _ = tile at which
  subst tile
  intro z u k
  change p.Test at u
  let f (k) (i : u.Layer k) := slot (u.pt i)
  exact x.pack.liftEdge (i := Batch.sum (f k)) (j := Batch.sum (f (k+1)))
    (bipro.matrix (arrow u k)) (bipro.matrix (printArrow u k))
    (x.square (f k) (f (k+1)) _ _ (fit.issued u k))
    (Bus.edge_sum (fun i => v.hall.bus (x.idx (f _ i)))
      (fun j => v.hall.bus (x.idx (f _ j)))
      (printArrow u k) (edge u k) (fit.passes u k)) z

/- Coverage, as `Pair.splits_batch`. Here we can't apply that lemma
directly since the Packed mint defines comparisons by gauge instead
of literally in batches. -/
set_option backward.isDefEq.respectTransparency.types false in
structure Spl (x : Mint.{0,0} t (s.shrink v)) (P : Price v.cat) (i : x.ix) where
  g : Booth x.pack.lodge.down
  good : g.Good
  cost : g.price = P
  label : g.Label
  proj : AT (v.hall.view (x.idx i)) (x.pack.lodge.down.view (g.idx label))
  incl : AT (x.pack.lodge.down.view (g.idx label)) (v.hall.view (x.idx i))
  total (z) : proj.app z ≫ₐ incl.app z = aid _

private theorem site_spl (hv : v.hall.Good) {i : x.ix} (s : x.Site P i) :
    Nonempty (x.Spl P i) := by
  cases s with
  | @of_stamp _ _ _ _ m σ b fit q a =>
    have e := congrFun σ.which q
    let f := v.hall.view (x.idx (σ.slot q))
    let u : AI (v.hall.view (x.idx i)) f :=
      cast (congrArg (fun i => AI _ (v.hall.view i)) e.symm) a
    let g (j : Unit) := f
    refine ⟨⟨σ.booth b P, fit.good hv, rfl, Panel.Label.atom q,
      u.hom.seq (afSum.incl g ()), (afSum.proj g ()).seq u.inv, fun z => ?_⟩⟩
    change ((u.app z).hom ≫ₐ bipro.incl (fun j => g j z) ()) ≫ₐ
      bipro.proj (fun j => g j z) () ≫ₐ (u.app z).inv = _
    rw [Mor.seq_assoc, ← Mor.seq_assoc _ _ (u.app z).inv, bipro.incl_proj, Mor.aid_seq, IsoA.hom_inv]

omit [TensorExact R] [TensorExact S] in
private theorem span (b : Batch x.lodge.down) (h : ∀ j, Nonempty (x.Spl P (b.term j))) :
    Nonempty (Spans (x := x.pack.lodge.down) P b) := by
  cases b with
  | unit i =>
    obtain ⟨d⟩ := h ()
    refine ⟨⟨Unit,fun _ => d.g, fun _ => d.label, fun _ => d.good,
      fun _ => d.cost, fun _ => d.proj, fun _ => d.incl, fun z => ?_⟩⟩
    rw [Fintype.sum_unique]
    exact d.total z
  | @sum I _ f =>
    let u := fun j => v.hall.view (x.idx (f j))
    let d (j : I) : x.Spl P (f j) := (h j).some
    let := Fintype.ofFinite I
    refine ⟨⟨I,fun j => (d j).g, fun j => (d j).label, fun j => (d j).good,
      fun j => (d j).cost, fun j => (afSum.proj u j).seq (d j).proj,
      fun j => (d j).incl.seq (afSum.incl u j), fun z => ?_⟩⟩
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (bipro.total (fun j => u j z))
    erw [AT.seq_app, AT.seq_app, Mor.seq_assoc,
      ← Mor.seq_assoc _ ((d j).incl.app z), (d j).total, Mor.aid_seq]
    rfl

theorem Rooms.covers (h : x.Rooms) (hv : v.hall.Good) : x.pack.lodge.down.Covers := by
  classical
  intro g
  change Finset (Batch x.lodge.down) at g
  obtain ⟨P,hP⟩ := h (g.biUnion fun b => (Set.finite_range b.term).toFinset)
  refine ⟨P, fun b hb => span b fun j => site_spl hv (hP _ ?_)⟩
  exact Finset.mem_biUnion.mpr ⟨b,hb,(Set.Finite.mem_toFinset _).mpr ⟨j,rfl⟩⟩


omit [TensorExact R] [TensorExact S] in
private theorem project (b : Batch x.lodge.down) (j) :
    let f := v.hall.view (x.idx (b.term j))
    let g := x.pack.lodge.down.view b
    ∃ (p : AT f g) (i : AT g f), ∀ z, p.app z ≫ₐ i.app z = aid _ := by
  cases b with
  | unit a => exact ⟨.id _,.id _,fun _ => Mor.aid_seq _⟩
  | sum k =>
    let u := fun j => v.hall.view (x.idx (k j))
    exact ⟨afSum.incl u j, afSum.proj u j, fun _ => bipro.incl_proj ..⟩

omit [TensorExact R] [TensorExact S] in
theorem by_booths (x : Mint.{0,0} t (s.shrink v)) (P : Price v.cat)
    (h : ∀ i : x.ix, ∃ (b : Booth x.pack.lodge.down) (k : b.Label),
       b.Good ∧ b.price = P ∧ i ∈ Set.range (Batch.term (b.idx k) : _ → x.ix)) :
    x.pack.lodge.down.Covers := by
  suffices ∀ i, Nonempty (x.Spl P i) from fun _ => ⟨P, fun b _ => span b fun _ => this _⟩
  intro i
  obtain ⟨b,k,hb,hP,j,rfl⟩ := h i
  obtain ⟨p,i,total⟩ := project (x := x) (b.idx k) j
  exact ⟨⟨b,hb,hP,k,p,i,total⟩⟩

end Mint
end OAI.NumberTheory.Langlands.LatticeModifications.Currency
