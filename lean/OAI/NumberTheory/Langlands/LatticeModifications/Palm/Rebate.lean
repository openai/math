module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Tap
public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Print
public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Square
import OAI.NumberTheory.Langlands.BookUtil
import OAI.NumberTheory.Langlands.TriCat.TriAPI
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Rebate on a fan
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm
section

open CategoryTheory Limits DG Collapse Keel

variable {C : DGCat.{0}} {X Y Z : C.Obj} {m : Mark C}
  {f : X ⟶ Y} {g : Y ⟶ Z} (r : Rotor f g)

theorem Drop.tip (d : Drop m f) : m.arrow r.tip = 0 := by
  obtain ⟨u,e⟩ := r.enters
  rw [← Category.id_comp (m.arrow _), ← r.retract, Category.assoc, m.naturality r.p,
    ← e, Category.assoc, ← Category.assoc f, d, zero_comp, comp_zero]

variable [Stable C]

theorem Pass.rebate (p : Pass m g) : ∃ T, C.triCat.ext r.tip Y T ∧ m.arrow T = 0 := by
  obtain ⟨u,h⟩ := p
  obtain ⟨T,k,t⟩ := C.triCat.cone r.i
  refine ⟨T, ⟨_, _, t⟩, ?_⟩
  obtain ⟨s,e⟩ := t.splits ⟨_,r.retract⟩
  have q : m.arrow Y = r.p ≫ r.i ≫ m.arrow Y := by rw [← h, r.fixed_assoc]
  rw [← Category.id_comp (m.arrow T), ← e, Category.assoc, m.naturality k, q]
  rw [m.naturality r.i, Category.assoc, Category.assoc, ← m.h.map_comp, t.comp,
    m.h.map_zero, comp_zero, comp_zero, comp_zero]

end


open CategoryTheory DG Lab _root_.Filter Topology
open Catalog (family)

variable {I ι κ : Type} {U : UFrame I}
  {L : Lab ι} {M : Lab κ} {p : Route ι κ} {B : Catalog U M} {d : ℕ}

open Keel Collapse Graph.Rep
open Venue (Writer promote)

variable {X : Scene M} {n : Seal.Mode} {x : ∀ i, (yard.box X.seed).Rep (B.C i).Obj}
  {a : Writer κ} {y : ∀ i, (B.C i).Obj → ℂ}

abbrev hop {G : Graph} (t : G.Obj) (j : ℕ) : (yard.box G).edge (j,t) (j+1,t) :=
  .horizontal (G := yard) (.step j) t

namespace Run

variable [Finite κ] [BookLaw] [Price.InitialAPI]
  {k : ℝ} (h : Loop L p B d) (s : Salary L p B k y) (R : Run X n B x)
  {m : ∀ i, Mark (B.C i)} {v : κ → ℝ} (w : Stamp B a y m v) (t : X.seed.Obj)
include h w R

theorem drop (c : ∀ᶠ i in U.f, Drop (m i) ((x i).map (hop t 1))) :
    (Mark.lift B.bup m).arrow (R.kept.obj t) = 0 :=
  have b := h.stock.inPrint
  (issue_drop b.valid b.thin (w.trace h) R.issue _ c).tip (R.keep.tip t)

include s

/-- With an eventual mark passing through each outgoing blade step,
the year debts tend to the debt of the *retained* summand. -/
theorem rebate (c : ∀ᶠ i in U.f, Pass (m i) ((x i).map (hop t 2))) :
    Tendsto (fun i => bill B a y i ((x i).obj (2,t))) U.f
      (𝓝 (debt B.book a (B.bup.take y) (R.kept.obj t))) := by
  have b := h.stock.inPrint
  have p := issue_pass b.valid b.thin (w.trace h) R.issue _ c
  obtain ⟨T,e,z⟩ := p.rebate (R.keep.tip t)
  have u : debt B.book a (B.bup.take y) T = 0 :=
    sub_eq_zero.mpr (w.sign h s T z)
  have q := s.debt_isCharge h a
  have j : debt B.book a (B.bup.take y) ((B.bup.issue x).obj (2,t)) =
      debt B.book a (B.bup.take y) (R.kept.obj t) := (q e).trans (by rw [u, add_zero]; rfl)
  rw [← j]
  obtain ⟨z,c,⟨e⟩⟩ := R.issue
  rw [← q.iso (isoAt e _)]
  exact (s.bill_tendsto h a (z.obj (2,t))).congr fun i =>
    (s.bill_isCharge h a i).iso (isoAt (c i).some _)

end Run

end OAI.NumberTheory.Langlands.LatticeModifications.Palm
