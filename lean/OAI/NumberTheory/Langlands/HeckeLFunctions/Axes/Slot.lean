module

import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.FrameBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.WireBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.House

/-!
# Finite slot descent
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Axes

open FundamentalCurve Pairing Forms Shadow CategoryTheory Filter Topology Jet
open scoped Ac

variable {k : Type} [Field k] [Points k] {K : Kit k} {n : ℕ}
  {X : Axes K n}

namespace Actor

open Analysis.Langlands

variable (a : X.Actor) {s t : Finset X.P.I}

abbrev along (st : s ⊆ t) : a.slot s ⟶ a.slot t :=
  CommAlgCat.ofHom (Subalgebra.inclusion (slot_mono (b := a) st))

variable {a}

theorem descend [Points.HeightAPI k] (ha : a.Rich) (h : X.Law)
    {x : Square ℚ (Phi (a.slot s))} {D : Trop k a.R}
    (hx : Phi.SquareLift (Square.map (Phi.map (a.inc s)) x) D) :
    ∃ t, ∃ st : s ⊆ t, ∃ E : Trop k (a.slot t),
      Phi.SquareLift (Square.map (Phi.map (a.along st)) x) E ∧
        Trop.map (a.inc t).hom E = D := by
  obtain ⟨e,he⟩ := Phi.exists_squareLift (ha.good h s).isFlatRing x
  obtain ⟨b,hb,u,hu⟩ := Trop.mem_principals.mp
    (hx.sub_mem (Phi.SquareLift.map he (a.inc s)) a.good.isFlatRing)
  obtain ⟨t,st,m⟩ := a.exists_slot (u : a.R) s
  let v : (a.slot t)ˣ := (slot_unit (b := a) h ⟨_,m⟩ u.isUnit).unit
  refine ⟨t, st, Trop.map (a.along st).hom e + (b : ℚ)⁻¹ • Trop.prin k v, ?_, ?_⟩
  · simpa only [add_zero] using (Phi.SquareLift.map he (a.along st)).add
      (.principal (Submodule.smul_mem _ _ (Trop.prin_mem_principals k v)))
  rw [map_add, map_rat_smul, ← Trop.map_comp, Trop.map_prin]
  have : Units.map (a.inc t).hom.toRingHom.toMonoidHom v = u := Units.ext rfl
  rw [this, ← hu, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (by positivity)]
  exact add_sub_cancel ..

end Actor

section
omit [Points k]

/-- Live wires of any positive size. -/
def Room (X : Axes K n) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ Z : X.W.C, X.W.size Z = r

open scoped Classical

theorem Law.supplement (h : X.Law) (hr : X.Room) (s t : Finset X.P.I) :
    ∃ w : X.P.Word, Disjoint s w.rows ∧ t ⊆ s ∪ w.rows ∧ X.W.size w.obj = 1 := by
  let := h.laws
  obtain ⟨u,e⟩ := X.P.exists_word (t \ s)
  have p := Wires.word_pos u
  obtain ⟨Z,hZ⟩ := hr _ (inv_pos.mpr p)
  obtain ⟨i,hi,b⟩ := X.P.fresh_finset (s ∪ u.rows)
    ⟨Z,by rw [hZ]; exact inv_pos.mpr p⟩
  let v := X.P.single _ i hi
  have hv : v.rows = {i} := Pool.Word.rows_single ..
  rw [Finset.mem_union,not_or] at b
  refine ⟨u.pair v (by simpa [hv] using b.2), ?_⟩
  simp only [Pool.Word.rows_pair, e, hv]
  have d : Disjoint s (t \ s) := Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp h').2 h
  refine ⟨by simp [b.1,d], ?_, ?_⟩
  · rw [← Finset.union_assoc, Finset.union_sdiff_self_eq_union]
    exact (Finset.subset_union_right).trans (Finset.subset_union_left)
  · change X.W.size (u.obj ⊗ₒ Z) = 1
    rw [X.W.size_tensor, hZ, mul_inv_cancel₀ p.ne']

theorem Law.padded (h : X.Law) (hr : X.Room) {u v : X.P.Word}
    (huv : Disjoint u.rows v.rows) (t : Finset X.P.I) :
    ∃ b : X.P.Word, ∃ s : Disjoint v.rows b.rows,
    ∃ s' : Disjoint u.rows (v.pair b s).rows,
      t ⊆ (u.pair _ s').rows ∧ X.W.size b.obj = 1 := by
  obtain ⟨b,s,m,l⟩ := h.supplement hr (u.rows ∪ v.rows) t
  rw [Finset.disjoint_union_left] at s
  refine ⟨b,s.2,?_,?_,l⟩
  · rw [Pool.Word.rows_pair,Finset.disjoint_union_right]
    exact ⟨huv,s.1⟩
  · rw [Pool.Word.rows_pair,Pool.Word.rows_pair, ← Finset.union_assoc]
    exact m

end

end OAI.NumberTheory.Langlands.HeckeLFunctions.Axes
