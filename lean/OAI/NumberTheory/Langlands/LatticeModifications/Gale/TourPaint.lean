module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourLens
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Smith.TourFlatten
import OAI.NumberTheory.Langlands.Fr.RibbonBasic
import OAI.NumberTheory.Langlands.WittVector.LocalRing
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Realizing pickup boxes on the cell

Reduction by the tag gives a comparison principle. Heated columns need
not match integrally; it is enough they reach one another in reduction.
The discrepancy lies in the lower lattice at an overall lag shared by
the two paintings.

We also show integral coordinate changes in reduction can be realized
by turning the frame, preserving both decks.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open ArithmeticGeometry.Langlands

open _root_.OAI.NumberTheory.Langlands.Witt Fr Digit Real Matrix

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "V" => ι → FrameC p
local notation "Mod" => Submodule (AinfC p) (ι → FrameC p)
local notation "inc" => algebraMap A R

namespace Lens

variable (s : Lens p ι)

private lemma smallLift (g : GL s.pick s.L) (hg : Smith.Fee g 0) :
    ∃ U : Matrix s.pick s.pick A, IsUnit U ∧ ∀ i j, s.θ (U i j) = g.val i j := by
  choose a ha using fun i j => s.lifts (hg.le i j)
  let U : Matrix s.pick s.pick A := .of a
  refine ⟨U, (isUnit_iff_isUnit_det _).mpr ?_, ha⟩
  have : IsLocalRing A := WittVector.isLocalRing _ _
  have := IsLocalHom.of_surjective _ (Untilt.eval_surjective s.tag.primitive)
  refine isUnit_of_map_unit (Untilt.eval s.tag.primitive) _ (unitBall.isUnit_iff.mpr ?_)
  change ‖s.θ U.det‖ = _
  have he : s.θ.mapMatrix U = g.val := Matrix.ext ha
  rw [RingHom.map_det, he]
  have h : ‖g.val.det‖ = exp (-Smith.price g) := by
    rw [Smith.price, neg_neg, exp_log (norm_pos_iff.mpr (Smith.det_ne _))]
  rw [h, hg.zero, neg_zero, exp_zero]

private lemma bigLift (g : GL s.pick s.L) (hg : Smith.Fee g 0) :
    ∃ U : GL ι A, (∀ i j : s.pick, s.θ (U.val i j) = g.val i j) ∧
      ∀ i j, U.val i j ≠ 0 → (i ∈ s.pick ↔ j ∈ s.pick) := by
  obtain ⟨u, h, k⟩ := s.smallLift g hg
  let e := Equiv.sumCompl (· ∈ s.pick)
  have b : IsUnit (reindexRingEquiv A e (fromBlocks u 0 0 1)) :=
    (isUnit_fromBlocks_zero₂₁.mpr ⟨h, isUnit_one⟩).map _
  have eq (i j) : b.unit.val i j = fromBlocks u 0 0 1 (e.symm i) (e.symm j) := rfl
  refine ⟨b.unit, fun i j => ?_, fun i j n => ?_⟩
  · rw [eq, Equiv.sumCompl_symm_apply_of_pos i.prop, Equiv.sumCompl_symm_apply_of_pos j.prop]
    exact k i j
  · constructor
    · intro hi
      by_contra hj
      rw [eq, Equiv.sumCompl_symm_apply_of_pos hi, Equiv.sumCompl_symm_apply_of_neg hj] at n
      exact n rfl
    · intro hj
      by_contra hi
      rw [eq, Equiv.sumCompl_symm_apply_of_neg hi, Equiv.sumCompl_symm_apply_of_pos hj] at n
      exact n rfl

lemma deck_mul (f : Fr p ι) (U : GL ι A) :
    deck (f * GeneralLinearGroup.map inc U) = deck f := by
  have le (k : Fr p ι) (v : GL ι A) :
      deck (k * GeneralLinearGroup.map inc v) ≤ deck k :=
    deck_le_deck_iff'.mpr ⟨v.val, rfl⟩
  refine le_antisymm (le f U) ?_
  simpa using le (f * GeneralLinearGroup.map inc U) U⁻¹

def rotate (f : Fr p ι) : Cell p ι := { s.cell with frame := f }

def Shows (g : GL s.pick s.L) (v : ι → (V)) :=
  ∀ j : s.pick, s.Sees (v j) (g.val.col j)

lemma lift (g : GL s.pick s.L) (hg : Smith.Fee g 0) :
    ∃ f : Fr p ι, s.Shows g (fun j => f.val.col j) ∧
      deck f = deck s.frame ∧ deck (s.rotate f).lower = deck s.cell.lower := by
  obtain ⟨U, h, k⟩ := s.bigLift g hg
  let u := GeneralLinearGroup.map inc U
  refine ⟨s.frame * u, fun j => ?_, deck_mul .., ?_⟩
  · refine ⟨U.val.col j, ?_, fun i => h i j⟩
    change ((s.frame⁻¹).val * (s.frame * u).val).col j.val = _
    rw [← Units.val_mul, inv_mul_cancel_left]
    rfl
  · let a := fun i => if i ∈ s.pick then s.tag.z else 1
    have comm : u * Cell.diagFr a = Cell.diagFr a * u := by
      apply Units.ext
      ext i j
      change (_ * diagonal _ : Matrix ι ι R) i j =
        (diagonal _ * _ : Matrix ι ι R) i j
      rw [diagonal_mul, mul_diagonal]
      change inc (U.val i j) * (a j).val = (a i).val * inc (U.val i j)
      by_cases n : U.val i j = 0
      · simp [n]
      rw [show a i = a j by simp [a, k i j n], mul_comm]
    change deck (s.frame * u * Cell.diagFr a) = deck (s.frame * Cell.diagFr a)
    rw [mul_assoc, comm, ← mul_assoc]
    exact deck_mul ..

end Lens

/-- Weighted columns, as in `Cell.paint`. -/
def ink (pick : Finset ι) (v : ι → (V)) (d : ι → ℝ) : Mod :=
  ⨆ i ∈ pick, lag (d i) (Submodule.span A {v i})

variable {v w : ι → ι → FrameC p} {d e : ι → ℝ} {pick : Finset ι}

open scoped Pointwise

omit [Fintype ι] [DecidableEq ι] in
lemma ink_le {M : Mod} :
    ink pick v d ≤ M ↔
      ∀ i ∈ pick, ∀ q : ℚ, d i ≤ q * logP p → boxBracket p q • v i ∈ M := by
  simp only [ink, iSup_le_iff, lag_le]
  constructor
  · intro h i hi q hq
    exact h i hi q hq ((Submodule.mem_smul_pointwise_iff_exists ..).mpr
      ⟨_, Submodule.mem_span_singleton_self _, rfl⟩)
  intro h i hi q hq x hx
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists ..).mp hx
  obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [smul_comm]
  exact M.smul_mem _ (h i hi q hq)

omit [Fintype ι] [DecidableEq ι] in
lemma ink_lag {a : ℝ} {M : Mod} (hv : ∀ i ∈ pick, v i ∈ M)
    (hd : ∀ i ∈ pick, a ≤ d i) : ink pick v d ≤ lag a M :=
  ink_le.mpr fun i hi _ hq => bracket_le_lag ((hd i hi).trans hq)
    ((Submodule.mem_smul_pointwise_iff_exists ..).mpr ⟨_, hv i hi, rfl⟩)

namespace Lens.Shows

variable {s : Lens p ι} {g k : GL s.pick s.L} {a : ℝ}

lemma lagged (h : s.Shows g v) (hd : ∀ i ∈ s.pick, a ≤ d i) :
    ink s.pick v d ≤ lag a (deck s.frame) :=
  ink_lag (fun i hi => (h ⟨i, hi⟩).mem) hd

lemma realize (h : s.Shows g v)
    (hd : ∀ i ∈ s.pick, 0 ≤ d i) (y : s.pick → s.L)
    (hy : ∀ i : s.pick, ‖y i‖ ≤ exp (-d i)) :
    ∃ z ∈ ink s.pick v d, s.Sees z (g.val *ᵥ y) := by
  have one (i : s.pick) : ∃ z ∈ ink s.pick v d, s.Sees z (y i • g.val.col i) := by
    obtain ⟨q, hq, b, e⟩ := s.lifts_deep (hd i i.prop) (hy i)
    rw [← e]
    refine ⟨_, ?_, (h i).smul _⟩
    rw [mul_comm, mul_smul]
    exact Submodule.smul_mem _ _ (ink_le.mp le_rfl i.val i.prop q hq)
  choose z hz eq using one
  have e : g.val *ᵥ y = ∑ i, y i • g.val.col i := by
    ext j
    simp [mulVec, dotProduct, mul_comm]
  rw [e]
  exact ⟨_, Submodule.sum_mem _ fun _ _ => hz _, Sees.sum eq⟩

lemma reaches (h : s.Shows g v) (b : s.Shows k w)
    (ha : 0 ≤ a) (hd : ∀ i ∈ s.pick, a ≤ d i) (he : ∀ i ∈ s.pick, a ≤ e i)
    (r : Smith.Reaches g (fun i => d i) k (fun i => e i)) :
    ink s.pick v d ≤ ink s.pick w e ⊔ lag a (deck s.cell.lower) := by
  refine ink_le.mpr fun j hj q hq => ?_
  let J : s.pick := ⟨j, hj⟩
  let z := s.θ (boxBracket p q)
  have hz := s.bracket (cost_nonneg (ha.trans (hd j hj)) hq)
  let y := z • (k⁻¹ * g).val.col J
  have hy (i : s.pick) : ‖y i‖ ≤ exp (-e i) := by
    change ‖s.θ (boxBracket p q) * (k⁻¹ * g).val i J‖ ≤ _
    rw [norm_mul, hz]
    refine (mul_le_mul_of_nonneg_left (r i J) (exp_pos _).le).trans ?_
    rw [← exp_add]
    exact exp_le_exp.mpr (by change -_ + (d j - _) ≤ _; linarith only [hq])
  obtain ⟨x, hx, hxx⟩ := b.realize (fun i hi => ha.trans (he i hi)) y hy
  have step : s.Sees (boxBracket p q • v j - x) 0 := by
    have eq : k.val *ᵥ y = z • g.val.col J := by
      dsimp only [y]; rw [mulVec_smul]
      change z • (k.val * (k⁻¹ * g).val).col J = _
      rw [← Units.val_mul, mul_inv_cancel_left]
    rw [eq] at hxx
    simpa only [z, sub_self] using ((h J).smul (boxBracket p q)).sub hxx
  exact Submodule.mem_sup.mpr ⟨x, hx, _, step.lower_lag ha
    (Submodule.sub_mem _ (ink_le.mp (h.lagged hd) j hj q hq) (b.lagged he hx)),
    add_sub_cancel _ _⟩

lemma switch (h : s.Shows g v) (b : s.Shows k w)
    (ha : 0 ≤ a) (hd : ∀ i ∈ s.pick, a ≤ d i) (he : ∀ i ∈ s.pick, a ≤ e i)
    (r : Smith.EqualBox g (fun i => d i) k (fun i => e i))
    {M : Mod} (ha' : lag a (deck s.cell.lower) ≤ M) :
    ink s.pick v d ⊔ M = ink s.pick w e ⊔ M :=
  le_antisymm
    (sup_le ((h.reaches b ha hd he r.1).trans (sup_le_sup_left ha' _)) le_sup_right)
    (sup_le ((b.reaches h ha he hd r.2).trans (sup_le_sup_left ha' _)) le_sup_right)

end Lens.Shows

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
