module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.Couplings.ComplementaryBounds
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.VolumeBounds
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.RowBlocks
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.RowAlignment
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.Couplings.BinaryExpansion

/-!
# Twine product and complementarity

Adapts Schanuel.Presentation.Tight, Schanuel.Presentation.Complement, Schanuel.Presentation.SmallSpan
(includes close copies) as well as PadicSchanuel.Lattices.Couplings e.g.
Shade, Airflow. See also source directories for credits.
-/

@[expose] public noncomputable section

open Function Filter OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Kronecker Classical

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ThermalPrice Spectrum

variable [HasFullValueGroup] {m n : PortLayout} {X Y : Type} [Fintype X] [Fintype Y] {a b : ℝ}

namespace TensorBound

@[implicit_reducible]
def ValuedFrame.prod (t : ValuedFrame m X a) (u : ValuedFrame n Y b) :
    ValuedFrame (m.prod n) (X × Y) (a + b) where
  mat := t.mat ⊗ₖ u.mat
  op := by simpa only [one_mul] using t.op.kronecker u.op
  tp s h hh := by
    rcases isEmpty_or_nonempty X with _|_
    · exact (TP.zero _ _).congr (fun x => isEmptyElim x.1.1)
    rcases isEmpty_or_nonempty Y with _|_
    · exact (TP.zero _ _).congr (fun x => isEmptyElim x.1.2)

    have c := tp_kron (t.tp s hh) (u.tp s hh)
    rw [PortLayout.scene]
    rw [PortLayout.prod_bank]
    refine TP.mono (c.pull (f := id)
      (fun _ _ _ r => ⟨⟨fun e => congrArg Prod.fst (r.1 e),
        fun e => congrArg Prod.snd (r.1 e)⟩, r.2⟩)) ?_

    rw [add_add_add_comm, add_div, bits_prod, mul_add]
    exact add_le_add_left (add_le_add
      (mul_le_mul_of_nonneg_right (far_mono (PortLayout.rad_prod_l ..) h) (bits_nonneg X))
      (mul_le_mul_of_nonneg_right (far_mono (PortLayout.rad_prod_r ..) h) (bits_nonneg Y))) _

namespace ValuedDualFrame

@[implicit_reducible]
def prod (t : ValuedDualFrame m X a) (u : ValuedDualFrame n Y b) :
    ValuedDualFrame (m.prod n) (X × Y) (a + b) where
  nonneg := add_nonneg t.nonneg u.nonneg
  warp := t.warp.prod u.warp
  weft := t.weft.prod u.weft
  eq_one := by
    change _ ⊗ₖ _ * (_ ⊗ₖ _)ᵀ = _
    rw [← kroneckerMap_transpose, ← mul_kronecker_mul, t.eq_one, u.eq_one]
    convert one_kronecker_one

open Cross (led trail)

lemma trail_total_le (x : ValuedDualFrame m (X ⊕ Y) a) (b : ValuedVolumeData) :
    (trail x.flip.gen).totalₚ b.flip ≤ (led x.gen).totalₚ b +
      Fintype.card (X ⊕ Y) * (4 * (a + m.rad)) := by
  have h := (((tends_far m).mul_const (Real.log (Fintype.card (X ⊕ Y)))).const_add
    (4 * (a + m.rad))).const_mul (Fintype.card (X ⊕ Y) : ℝ)
  rw [zero_mul, add_zero] at h
  exact le_of_tendsto_of_tendsto (Gen.tends_totalₚ ..) ((Gen.tends_totalₚ ..).add h)
    ((eventually_gt_atTop 0).mono fun _ hk => Cross.complementaryₚ x b hk hk)

theorem complements (x : ValuedDualFrame m (X ⊕ Y) a) (b : ValuedVolumeData) :
    |(led x.gen).totalₚ b - (trail x.flip.gen).totalₚ b.flip| ≤
      Fintype.card (X ⊕ Y) * (4 * (a + m.rad)) := by
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  have h := (x.flip.reindex (Equiv.sumComm Y X)).trail_total_le b.flip
  rw [ValuedVolumeData.flip_flip, Fintype.card_congr (Equiv.sumComm Y X)] at h
  exact ⟨h, x.trail_total_le b⟩

theorem total_near (x : ValuedDualFrame m X a) (b : ValuedVolumeData) :
    |x.gen.totalₚ b| ≤ Fintype.card X * (4 * (a + m.rad)) := by
  have h := (x.reindex (Equiv.sumEmpty X Empty)).complements b
  rw [Gen.total_emptyₚ (X := Empty), sub_zero, Fintype.card_congr (Equiv.sumEmpty X Empty)] at h
  exact h

end ValuedDualFrame

/-- Align with the span of selected rows of a rotation. -/
lemma exists_turnₚ {A : Matrix X Y ℂ} (h : Surj A) {i : X → Y} (hi : Injective i) :
    ∃ (B : Matrix X X ℂ) (V : Matrix Y Y ℂ), Surj B ∧ ValuedOrthonormalRows V ∧
      A = B * (probe i * V) := by
  obtain ⟨s, f, V, hf, hV, e⟩ := ValuedSVD.exists_picked h
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair i f hi hf
  refine ⟨_, _, s.left_mul.surj.mul (keys_surjₚ s.pitch),
    (ValuedOrthonormalRows.probe σ.injective).mul hV, s.eq_mul.trans ?_⟩
  congr 1
  rw [e, probe_mul, probe_mul, probe_mul]
  ext x y
  exact congrArg (fun z => V z y) (hσ x).symm

end TensorBound

open TensorBound
namespace Gen

def Twined (g : Gen X) (a : ℝ) : Prop :=
  ∃ (m : PortLayout) (x : ValuedDualFrame m X a), g = x.gen

/-- Align the K row-span and expand X, getting a twine. -/
lemma Small.liftₚ {K : Type} [Fintype K] {g : Gen (K ⊕ X)} {d : ℝ}
    (h : g.Small a d) :
    ∃ c : Lift g, c.big.Twined a ∧ Fintype.card (K ⊕ c.Z) ≤ d := by
  let s := ValuedSVD.choose _ g.surj
  obtain ⟨Z, _, z, hd, R, _, e⟩ := h.expandₚ s
  let f := Equiv.sumAssoc K X Z
  let x := z.reindex f.symm
  let I := probe (f ∘ Sum.inl)
  let A := (s.left * keysₚ s.pitch * R) * I
  have eq : g.mat = A * x.warp.mat := by
    have u : I * x.warp.mat = z.warp.mat.submatrix Sum.inl id := by
      unfold I
      rw [probe_mul]
      change (z.warp.mat.submatrix f.symm id).submatrix _ _ = _
      ext
      simp
    refine s.eq_mul.trans ?_
    unfold A
    rw [Matrix.mul_assoc _ I, u, Matrix.mul_assoc _ R, e]
  let P := probe (Sum.inl : K → K ⊕ X)
  have surj : Surj (P * A) := by
    have g' : Surj (P * A * x.warp.mat) := by
      rw [Matrix.mul_assoc, ← eq, probe_mul]
      exact (front g).surj
    exact Surjective.of_comp (g := x.warp.mat.mulVec)
      (by simpa only [Surj, comp_def, mulVec_mulVec] using g')

  obtain ⟨B, V, hB, hV, hBV⟩ := exists_turnₚ surj Sum.inl_injective
  obtain ⟨y, ey⟩ := x.turn V hV
  let c : Lift g := {
    Z := X ⊕ Z
    full := y.warp.mat
    surj := y.fresh.surj
    sub := fun v hv => by
      have hy : x.warp.mat *ᵥ v = 0 := (bij_of_surj hV.surj rfl).injective (by
        rw [mulVec_mulVec, ← ey, mulVec_zero, hv])
      rw [eq, ← mulVec_mulVec, hy, mulVec_zero]
    rot := B
    bij := bij_of_surj hB rfl
    top := fun v => by
      rw [← probe_mulVec, ← probe_mulVec, ey, eq]
      simp only [mulVec_mulVec, ← Matrix.mul_assoc]
      rw [hBV, ← Matrix.mul_assoc] }
  exact ⟨c, ⟨_,y,rfl⟩,
    (show (Fintype.card (K ⊕ X ⊕ Z) : ℝ) ≤ d by rwa [← Fintype.card_congr f])⟩

end Gen
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
