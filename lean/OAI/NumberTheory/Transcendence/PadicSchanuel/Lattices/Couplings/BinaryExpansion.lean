module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.Couplings.DualFrames
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.SmallSpan

/-!
# Expansion into a pair of frames

The expansion from a smallness certificate uses a zero-one coefficient matrix.
A nonarchimedean singular value decomposition identifies the normalized rows
of the original generator among the rows of a larger frame, up to isometry.
-/

public section
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.Gen

open TensorBound ThermalPrice Spectrum
open Matrix
open scoped Classical Kronecker
variable {X Y : Type} {a d : ℝ}

private def onOff (M : Matrix X Y ℂ) : Prop := ∀ i j, M i j = 0 ∨ M i j = 1

private def BinaryShade (g : Gen X) (a d : ℝ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (M : Matrix Y g.portLayout.port ℂ) (h : Surj M),
    (Gen.mk g.portLayout M h).Thread a ∧ Fintype.card Y ≤ d ∧ onOff M ∧ ContainsRows M g.mat

private lemma pulse_binary [Fintype X] [Nonempty X] [DecidableEq X]
    (net : Tensor.Layout ℝ X) : BinaryShade (pulse net) 0 (Fintype.card X) :=
  ⟨X, inferInstance, _, _, thread_pulse net, le_rfl, fun i j =>
    by by_cases e : i = j <;> simp [Matrix.one_apply, e], ContainsRows.refl _⟩

private lemma binary_shade {g : Gen X} (h : g.Small a d) : BinaryShade g a d := by
  induction h with
  | mono _ e f ih =>
    obtain ⟨Y, _, M, hm, t, c, b, q⟩ := ih
    exact ⟨Y, inferInstance, M, hm, t.mono e, c.trans f, b, q⟩
  | wire y X =>
    rw [wire_pulse]; exact pulse_binary _
  | pulse => exact pulse_binary _
  | @void X _ g =>
    let : Fintype X := Fintype.ofIsEmpty
    exact ⟨X, inferInstance, _, _, thread_empty g, by simp, isEmptyElim, ContainsRows.refl _⟩
  | push _ A _ ih =>
    obtain ⟨Y, _, M, hm, t, c, b, q⟩ := ih
    exact ⟨Y, inferInstance, M, hm, t, c, b, q.mul A⟩
  | rows _ f _ ih =>
    obtain ⟨Y, _, M, hm, t, c, b, q⟩ := ih
    exact ⟨Y, inferInstance, M, hm, t, c, b, q.rows f⟩
  | prod h k i j =>
    obtain ⟨X, _, M, hm, t, c, b, q⟩ := i
    obtain ⟨Y, _, N, hn, u, d, b', p⟩ := j
    refine ⟨X × Y, inferInstance, M ⊗ₖ N, hm.kron hn, t.prod u, ?_, ?_, q.kron p t.fresh u.fresh⟩
    · rw [Fintype.card_prod, Nat.cast_mul]
      exact mul_le_mul c d (by positivity) h.size_nonneg
    · rintro ⟨i, j⟩ ⟨r, s⟩
      rcases b i r with e | e <;> rcases b' j s with f | f <;> simp [e, f]
  | @sigma I _ _ X g _ _ _ r hr ih =>
    choose Y f M hm t c b q using ih
    let k := fun i => Gen.mk (g i).portLayout (M i) (hm i)
    refine ⟨Sigma Y, inferInstance, (Gen.sigma k).mat, (Gen.sigma k).surj,
      Thread.spun_sigma k t r hr, ?_, ?_,
      ContainsRows.stack M hm (fun i => (g i).mat) (fun i => (g i).surj) q⟩
    · rw [Fintype.card_sigma, Nat.cast_sum]
      exact Finset.sum_le_sum fun i _ => c i
    · rintro ⟨i, x⟩ p
      by_cases hp : p ∈ Set.range (PortLayout.tag (fun j => (k j).portLayout) i)
      · obtain ⟨z, rfl⟩ := hp
        rw [sigma_mat_tag]; exact b i x z
      · exact Or.inl (sigma_mat_eq_zero k i x p hp)

variable [HasFullValueGroup]

private lemma envelope {g : Gen X} (h : g.Small a d) :
    ∃ (Y : Type) (_ : Fintype Y) (l : ValuedDualFrame g.portLayout Y a),
      Fintype.card Y ≤ d ∧ ∃ A : Matrix X Y ℂ, g.mat = A * l.warp.mat := by
  obtain ⟨Y, _, M, hm, t, c, b, q⟩ := binary_shade h
  have hop : EntrywiseNormBound M 1 := by
    refine ⟨zero_le_one, fun i j => ?_⟩
    rcases b i j with e | e <;> simp [e]
  let r : ValuedFrame g.portLayout Y a := ⟨M, hop, t.tp⟩
  have e : Mᵀ = Mᴴ := by ext i j; rcases b j i with p | p <;> simp [p]
  refine ⟨Y, inferInstance, ⟨t.nonneg, r, r, ?_⟩, c, _, (q.factor t.fresh).symm⟩
  change M * Mᵀ = _
  rw [e]
  exact t.fresh.eq

lemma Small.expandₚ [Fintype X] [DecidableEq X] {g : Gen X} (h : g.Small a d) (s : ValuedSVD g.mat) :
    ∃ (Z : Type) (_ : Fintype Z) (l : ValuedDualFrame g.portLayout (X ⊕ Z) a),
      Fintype.card (X ⊕ Z) ≤ d ∧ ∃ R : Matrix X X ℂ, ValuedOrthonormalRows R ∧
        s.right = R * (l.warp.mat.submatrix Sum.inl id) := by
  obtain ⟨Y, _, x, c, A, eA⟩ := envelope h
  have ha : Surj A := by
    intro v
    obtain ⟨w, hw⟩ := g.surj v
    rw [eA, ← mulVec_mulVec] at hw
    exact ⟨_, hw⟩
  obtain ⟨t, f, V, hf, hV, e⟩ := ValuedSVD.exists_picked ha
  let b : ValuedSVD g.mat :=
    ⟨t.pitch, t.left, t.right * x.warp.mat, t.left_mul, t.right_mul.mul x.fresh,
      by rw [← Matrix.mul_assoc, ← t.eq_mul, ← eA]⟩
  obtain ⟨R, hR, eR⟩ := b.right_change s (Matrix.one_mul _).symm
  obtain ⟨y, ey⟩ := x.turn V hV
  let Z := {j : Y // j ∉ Set.range f}
  let p : X ⊕ Z ≃ Y :=
    ((Equiv.ofInjective f hf).sumCongr (.refl Z)).trans (Equiv.sumCompl (· ∈ Set.range f))
  refine ⟨Z, inferInstance, y.reindex p, by rwa [Fintype.card_congr p], R, hR, ?_⟩
  change s.right = R * y.warp.mat.submatrix f id
  change s.right = R * (t.right * _) at eR
  rwa [e, Matrix.mul_assoc, ← ey, probe_mul] at eR

end OAI.NumberTheory.Transcendence.Schanuel.Presentation.Gen
