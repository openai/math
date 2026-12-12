module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TapNormalization
import OAI.NumberTheory.Transcendence.MatrixApprox.PiKronecker

/-!
# Multi-tap negative tile

We only need to construct an equivalent rational tile in the cold world.
Manufacturing here is cold; kernels don't need coefficient norm bounds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open OAI.NumberTheory.Transcendence.Schanuel Presentation GHZ PhaseCost Tensor Tensor.Flat Matrix
open scoped ComplexConjugate Classical

variable {a b : ℝ} {X : Type} [Fintype X] {g : AddCommGroup X}
variable (F : Table g)

lemma Table.surj : Surj F.wing :=
  Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨_, F.mul_conjTranspose⟩

namespace Taps

variable (p : Taps a b)

/-- Fourier transform of tapped copy (frequency at all taps). -/
@[implicit_reducible] def mode (p : Taps a b) (F : Table g) : Tile X :=
  (p.tile X).push F.wing F.surj

lemma read_mode (x : X) (f) :
    PhaseCost.read ((p.mode F).gen.mat x) f =
      ∑ i, F.wing x i * f (fun _ => i) := by
  change ((F.wing * (p.tile X).gen.mat).mulVec f) x = _
  rw [← Matrix.mulVec_mulVec]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (read_tile p X i f)

lemma income_mode {z : Profile} (hz : z.Tight) (s : Side) :
    income z s (p.mode F) = 0 := by
  simp only [income, mode, Tile.push, Gen.coldVolume_push _ _ (.zero _)]
  exact p.income_tile X hz s

lemma mode_triple : (triple g a b).Made (p.mode F) := by
  obtain ⟨i,hi⟩ := p.has_a
  obtain ⟨j,hj⟩ := p.has_b
  refine ⟨rfl, Matrix.of fun k u =>
    conj (F.wing u.1 (k i)) * (conj (F.wing u.2.1 (k j)) * conj (F.wing u.2.2 (k j))), ?_, ?_⟩
  · apply Layout.Pure.tp
    change Layout.Pure _ (fun x : (p.J → X) × (X × X × X) =>
      conj (F.wing x.2.1 (x.1 i)) *
        (conj (F.wing x.2.2.1 (x.1 j)) * conj (F.wing x.2.2.2 (x.1 j))))
    refine Layout.Pure.mul (Layout.At.pure (s := wall a) ?_) (Layout.At.pure (s := wall b) ?_)
    · intro x y h
      dsimp only
      rw [(h.2 a rfl).1 rfl, h.1 a rfl i hi.symm]
    · intro x y h
      dsimp only
      rw [(h.2 b rfl).2.1 rfl, (h.2 b rfl).2.2 rfl, h.1 b rfl j hj.symm]
  · ext x ⟨y,z,w⟩
    rw [triple_mat, ← add_assoc, ← F.triple]
    exact (read_mode F p x (fun k =>
      conj (F.wing y (k i)) * (conj (F.wing z (k j)) * conj (F.wing w (k j))))).trans
      (by simp_rw [mul_assoc])

open MatrixApprox

lemma mode_spot {z : Profile} (hz : z.Tight) {d : Finset ℝ} (hp : p.palette ⊆ d) :
    ∃ r, Spot z d r ∧ (p.mode F).Made r := by
  let c := rt X * rt X ^ Fintype.card p.J
  have hc : c ≠ 0 := mul_ne_zero rt_ne_zero (pow_ne_zero _ rt_ne_zero)
  let A := c • piKronecker fun _ : p.J => F.wingᴴ
  let B := c⁻¹ • piKronecker fun _ : p.J => F.wing
  have hAB : A * B = 1 := by
    unfold A B
    simp [← piKronecker_mul, smul_smul, hc]
  have hsurj : Surj A := Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨B,hAB⟩
  let r : Tile X := {
    gen := {
      portLayout := p.portLayout X
      mat := (show Matrix X (p.J → X) ℂ from (p.mode F).gen.mat) * A
      surj := (p.mode F).gen.surj.mul
        hsurj
    }
    pay := (p.mode F).pay
  }
  have htp (u : ℂ) (G : Matrix X X ℂ) :
      TP ((p.portLayout X).bank.prod (p.portLayout X).bank)
        (ThermalPrice.vec (u • piKronecker fun _ => G)) 0 := by
    apply Layout.Pure.tp
    change Layout.Pure _ (fun w : (p.J → X) × (p.J → X) => u * ∏ i, G (w.1 i) (w.2 i))
    refine Layout.Pure.mul (Layout.pure_const ..) (Layout.pure_prod fun i _ =>
      Layout.At.pure (s := wall (p.site i)) fun x y h =>
        congrArg₂ G (h.1 _ rfl i rfl) (h.2 _ rfl i rfl))
  have h : r.Made (p.mode F) := ⟨rfl, A, htp _ _, rfl⟩
  have k : (p.mode F).Made r := by
    refine ⟨rfl, B, htp _ _, ?_⟩
    let M : Matrix X (p.J → X) ℂ := (p.mode F).gen.mat
    change M * A * B = M
    rw [Matrix.mul_assoc, hAB, Matrix.mul_one]
  refine ⟨r, ⟨?_, (p.sites_modem X).trans (Finset.insert_subset_insert _ hp), fun s =>
    ((h.income_le hz s).antisymm (k.income_le hz s)).trans (income_mode F p hz s)⟩, k⟩
  intro x y
  change PhaseCost.read ((p.mode F).gen.mat x) (fun k => A k y) ∈ (⊥ : Subfield ℂ)
  rw [read_mode]
  convert (show (∑ i, F.χ i (x + ∑ j, -y j)) ∈ (⊥ : Subfield ℂ) by
    rw [F.sum]; split; exact natCast_mem ..; exact zero_mem _) using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [A, Matrix.smul_apply, smul_eq_mul, piKronecker_apply,
    conjTranspose_apply, ← starRingEnd_apply, Table.conj_wing]
  simp only [Table.wing_apply, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    c, AddChar.map_add_eq_mul]
  have hprod (s : Finset p.J) : F.χ i (∑ j ∈ s, -y j) = ∏ j ∈ s, F.χ i (-y j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j _ hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, AddChar.map_add_eq_mul, ih]
  rw [hprod]
  field_simp [rt_ne_zero]

end Taps
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
