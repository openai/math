module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Weight
public import OAI.NumberTheory.Langlands.PeriodRealization
public import OAI.ArithmeticGeometry.Langlands.Sen.CC.CCTrunc
public import OAI.ArithmeticGeometry.Langlands.FF.Interpolation.InterpolationAPI

/-!
# Lifting a defect

For a weight a little less than J, find sections g and s with s = gR
to order J (on every sheet). Nonvanishing comes from the negative
weight vanishing theorem.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open ArithmeticGeometry.Langlands.FF ArithmeticGeometry.Langlands.Sen.CC

variable [PeriodRings] [PeriodRingModel] {p : ℕ} [Fact p.Prime]
variable {J M : ℕ}

lemma clear_dvr (h : M ≤ J) (x : Trunc p J) (y : BdRPlus p)
    (hx : Trunc.res p h x ≠ 0) (he : x * Trunc.proj p J y = 0) :
    BdRPlus.t p ^ (J - (M-1)) ∣ y := by
  obtain ⟨z,rfl⟩ := Trunc.proj_surjective p J x
  rw [Trunc.res_proj] at hx
  obtain ⟨n,u,rfl⟩ := (BdRPlus.dvr p).factor (show z ≠ 0 by rintro rfl; exact hx (map_zero _))
  have hn : n < M := by
    by_contra! hd
    exact hx ((Trunc.proj_eq_zero ..).mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ hd) _))
  rw [← map_mul, Trunc.proj_eq_zero, mul_assoc] at he
  have hle : n+(J-(M-1)) ≤ J := by omega
  have hd := (pow_dvd_pow _ hle).trans he
  rwa [pow_add, mul_dvd_mul_iff_left (pow_ne_zero n (BdRPlus.t_ne_zero p)),
    u.isUnit.dvd_mul_left] at hd

variable [Theory] [Theta] [PeriodRealization]

def cut (J : ℕ) : Ann p .unit →ₐ[ℚ_[p]] Trunc p J :=
  (Trunc.proj p J).comp (BdRPlus.ofCircle p)

def cutAt (J i : ℕ) : Plus p →ₐ[ℚ_[p]] Trunc p J :=
  (cut J).comp (sheet .unit i)

variable [TLaws]

lemma dvd_circle (x : Ann p .unit) (m : ℕ) :
    BdRPlus.t p ^ m ∣ BdRPlus.ofCircle p x ↔ t p (Cp p) .unit ^ m ∣ x := by
  rw [← BdRPlus.ofCircle_t]
  exact (BdRPlus.hull p).pow_dvd_ι x m

lemma cut_eq_zero (x : Ann p .unit) :
    cut J x = 0 ↔ t p (Cp p) .unit ^ J ∣ x :=
  (Trunc.proj_eq_zero p J).trans (dvd_circle x J)

lemma cut_onto : Function.Surjective (cut (p := p) J) := by
  intro x
  obtain ⟨z,rfl⟩ := Trunc.proj_surjective p J x
  obtain ⟨y,hy⟩ := (BdRPlus.hull p).approx z J
  refine ⟨y, Eq.symm ?_⟩
  rw [← sub_eq_zero, cut, AlgHom.comp_apply, ← map_sub, Trunc.proj_eq_zero, ← BdRPlus.ofCircle_t]
  exact hy

variable [Interpolation] {d : Type} [Fintype d]

theorem lift_matrix (h : M ≤ J) (R : Matrix d d (Trunc p J))
    (hn : R.map (Trunc.res p h) ≠ 0)
    (w : Grade)
    (hd : J * Fintype.card (d × d) * w.h ≤ (Fintype.card (d × d) + 1)*w.d)
    (hu : w.d < (J-(M-1))*w.h) :
    ∃ (g : Plus p) (s : Matrix d d (Plus p)), g ≠ 0 ∧ s ≠ 0 ∧
      Eig w g ∧ (∀ i j, Eig w (s i j)) ∧
      ∀ k < w.h, s.map (cutAt J k) = cutAt J k g • R := by
  choose r hr using fun ij : d × d => cut_onto (R ij.1 ij.2)
  obtain ⟨x,hx,hf,hcon⟩ := Interpolation.lift w.pos hd r
  let g := x none
  let s := Matrix.of fun i j => x (some (i,j))
  have hm (k) (hk : k < w.h) : s.map (cutAt J k) = cutAt J k g • R := by
    ext i j
    have hz : cut J (sheet .unit k (s i j) - r (i,j)*sheet .unit k g) = 0 :=
      (cut_eq_zero _).mpr (hcon (i,j) k hk)
    rw [map_sub, sub_eq_zero, map_mul, hr, mul_comm] at hz
    exact hz
  have hg : g ≠ 0 := by
    intro he
    apply hx
    funext a
    rcases a with _|⟨i,j⟩
    · exact he
    · have hd' : w.d < J*w.h := hu.trans_le (Nat.mul_le_mul_right _ (Nat.sub_le ..))
      refine Interpolation.vanishing hd' _ (hf _) fun k hk => ?_
      specialize hm k hk
      rw [he, map_zero, zero_smul] at hm
      exact (cut_eq_zero _).mp (congrFun (congrFun hm i) j)
  refine ⟨g,s,hg,?_,hf none,fun i j => hf (some (i,j)),hm⟩
  intro he
  refine hg (Interpolation.vanishing hu g (hf none) ?_)
  obtain ⟨i,j,hij⟩ : ∃ i j, Trunc.res p h (R i j) ≠ 0 := by
    by_contra! hn'
    exact hn (Matrix.ext hn')
  intro k hk
  refine (dvd_circle _ _).mp (clear_dvr h _ _ hij ?_)
  specialize hm k hk
  rw [he, Matrix.map_zero _ (map_zero _)] at hm
  rw [mul_comm]
  exact congrFun (congrFun hm.symm i) j

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
