module

public import OAI.NumberTheory.Langlands.Near.Scope
public import OAI.NumberTheory.Langlands.Near.Wind
public import OAI.ArithmeticGeometry.Langlands.Sen.TateAPI
public import OAI.ArithmeticGeometry.Langlands.FF.GaloisLog

/-!
# Choosing the denominator via Tate
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open ArithmeticGeometry.Langlands

open FF FF.B

variable {p n : ℕ} [Fact p.Prime] {G : Subgroup (Gp p)}

def pitch (A : Type) [CommRing A] [Algebra ℚ_[p] A] (g : Gp p) :=
  algebraMap _ A (cycloQ ℚ_[p] p g)

lemma pitch_map {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ_[p] A] [Algebra ℚ_[p] B]
    (f : A →ₐ[ℚ_[p]] B) (g : Gp p) :
    f (pitch A g) = pitch B g := f.commutes _

lemma pitch_unit {A : Type} [CommRing A] [Algebra ℚ_[p] A] (g : Gp p) :
    IsUnit (pitch A g) :=
  ((Group.isUnit g).map _).map _

private lemma lose [Sen.TateH0] (ho : IsOpen (G : Set (Gp p))) {x : Cp p} {i j : ℕ}
    (ne : j ≠ i)
    (h : ∀ g : G, (g • x) * pitch (Cp p) g.val^j = pitch (Cp p) g.val^i * x) : x = 0 := by
  apply Sen.TateH0.twist ho (n := (j : ℤ)-i) (by omega)
  intro g
  rw [zpow_sub₀ (cycloQ_ne_zero _ _), zpow_natCast, zpow_natCast,
    Algebra.smul_def, map_div₀, map_pow, map_pow]
  change pitch (Cp p) g.val ^ j / pitch (Cp p) g.val ^ i * _ = x
  rw [div_mul_eq_mul_div, mul_comm _ (g • x), h, mul_div_cancel_left₀]
  exact ((pitch_unit _).pow i).ne_zero

private lemma rest [Sen.TateH0] (ho : IsOpen (G : Set (Gp p)))
    {V : Type} [AddCommGroup V] [Module (Cp p) V] [FiniteDimensional (Cp p) V]
    (f : G → V →+ V) (hf : ∀ g (x : Cp p) v, f g (x • v) = (g • x) • f g v) :
    ∃ d : ℕ, ∀ v, (∀ g, f g v = pitch (Cp p) g.val ^ (d+1) • v) → v = 0 := by
  by_contra! hn
  choose v ev nv using hn
  suffices LinearIndependent (Cp p) v from @not_finite ℕ _ this.finite
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    intro x hx
    rw [Finset.sum_insert h] at hx
    by_cases z : x i = 0
    · rw [z, zero_smul, zero_add] at hx
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact z
      · exact ih _ hx _ hj
    let y (j) := -(x i)⁻¹ * x j
    have e : ∑ j ∈ s, y j • v j = v i := by
      simp only [y, mul_smul, ← Finset.smul_sum]
      rw [eq_neg_of_add_eq_zero_right hx, smul_neg, neg_smul, inv_smul_smul₀ z, neg_neg]
    exfalso
    refine nv i (e.symm.trans (Finset.sum_eq_zero fun j hj => ?_))
    suffices y j = 0 by rw [this, zero_smul]
    refine lose ho (j := j+1) (i := i+1)
      (fun he => h (Nat.add_right_cancel he ▸ hj)) (fun g => ?_)
    let w (j : ℕ) := pitch (Cp p) g.val ^ (j+1)
    refine sub_eq_zero.mp (ih (fun k => (g • y k) * w k - w i * y k) ?_ j hj)
    simp only [sub_smul, mul_smul, Finset.sum_sub_distrib]
    rw [← Finset.smul_sum (r := w i), e]
    change _ - pitch (Cp p) g.val ^ (i+1) • v i = 0
    rw [← ev, ← e, map_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun k _ => by rw [hf, ev]

namespace Scope
variable [Theory] (D : Scope p)

def song (g : Gp p) : Voice (ray p D.I) g where
  χ := pitch _ g
  map := galois _ g
  le _ := (norm_smul_galois ..).le
  tint x := smul_teich _ _ (fun _ => x.property)
  period := (smul_t g).trans (Algebra.smul_def ..)

open NearDisc

variable [Theta] [TLaws] [Divisors] [Sen.TateH0]

lemma lull (ho : IsOpen (G : Set (Gp p)))
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    (W : Twist G p n H) :
    ∃ d, W.trail.Quiet (ray p D.I) d := by
  let σ (g : G) := MulSemiringAction.toAlgHom ℚ_[p] (Cp p) g.val
  let f (g : G) : Mat n (Cp p) →+ Mat n (Cp p) :=
    { toFun := fun v => pour _ (W.c g 0).val * (σ g).mapMatrix v *
        pour _ ((W.c g 0)⁻¹).val
      map_zero' := by rw [map_zero, mul_zero, zero_mul]
      map_add' := fun x y => by rw [map_add, mul_add, add_mul] }
  have hf (g) (x : Cp p) (v) : f g (x • v) = (g • x) • f g v := by
    change _ * (σ g).mapMatrix (x • v) * _ = _
    rw [map_smulAlg, mul_smul_comm, smul_mul_assoc]
    rfl
  obtain ⟨d, hd⟩ := rest ho f hf
  refine ⟨d, fun a ha => ?_⟩
  have e : D.spot.mapMatrix a = 0 := by
    refine hd _ fun g => ?_
    obtain ⟨b, eb⟩ := ha (W.gust g (D.song _))
    change pour _ _ * (galois _ g.val).mapMatrix a * pour _ _ -
      pitch _ g.val ^ (d+1) • a = _ at eb
    have h := congrArg D.spot.mapMatrix eb
    have comm : D.spot.mapMatrix ((galois _ g.val).mapMatrix a) =
        (σ g).mapMatrix (D.spot.mapMatrix a) := by
      refine Matrix.ext fun i j => ?_
      change D.spot (g.val • a i j) = g.val • D.spot (a i j)
      unfold spot
      rw [AlgHom.comp_apply, AlgHom.comp_apply, res_smul, theta_smul]
    rw [map_sub, map_mul, map_mul, pour_map, pour_map, comm, map_smulAlg, map_smulAlg,
      (D.ray_dvd _).mp dvd_rfl, zero_smul, map_pow, pitch_map] at h
    exact sub_eq_zero.mp h
  choose b hb using fun i j =>
    (D.ray_dvd (a i j)).mpr (congrArg (fun v => v i j) e)
  exact ⟨Matrix.of b, Matrix.ext hb⟩

end Scope
end OAI.NumberTheory.Langlands.Near
