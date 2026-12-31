module

public import OAI.NumberTheory.Langlands.Witt.Laurent.Order
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# p-adic topology and norm on the rational Witt ring

Instances scoped `OAI.NumberTheory.Langlands.Witt.Laurent.PAdic`. Normalized with `‖p‖ = 1 / p`
(in the nontrivial case).
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Witt.Laurent

open AG Filter

section
variable (p : ℕ)

/-- Convert orders to radii. -/
@[expose] def radius (v : WithTop ℤ) : ℝ :=
  WithTop.recTopCoe 0 (fun a => (p : ℝ)^(-a)) v

@[simp] lemma radius_top : radius p ⊤ = 0 := rfl
lemma radius_coe (a : ℤ) : radius p a = (p : ℝ)^(-a) := rfl

variable [Fact p.Prime]

private lemma p_gt_one : 1 < (p : ℝ) := by
  exact_mod_cast (Fact.out : p.Prime).one_lt

private lemma p_pos : 0 < (p : ℝ) := zero_lt_one.trans (p_gt_one p)

lemma radius_strictAnti : StrictAnti (radius p) := by
  rintro (_ | a) (_ | b) h
  · exact (lt_irrefl _ h).elim
  · exact (not_top_lt h).elim
  · exact zpow_pos (p_pos p) _
  · exact zpow_right_strictMono₀ (p_gt_one p) (neg_lt_neg (WithTop.coe_lt_coe.mp h))

lemma radius_nonneg (v : WithTop ℤ) : 0 ≤ radius p v :=
  (radius_strictAnti p).antitone le_top

lemma radius_pos (a : ℤ) : 0 < radius p a := zpow_pos (p_pos p) _

lemma radius_add (v w : WithTop ℤ) : radius p (v+w) = radius p v * radius p w := by
  cases v with
  | top => simp
  | coe a =>
    cases w with
    | top => simp
    | coe b =>
      rw [← WithTop.coe_add, radius_coe, radius_coe, radius_coe,
        neg_add, zpow_add₀ (p_pos p).ne']

lemma radius_small {r : ℝ} (hr : 0 < r) : ∃ a : ℤ, radius p a < r := by
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt r⁻¹ (p_gt_one p)
  exact ⟨a, by rw [radius_coe, zpow_neg, zpow_natCast]
               exact (inv_lt_comm₀ (pow_pos (p_pos p) _) hr).mpr ha⟩

end

variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [CommRing R] [PerfectRing R p] [ZeroCast R p]

lemma radius_triangle (x y z : Laurent p R) :
    radius p (x-z).ord ≤ max (radius p (x-y).ord) (radius p (y-z).ord) := by
  rw [← (radius_strictAnti p).antitone.map_min]
  exact (radius_strictAnti p).antitone (by simpa using min_ord_le_ord_add (x-y) (y-z))

namespace PAdic

scoped instance : NormedCommRing (Laurent p R) where
  norm x := radius p x.ord
  dist x y := radius p (x-y).ord
  dist_self x := by simp
  dist_comm x y := by rw [← neg_sub y x, ord_neg]
  dist_triangle x y z := (radius_triangle x y z).trans
    (max_le (le_add_of_nonneg_right (radius_nonneg _ _))
            (le_add_of_nonneg_left (radius_nonneg _ _)))

  eq_of_dist_eq_zero {x y} h :=
    sub_eq_zero.mp (ord_eq_top.mp ((radius_strictAnti p).injective h))
  dist_eq x y := by rw [add_comm, ← sub_eq_add_neg, ← neg_sub x y, ord_neg]
  norm_mul_le x y := ((radius_strictAnti p).antitone (add_ord_le_ord_mul x y)).trans
    (radius_add _ _ _).le

scoped instance : IsUltrametricDist (Laurent p R) := ⟨radius_triangle⟩

scoped instance [Nontrivial R] : NormOneClass (Laurent p R) where
  norm_one := by
    change radius p _ = _
    rw [ord_one]
    simpa using radius_coe p 0

end PAdic

open scoped PAdic

lemma norm_eq_radius (x : Laurent p R) : ‖x‖ = radius p x.ord := rfl

lemma norm_eq_zpow {x : Laurent p R} {a : ℤ} (h : x.ord = ↑a) :
    ‖x‖ = (p : ℝ)^(-a) := by rw [norm_eq_radius, h, radius_coe]

lemma norm_mul_eq [NoZeroDivisors R] (x y : Laurent p R) :
    ‖x*y‖ = ‖x‖ * ‖y‖ := by
  simp [norm_eq_radius, ord_mul, radius_add]

namespace PAdic

variable {k : Type*} [Field k] [PerfectRing k p] [ZeroCast k p]

scoped instance : NormedField (Laurent p k) where
  norm_mul := norm_mul_eq
  dist_eq := SeminormedAddGroup.dist_eq

end PAdic


variable {x y : Laurent p R} {a : ℤ}

lemma fil_iff_norm_le :
    x.Fil a ↔ ‖x‖ ≤ radius p a :=
  le_ord_iff.symm.trans (radius_strictAnti p).le_iff_ge.symm

lemma fil_sub_iff_dist_le :
    (x-y).Fil a ↔ dist x y ≤ radius p a :=
  fil_iff_norm_le

lemma isOpen_fil (a : ℤ) : IsOpen {x : Laurent p R | x.Fil a} := by
  convert IsUltrametricDist.isOpen_closedBall (0 : Laurent p R) (radius_pos p a).ne' using 1
  ext; simp [fil_iff_norm_le]

lemma isClosed_fil (a : ℤ) : IsClosed {x : Laurent p R | x.Fil a} := by
  simp only [fil_iff_norm_le]
  exact isClosed_le continuous_norm continuous_const

lemma nhds_basis_fil (x : Laurent p R) :
    (nhds x).HasBasis (fun _ => True) (fun a : ℤ => {y | (y-x).Fil a}) := by
  refine Metric.nhds_basis_closedBall.to_hasBasis ?_ ?_
  · intro ε hε
    obtain ⟨a, ha⟩ := radius_small p hε
    exact ⟨a, trivial, fun _ hy => le_trans (fil_sub_iff_dist_le.mp hy) ha.le⟩
  · exact fun a _ => ⟨_, radius_pos p a, fun _ => fil_sub_iff_dist_le.mpr⟩


namespace PAdic

scoped instance : CompleteSpace (Laurent p R) := by
  refine Metric.complete_of_cauchySeq_tendsto ?_
  intro u hu
  have h (a : ℤ) : ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ i < a, (u m).digit i = (u n).digit i := by
    obtain ⟨N, h⟩ := Metric.cauchySeq_iff.mp hu _ (radius_pos p a)
    exact ⟨N, fun m hm n hn =>
      fil_sub_iff.mp (fil_sub_iff_dist_le.mpr (h m hm n hn).le)⟩
  choose N h using h
  let d (i : ℤ) := (u (N (i+1))).digit i
  have hd (a : ℤ) (m) (hm : N a ≤ m) (i) (hi : i < a) : (u m).digit i = d i :=
    (h a m hm (max (N a) (N (i+1))) (le_max_left ..) i hi).trans
      (h (i+1) _ (le_max_right ..) _ le_rfl i (lt_add_one i))
  obtain ⟨b, hb⟩ := (u (N 0)).eventually_digit_zero
  obtain ⟨v, hv⟩ := exists_digit (p := p) d
    ⟨min 0 b, fun i hi => (hd 0 _ le_rfl i (by omega)).symm.trans (hb i (by omega))⟩
  refine ⟨v, (nhds_basis_fil v).tendsto_right_iff.mpr fun a _ => ?_⟩
  exact eventually_atTop.mpr ⟨N a, fun m hm =>
    fil_sub_iff.mpr fun i hi => (hd a m hm i hi).trans (hv i).symm⟩

end PAdic

lemma norm_map_le {S : Type*} [CommRing S] [PerfectRing S p] [ZeroCast S p]
    (f : R →+* S) (x : Laurent p R) : ‖map f x‖ ≤ ‖x‖ :=
  (radius_strictAnti p).antitone (ord_le_ord_map f x)

lemma continuous_map {S : Type*} [CommRing S] [PerfectRing S p] [ZeroCast S p]
    (f : R →+* S) : Continuous (map (p := p) f) := by
  apply LipschitzWith.continuous (K := 1)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simpa [dist_eq_norm] using norm_map_le f (x-y)

@[simp] lemma norm_frob (x : Laurent p R) : ‖frob x‖ = ‖x‖ := by
  simp [norm_eq_radius]

lemma continuous_frob : Continuous (frob (p := p) (R := R)) :=
  continuous_map _

@[simp] lemma norm_p [Nontrivial R] : ‖(p : Laurent p R)‖ = (p : ℝ)⁻¹ := by
  simpa using norm_eq_zpow (ord_p (p := p) (R := R))


omit [PerfectRing R p] in
lemma algebraMap_p_zpow (a : ℤ) :
    algebraMap ℚ_[p] (Laurent p R) ((p : ℚ_[p]) ^ a) = pz p R a := by
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let u := Units.mk0 _ hp
  let f := Units.map (algebraMap ℚ_[p] (Laurent p R)).toMonoidHom
  have h : f u = pu p R := Units.ext (map_natCast (algebraMap ℚ_[p] (Laurent p R)) p)
  calc
    _ = ↑(f (u ^ a)) := congrArg (algebraMap _ _) (Units.val_zpow_eq_zpow_val u a).symm
    _ = _ := by rw [map_zpow, h]; rfl

lemma norm_algebraMap_le (x : ℚ_[p]) :
    ‖algebraMap _ (Laurent p R) x‖ ≤ ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  let a := x.valuation
  let b : ℤ_[p] := ⟨p ^ (-a) * x, by
    rw [norm_mul, Padic.norm_p_zpow, Padic.norm_eq_zpow_neg_valuation hx,
      ← zpow_add₀ (p_pos p).ne']; simp [a]⟩
  have hb : algebraMap _ ℚ_[p] b = p ^ (-a) * x := rfl
  rw [Padic.norm_eq_zpow_neg_valuation hx, ← radius_coe, ← fil_iff_norm_le]
  have h : (algebraMap _ (Laurent p R) b).Fil 0 := fil_of _
  rw [IsScalarTower.algebraMap_apply _ ℚ_[p], hb, map_mul, algebraMap_p_zpow,
    fil_pz_mul] at h
  simpa using h


namespace PAdic
scoped instance : NormedAlgebra ℚ_[p] (Laurent p R) where
  norm_smul_le x y := by
    rw [Algebra.smul_def]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_algebraMap_le _) (norm_nonneg _))
end PAdic

end OAI.NumberTheory.Langlands.Witt.Laurent
