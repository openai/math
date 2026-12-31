module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.MatchBase
public import Mathlib.RingTheory.PowerSeries.Exp
import OAI.NumberTheory.Langlands.AG.KoszETensor

/-! # Leading polynomial of a family of matches -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint

open AG Lab PowerSeries

variable {ι : Type} [Finite ι]

abbrev Dir (v : ι → ℝ) := Euler.dir (rc v)

def series (v : ι → ℝ) := rescale (Dir v) (exp _)

private lemma coeff_series (v : ι → ℝ) (j) : coeff j (series v) = expPart j v := by
  rw [series,coeff_rescale,coeff_exp,expPart,Algebra.smul_def,one_div,mul_comm]


private lemma series_add (u v : ι → ℝ) :
    series (u+v) = series u * series v := by
  simp [series,Dir,exp_mul_exp_eq_exp_add]

private lemma diff_series (v : ι → ℝ) :
    ∃ s, X * s = series v - 1 ∧ constantCoeff s = Dir v := by
  have h : X ∣ series v - 1 := X_dvd_iff.mpr (by
    rw [← coeff_zero_eq_constantCoeff_apply,map_sub,coeff_series]
    simp [expPart])
  obtain ⟨s,e⟩ := h
  refine ⟨s,e.symm,?_⟩
  rw [← coeff_zero_eq_constantCoeff_apply,← coeff_X_pow_mul s 1 0,pow_one,← e,
    map_sub,coeff_series]
  simp [expPart]

namespace Node

variable {k : Type} [Field k]

def delta (Y : Node k) (L : ELine Y.gd) : Y.K →ₗ[ℚ] Y.K :=
  WK.mul Set.inter_subset_right (WK.LE L - 1)

lemma Map.kPull_delta {Y Z : Node k} (u : Y.Map Z) (L x) :
    u.kPull (Z.delta L x) = Y.delta (L.pull u.map) (u.kPull x) := by
  rw [delta, kPull, WK.pullG_mul _ (Set.subset_univ _) u.sub _ Set.inter_subset_right,
    map_sub,WK.pull_LE,WK.pullG_one]
  rfl


def Scales (Y : Node k) (H : (ι → ℝ) →ₗ[ℝ] EPicR Y.gd)
    (n : ℕ) (x : Y.K) (P : MvPolynomial ι ℂ) : Prop :=
  ∃ s, constantCoeff s = P ∧
    ∀ (L : ELine Y.gd) v, EPicR.cls L = H v →
    ∀ j, Y.Match H j (WK.mul Set.inter_subset_right (WK.LE L) x)
      (coeff j (X^n * (series v * s)))

namespace Scales

variable {Y : Node k} {H : (ι → ℝ) →ₗ[ℝ] EPicR Y.gd}
  {n : ℕ} {x y : Y.K} {P Q : MvPolynomial ι ℂ}

lemma exactMatch (h : Y.Scales H n x P) : Y.Match H n x P := by
  obtain ⟨s,rfl,g⟩ := h
  have z := g (ELine.one _) 0 (by simp [EPicR.cls]) n
  have e : series (ι:=ι) 0 = 1 := by simp [series,Dir,constantCoeff_exp]
  have w := coeff_X_pow_mul s n 0
  rw [zero_add] at w
  rwa [WK.LE_one,WK.one_mul,e,one_mul,w,coeff_zero_eq_constantCoeff_apply] at z

lemma zero : Y.Scales H n 0 0 :=
  ⟨0,map_zero _,fun _ _ _ _ => by simp only [map_zero,mul_zero]; exact .zero⟩

lemma add (h : Y.Scales H n x P) (p : Y.Scales H n y Q) :
    Y.Scales H n (x+y) (P+Q) := by
  obtain ⟨s,rfl,g⟩ := h
  obtain ⟨t,rfl,f⟩ := p
  exact ⟨s+t,map_add ..,fun _ _ e _ => by
    rw [map_add,mul_add,mul_add,map_add]
    exact (g _ _ e _).add (f _ _ e _)⟩

lemma smul (h : Y.Scales H n x P) (q : ℚ) : Y.Scales H n (q • x) (q • P) := by
  obtain ⟨s,rfl,g⟩ := h
  exact ⟨q • s,map_rat_smul ..,fun _ _ e _ => by
    rw [map_smul,mul_smul_comm,mul_smul_comm,map_rat_smul]
    exact (g _ _ e _).smul _⟩

lemma delta (h : Y.Scales H n x P) {M v} (m : EPicR.cls M = H v) :
    Y.Scales H (n+1) (Y.delta M x) (Dir v * P) := by
  obtain ⟨s,rfl,g⟩ := h
  obtain ⟨r,d,c⟩ := diff_series v
  refine ⟨r*s,by rw [map_mul,c],fun L u e j => ?_⟩
  have eq : X^(n+1) * (series u * (r*s)) =
      X^n * (series (u+v) * s) - X^n * (series u * s) := by
    rw [pow_succ, series_add, ← mul_sub, ← sub_mul]
    rw [show series u * series v - series u = series u * (series v - 1) by ring]
    rw [← d]; ring
  rw [eq,map_sub,Node.delta,map_sub,LinearMap.sub_apply,WK.one_mul,map_sub,
    ← WK.mul_assoc Set.inter_subset_left Set.inter_subset_right, ← WK.LE_mul]
  refine (g _ _ ?_ _).sub (g _ _ e _)
  rw [map_add,← e,← m]
  simp [EPicR.cls]


lemma unit (sub : Set.univ ⊆ Y.cap) :
    Y.Scales H 0 (WK.enlarge sub 1) 1 := by
  refine ⟨1,map_one _,fun L u e j => ?_⟩
  rw [pow_zero,one_mul,mul_one,coeff_series]
  convert Match.line (X:=Y) L sub e using 1
  conv_rhs => rw [← WK.mul_one (WK.LE L)]
  rw [WK.LE,WK.one_eq, WK.enlarge_of,WK.mul_of,WK.mul_of,WK.enlarge_of]

lemma slice {d : EStamp Y.gd} (sub : d.supp ⊆ Y.cap)
    {u} (e : -EPicR.cls d.L = H u) :
    Y.Scales H 1 (WK.koszE d sub) (Dir u) := by
  obtain ⟨r,g,c⟩ := diff_series (-u)
  refine ⟨-r,by simp [c,Dir],fun L v f j => ?_⟩
  rw [pow_one,mul_neg,mul_neg,mul_left_comm,g,mul_sub,mul_one,neg_sub,← series_add,
    map_sub,coeff_series,coeff_series]
  exact Match.slice L d sub f (by rw [map_neg,← e,neg_neg])

end Scales
end Node
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
