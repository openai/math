module

public import OAI.NumberTheory.RankCircuits.LT.Finite.Pad.Surface

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Pad

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {s : Finset Nat.Primes}

namespace Surface
open GL2 Amp

variable {C : Carpet K s} (S : Surface C) {f : GL2 (Ade K) → ℂ}

def aim (x : C.grid) := Bin.postG (S.chart x)

@[fun_prop] lemma continuous_aim : Continuous S.aim := by unfold aim; fun_prop

lemma aim_col (x y : C.grid) : S.aim (S.col x y) = S.aim x * S.aim y := by
  rw [aim,chart_col,map_mul]; rfl

@[no_expose] def W : Amp (GL2 (Ade K)) :=
  ((flat C.grid).weigh (fun x => star (S.χ x))).push S.aim

lemma eval (hf : Continuous f) :
    S.W f = flat C.grid (fun x => star (S.χ x) * f (S.aim x)) := by
  rw [W,push_apply _ (by fun_prop) hf, weigh_apply _ (by fun_prop) (by fun_prop)]

lemma χ_unit (x : C.grid) : S.χ x * star (S.χ x) = 1 := by
  rw [Complex.star_def, Complex.mul_conj', norm_χ]; simp

lemma untwist (x : C.grid) (hf : Continuous f) :
    S.χ x * S.W (fun g => f ((S.aim x)⁻¹ * g)) = S.W f := by
  rw [eval _ (by fun_prop), eval _ hf, ← eval_left _ _ (by fun_prop),
    ← S.flat_col x (by fun_prop)]
  refine flat_congr fun y => ?_
  rw [χ_col, aim_col, inv_mul_cancel_left, star_mul',
    mul_assoc, ← mul_assoc (S.χ x), χ_unit, one_mul]

lemma eigen (x : C.grid) : point (S.aim x) * S.W = S.χ x • S.W := by
  ext f hf
  rw [point_mul_apply _ _ hf, Amp.smul_apply]
  have h := S.untwist x (f := fun g => f (S.aim x * g)) (by fun_prop)
  simpa only [mul_inv_cancel_left] using h.symm

lemma star_eval (hf : Continuous f) :
    (star S.W) f = flat C.grid (fun x => S.χ x * f ((S.aim x)⁻¹)) := by
  rw [star_apply _ hf, eval _ (by fun_prop)]
  conv => rhs; rw [← flat_mirror, mirror_apply _ (by fun_prop)]
  simp only [star_mul']

lemma star_left : star S.W * S.W = S.W := by
  ext f hf
  rw [mul_apply _ _ hf, star_eval _ (by fun_prop)]
  exact flat_value fun x => S.untwist x hf

lemma selfadj : star S.W = S.W := by
  have h := congrArg star S.star_left
  rw [star_mul, star_star, S.star_left] at h
  exact h.symm

lemma idem : S.W * S.W = S.W := by simpa only [S.selfadj] using S.star_left

lemma pair (hf : Continuous f) :
    S.W f = flat (C.grid × C.grid) (fun z =>
      S.χ z.1 * (star (S.χ z.2) * f ((S.aim z.1)⁻¹ * S.aim z.2))) := by
  rw [flat_pair (by fun_prop)]
  symm
  refine flat_value fun x => ?_
  have h := S.untwist x hf
  rw [eval _ (by fun_prop), ← eval_left _ _ (by fun_prop)] at h
  exact h

lemma rooted : S.W.Local (badPlaces K (s : Set Nat.Primes)ᶜ) := by
  intro f g hf hg e
  rw [eval _ hf, eval _ hg]
  exact flat_congr fun x => congrArg _ (e (Bin.rooted_postG (S.chart x)))

lemma level : ∀ᶠ g in 𝓝 1, Rooted (badPlaces K (s : Set Nat.Primes)ᶜ) g →
    point g * S.W = S.W := by
  have ht := (continuous_map (Bin.continuous_read s (K := K))).tendsto 1
  rw [map_one] at ht
  filter_upwards [ht.eventually S.covers] with g h hg
  obtain ⟨x,hx,hχ⟩ := h
  have e : S.aim x = g := by rw [aim,hx,Bin.postG_read hg]
  rw [← e, eigen, hχ, one_smul]

end Surface

end Pad

end OAI.NumberTheory.RankCircuits.LT
