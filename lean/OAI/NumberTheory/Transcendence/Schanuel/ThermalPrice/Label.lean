module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Archimedean
public import OAI.NumberTheory.Transcendence.Tensor.Flat.Upgrade

/-!
## Exact labeling
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

lemma label_ne (J X : Type) [Nonempty X] : shared J X K ≠ 0 :=
  fun h => by simpa [shared] using congrFun h (fun _ => Classical.arbitrary X)

lemma label_embedding (σ : K →+* ℂ) (J X : Type) :
    σ ∘ shared J X K = shared J X ℂ := by
  ext; simp [shared, apply_ite σ]

lemma label_cold (K : Subfield ℂ) (hv : v.Tight) (s : Finset Plane)
    (X : Type) [Fintype X] [Nonempty X] :
    cold v (sh s X) (shared s X K) = (Fintype.card X : ℝ) ^ width s := by
  rw [cold,label_embedding,v.sh_eq_exp,hv.overhead,mul_comm (width s),
    Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),rpow_bits]

lemma label_length (J X : Type) [Fintype X] [Nonempty J] [Fintype (J → X)] :
    eu (shared J X ℂ) ^ 2 = Fintype.card X := by
  rw [eu_sq]
  have e (f) : ‖shared J X ℂ f‖ ^ 2 = shared J X ℝ f * 1 := by
    unfold shared; split <;> simp
  simp only [e]
  rw [Layout.sum_shared_mul]
  simp

namespace LocalPrice

variable {σ : K →+* ℂ} (P : LocalPrice v (some σ) t)

def label (s : Finset Plane) (X : Type) [Finite X] :=
  P.ρ (sh s X) (shared s X K)

lemma label_pos (s : Finset Plane) (X : Type) [Finite X] [Nonempty X] :
    0 < P.label s X :=
  P.pos _ (label_ne _ _)

def Sharp : Prop :=
  ∀ s : Finset Plane, s.Nonempty → P.label s (ZMod 2) = (2 : ℝ) ^ (width s + t/2)

lemma label_le (hv : v.Tight) (hs : s.Nonempty) (X : Type) [Fintype X] [Nonempty X] :
    P.label s X ≤ (Fintype.card X : ℝ) ^ (width s + t/2) := by
  let : Nonempty (↥s) := hs.to_subtype
  refine (P.upper (sh s X) _).trans ?_
  rw [cost,label_cold K hv,obs,label_embedding, Real.rpow_add (by positivity),
    ← label_length s X, ← Real.rpow_natCast_mul (eu_nonneg _),
    ← Real.rpow_natCast_mul (eu_nonneg _)]
  apply le_of_eq
  push_cast; rw [show 2 * (t/2) = t by ring]

lemma label_mono (s : Finset Plane)
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (h : Fintype.card X ≤ Fintype.card Y) :
    P.label s X ≤ P.label s Y := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  let g : (s → X) → (s → Y) := fun p => f ∘ p
  have hl : (sh s X).Local (sh s Y) g :=
    fun _ _ _ h i hi => congrArg f (h i hi)
  have hg : Function.Injective g := fun _ _ h => funext fun i => f.injective (congrFun h i)
  have e : shared s Y K ∘ g = shared s X K := by
    funext p
    simp [shared,g]
  unfold label
  rw [← e]
  exact P.pull hl hg _

lemma label_pow (s : Finset Plane) (X : Type) [Finite X] (n : ℕ) :
    P.label s X ^ n = P.label s (Fin n → X) := by
  unfold label ρ
  rw [← map_pow]
  exact congrArg _ (Raw.label_pow K (X := X) (fun i : s => (i : Plane)) n)

lemma label_eq (hv : v.Tight) (hs : s.Nonempty) (hp : P.Sharp)
    (X : Type) [Fintype X] [Nonempty X] :
    P.label s X = (Fintype.card X : ℝ) ^ (width s + t/2) := by
  let u := width s + t/2
  have hu : 0 ≤ u := add_nonneg (PeriodRelations.TensorCost.width_nonneg _) (by have := P.tpos; positivity)
  refine le_antisymm (P.label_le hv hs X) ?_
  by_contra! hn
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((2:ℝ) ^ u)
    ((one_lt_div (P.label_pos s X)).mpr hn)
  change _ < ((_ ^ u) / _) ^ n at hn
  rw [div_pow, lt_div_iff₀ (pow_pos (P.label_pos s X) n),
    Profile.pow_rpow_comm (by positivity)] at hn
  obtain ⟨m,lo,hi⟩ := exists_nat_pow_near (x := Fintype.card X ^ n)
    (by exact Nat.succ_le_of_lt (by positivity)) (show 1 < 2 by decide)
  have pm := P.label_mono s (X := Fin m → ZMod 2) (Y := Fin n → X)
    (by simpa [ZMod.card])
  rw [← label_pow, ← label_pow, hp s hs, Profile.pow_rpow_comm (by positivity)] at pm
  rw [pow_succ'] at hi
  refine hn.not_ge ((Real.rpow_le_rpow (by positivity)
    (show (Fintype.card X : ℝ)^n ≤ 2 * 2^m by exact_mod_cast hi.le) hu).trans ?_)
  rw [Real.mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_left pm (by positivity)

end LocalPrice
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
