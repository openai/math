module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Crossing

/-!
## A braid of paired readings; crossing tensor and its thermal quotes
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

open Crossing

variable {L L' : Layout Plane X}

/-- Paired move: the two opposite transmissions have matching endpoints. -/
structure Braid (L L' : Layout Plane X) (I : Type) where
  p : I → Plane
  q : I → Plane
  read : I → X → Ends
  pos i : p i ≠ q i
  loc i : L.Local (ends (p i) (q i)) (read i)
  exit s x y : L.rel s x y →
    (∀ i, q i = s → (read i x).1 = (read i y).1) →
    (∀ i, p i = s → (read i x).2 = (read i y).2) → L'.rel s x y

namespace Braid
variable (b : Braid L L' I)

def gap (i) := dist (b.p i) (b.q i)
abbrev boards := Layout.pi fun i => stage (b.p i) (b.q i)
abbrev slots := Layout.pi fun i => ends (b.p i) (b.q i)
abbrev spine := Layout.pi fun i => center (b.p i) (b.q i)
abbrev deck := L.prod b.spine

def key (z : X × (I → Bool)) (i : I) : Frame := (b.read i z.1,z.2 i)

lemma here : b.deck.Local b.boards b.key :=
  fun _ _ _ e i => ⟨b.loc i _ e.1,e.2 i⟩

variable [Fintype I]

def turn (x : X → K) (z) := x z.1 * tpi (fun _ => strike K) (b.key z)

lemma sturdy {x : X → K} (hx : NonzeroIntegral x) : NonzeroIntegral (b.turn x) := by
  constructor
  · intro h
    refine hx.ne (funext fun j => ?_)
    simpa [turn,key,tpi,strike,bell] using congrFun h (j,fun _ => false)
  · intro z
    refine (hx.int _).mul (IsIntegral.prod _ fun i _ => ?_)
    change IsIntegral ℤ (strike K (b.key z i))
    rcases strike_sign K (b.key z i) with h|h
    · rw [h]; exact isIntegral_one
    · rw [h]; exact isIntegral_one.neg

lemma cold_boards (v : Profile) {f : Frame → K}
    (hf : ∀ i, cold v (stage (b.p i) (b.q i)) f ≤ 2^b.gap i) :
    cold v b.boards (tpi (fun _ => f)) ≤ 2^(∑ i, b.gap i) := by
  rw [cold_prod, Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
  exact Finset.prod_le_prod₀ (fun _ _ => cold_nn ..) (fun _ _ => hf _)

variable [Fintype X] [Nonempty X]

lemma arch_deal (hv : v.Tight) (σ : K →+* ℂ) (x : X → K) :
    Transform v (some σ) t L x b.deck (b.turn x)
      (2^(∑ i, b.gap i) * ((2:ℝ)^((Fintype.card I:ℝ)/2))^t) := by
  let f := tpi (fun _ : I => strike K)
  let M := Matrix.of fun z j => f (b.key z) * if z.1 = j then 1 else 0
  refine .sure M ?_ ?_ ?_
  · refine (cold_mono v ?_).trans (b.cold_boards v (fun _ => cold_strike K _ _ hv))
    have here' := b.deck.local_fst L
    exact Layout.res_pull_mul f (b.here.comp here')
      (Layout.pure_eq ((L.local_fst b.spine).comp here') (b.deck.local_snd L))
  · refine Op.of_sq (by positivity) (fun u => ?_)
    have mag r : ‖σ (f r)‖ = 1 := by
      unfold f tpi
      rw [map_prod,norm_prod]
      exact Finset.prod_eq_one fun i _ => by
        rcases strike_sign K (r i) with h|h <;> simp [h]
    have out z : ‖((M.map σ) *ᵥ u) z‖ = ‖u z.1‖ := by
      simp [Matrix.mulVec,dotProduct,M,apply_ite σ,mag]
    simp_rw [eu_sq,out]
    rw [sq, ← Real.rpow_add (by norm_num : (0:ℝ)<2),add_halves,Fintype.sum_prod_type]
    simp [Finset.mul_sum]
  · ext z; simp [Matrix.mulVec,dotProduct,M,turn,f,mul_comm]

variable [NumberField K]

lemma arch_turn (hv : v.Tight) (p : LocalFamily K v t) {x : X → K} (hx : NonzeroIntegral x) :
    arch p b.deck (b.turn x) ≤ (∑ i, (b.gap i + t/2)) * Real.log 2 + arch p L x := by
  let n := ∑ i, (b.gap i + t/2)
  have linear (σ) :
      (priceAt p (some σ)).log b.deck (b.turn x) ≤
        n * Real.log 2 + (priceAt p (some σ)).log L x := by
    refine LocalPrice.log_charge (b.sturdy hx).ne hx.ne ?_
    have e : n = (∑ i, b.gap i) + (Fintype.card I : ℝ) / 2 * t := by
      simp [n,Finset.sum_add_distrib]; ring
    rw [e, Real.rpow_add (by norm_num : (0:ℝ)<2),
      Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    exact (priceAt p (some σ)).pay (b.arch_deal hv σ x)
  simpa [arch,n,Finset.expect_add_distrib] using Finset.expect_le_expect
    (fun σ (_ : σ ∈ Finset.univ) => linear σ)

lemma dy_turn (p : LocalFamily K v t) {x : X → K} (hx : NonzeroIntegral x) :
    (priceAt p none).log b.deck (b.turn x) ≤
      ∑ i, zinc t (b.gap i) + frost v L x := by
  refine le_trans ?_ (add_le_add le_rfl (dy_sturdy (priceAt p none) L hx))
  let P := priceAt p none
  refine LocalPrice.log_add_le (b.sturdy hx).ne hx.ne ?_
  have loc : b.deck.Local (L.prod b.boards) (fun z => (z.1,b.key z)) :=
    (L.local_fst _).prod b.here
  have hin : Function.Injective (fun z => (z.1,b.key z)) := by
    intro u z h
    exact Prod.ext (Prod.mk.inj h).1
      (funext fun i => congrArg (fun p => (p.2 i).2) h)
  refine (P.pay (Transform.pull (y := tmul x (tpi (fun _ => strike K))) loc hin
    (fun _ => rfl))).trans ?_
  rw [one_mul,P.mul,P.prod,mul_comm,Real.exp_sum]
  exact mul_le_mul_of_nonneg_right
    (Finset.prod_le_prod₀ (fun _ _ => P.nn ..) (fun i _ =>
      dy_strike _ _ (b.pos i) P (priceAt_triangle p none))) (P.nn ..)

end Braid
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
