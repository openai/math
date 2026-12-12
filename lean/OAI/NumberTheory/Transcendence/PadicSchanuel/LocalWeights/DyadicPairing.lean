module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.BoundExtension
import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.Scale
import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Recovery
import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Grid

/-!
# Pairing finite-place weights at two rational primes

Apply the finite-place bound at a target prime and an auxiliary prime
with one of the two equal to 2. Summing over places above each prime
allows the Archimedean comparison to use the thermal saving at the
dyadic place.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open Tensor Tensor.Flat PeriodRelations OAI.NumberTheory.Transcendence.Schanuel ThermalPrice Places.Coupling
open Arith Filter Topology
open scoped Classical Matrix

variable {K : Subfield ℂ} {v : Profile}
variable {I X Y : Type} {L : Layout Plane X} {s : Finset Plane}

open TensorPrice

variable {LX : Layout Plane X} {LY : Layout Plane Y}
variable [NumberField K] {c : FinPlace K} {u w : ℝ}

variable {L' : Layout Plane X}

open MixedTate.Obstruction.Relay Crossing

lemma finite_column (p : Nat.Primes) :
    Set.Finite {c : FinPlace K | c.resPrime = p} :=
  ((Place.finite_base K (some p)).preimage (f := Place.fin)
    (fun _ _ _ _ => Place.fin.inj)).subset (fun _ h => congrArg some h)

lemma heaviest (p : Nat.Primes) {S : Finset (FinPlace K)}
    (cover : ∀ c : FinPlace K, c.resPrime = p → c ∈ S) (f : S → ℝ) :
    ∃ i : S, i.val.resPrime = p ∧
      weightedSum (fun j => if j.val.resPrime = p then f j else 0) ≤ f i := by
  let B := Finset.univ.filter (fun j : S => j.val.resPrime = p)
  have weight : ∑ j ∈ B, j.val.place.weight = 1 := by
    let e : S ↪ Place K :=
      ⟨fun j => j.val.place, fun _ _ h => Subtype.ext (Place.fin.inj h)⟩
    rw [← Place.sum_weight_base K (some p),
      finsum_eq_sum_of_support_subset _ (s := B.map e), Finset.sum_map]
    · exact Finset.sum_congr rfl fun j hj =>
        (ite_eq_left (congrArg some (Finset.mem_filter.mp hj).2)).symm
    · intro v hv
      have h : v.base = some p := of_not_not fun h => hv (ite_eq_right h)
      cases v with
      | inf => cases h
      | fin c =>
        have hc := Option.some.inj h
        exact Finset.mem_map.mpr ⟨⟨c,cover c hc⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩,rfl⟩
  obtain ⟨i,hi,max⟩ := B.exists_max_image f (Finset.nonempty_iff_ne_empty.mpr fun he =>
    by simp [he] at weight)
  refine ⟨i,(Finset.mem_filter.mp hi).2,?_⟩
  simp only [weightedSum,mul_ite,mul_zero,← Finset.sum_filter]
  rw [← one_mul (f i),← weight,Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_left (max j hj) (Place.weight_pos _).le

lemma pair_columns {p q : Nat.Primes} (ne : p ≠ q) :
    ∃ S : Finset (FinPlace K), ∀ f : S → ℝ, ∃ i j : S,
      i.val.resPrime = p ∧ j.val.resPrime = q ∧ weightedSum f ≤ f i + f j := by
  let S := ((finite_column (K := K) p).union (finite_column q)).toFinset
  have mem (c : FinPlace K) : c ∈ S ↔ c.resPrime = p ∨ c.resPrime = q := by simp [S]
  refine ⟨S, fun f => ?_⟩
  obtain ⟨i,hi,hp⟩ := heaviest p (fun c h => (mem c).mpr (.inl h)) f
  obtain ⟨j,hj,hq⟩ := heaviest q (fun c h => (mem c).mpr (.inr h)) f
  refine ⟨i,j,hi,hj,le_trans ?_ (add_le_add hp hq)⟩
  rw [← weightedSum_add]
  refine weightedSum_mono fun k => ?_
  rcases (mem _).mp k.property with h|h
  · simp [h,ne]
  · simp [h,ne.symm]

def tariff (p : Nat.Primes) (g : ℝ) :=
  if p.val = 2 then zinc 1 g else g * Real.log 2

namespace CoefficientWeight
variable (p q : Plane) (P : CoefficientWeight v c)

lemma pure [Finite X] [Nonempty X] {x : X → K}
    (hp : L.Pure x) {a} (ha : ∀ i, c.abv (x i) ≤ a) :
    P.ρ L x ≤ a :=
  (P.ceiling L ha).trans (mul_le_of_le_one_left
    ((c.abv.nonneg _).trans (ha (Classical.arbitrary _))) (cold_pure v hp))

lemma dy_bell {d : ℝ} (hd : 0 < d) (e : dist p q = d)
    (ht : c.resPrime.val = 2) (hr : P.HasTriangleBound) :
    P.ρ (ends p q) (bell K) ≤ Real.exp (zinc 1 (2*d) / 2) := by
  let L := ends p q
  let r (u : Ends) : K := (-2) * if u = (true,true) then 1 else 0
  have pure : L.Pure r := (L.pure_const (-2)).mul
    (Layout.pure_eq L.local_id (L.local_const L (true,true)))
  have small (u) : c.abv (r u) ≤ (2:ℝ)⁻¹ := by
    unfold r
    split
    · rw [mul_one, AbsoluteValue.map_neg]
      simpa [ht] using (FinPlace.abv_resPrime c).le
    · simp
  have one : P.ρ L 1 ≤ 1 := by
    exact P.pure (L.pure_const 1) (by simp)
  have eqn : bell K = 1 + r := by ext ⟨_|_,_|_⟩ <;> norm_num [bell,r]
  rw [eqn]
  apply (Real.rpow_le_rpow_iff (P.nn ..) (by positivity) (inv_pos.mpr hd)).mp
  have hz := zinc_soft hd 1
  rw [Real.rpow_one] at hz
  refine (hr hd ?_ (ends_supp p q) 1 r).trans (le_trans ?_ hz)
  · simp [Cap.width_pair,e]
  · exact add_le_add (Real.rpow_le_one (P.nn ..) one (by positivity))
      (Real.rpow_le_rpow (P.nn ..) (P.pure pure small) (by positivity))

lemma hit (h : p ≠ q) (hr : P.HasTriangleBound) (hv : v.Tight) :
    P.ρ (stage p q) (strike K) ≤ Real.exp (tariff c.resPrime (dist p q)) := by
  unfold tariff
  split
  next ht =>
    let m := midpoint ℝ p q
    have loc : (stage p q).Local ((ends p m).prod (ends q m))
        (fun u => ((u.1.1,u.2), (u.1.2,u.2))) :=
      fun _ _ _ e => ⟨⟨e.1.1,e.2⟩,⟨e.1.2,e.2⟩⟩
    have hp := half_pos (dist_pos.mpr h)
    refine (P.pull loc (tmul (bell K) (bell K))).trans ?_
    rw [P.mul]
    refine (mul_le_mul (P.dy_bell p m hp (left ..) ht hr) (P.dy_bell q m hp (right ..) ht hr)
      (P.nn ..) (by positivity)).trans ?_
    rw [← Real.exp_add,add_halves,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [two_exp]
  refine (P.ceiling _ (b := 1) (fun i => ?_)).trans ?_
  · rcases strike_sign K i with e|e <;> simp [e]
  rw [mul_one]
  exact cold_strike K p q hv

end CoefficientWeight

variable [Fintype I] [Fintype X] [Nonempty X] {a r : ℝ}

lemma CoefficientWeight.turn (P : CoefficientWeight v c) (hr : P.HasTriangleBound) (hv : v.Tight)
    (b : Braid L L' I) {x : X → K} (hx : NonzeroIntegral x) :
    P.log b.deck (b.turn x) ≤ ∑ i, tariff c.resPrime (b.gap i) + P.log L x := by
  refine P.log_le (b.sturdy hx).ne hx.ne ?_
  have loc : b.deck.Local (L.prod b.boards) (fun z => (z.1,b.key z)) :=
    (L.local_fst _).prod b.here
  refine (P.pull loc (tmul x (tpi (fun _ => strike K)))).trans ?_
  rw [P.mul,P.prod,mul_comm,Real.exp_sum]
  exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ => P.nn ..)
    (fun i _ => P.hit _ _ (b.pos i) hr hv)) (P.nn ..)

omit [NumberField K] [Nonempty X] in
lemma ArchimedeanNormBound.turn (b : Braid L L' I) {x : X → K} (ha : ArchimedeanNormBound x a) :
    ArchimedeanNormBound (b.turn x) (a + ∑ _ : I, Real.log 2 / 2) := by
  intro σ
  have mag r : ‖realises K σ ((b.turn x) r)‖ = ‖realises K σ (x r.1)‖ := by
    rw [Braid.turn,map_mul,norm_mul,tpi,map_prod,norm_prod,Finset.prod_eq_one,mul_one]
    intro i _
    rcases strike_sign K (b.key r i) with h|h <;> simp [h]
  refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
  rw [Real.exp_add,mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (eu_nonneg _) (ha σ) _) (sq_nonneg _))
  rw [eu_sq,eu_sq,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Real.exp_nat_mul,pow_right_comm, sq (Real.exp _), ← Real.exp_add,add_halves,
      Real.exp_log (by norm_num : (0:ℝ)<2)]
  rw [Finset.sum_mul]; simp [mag,mul_comm]

lemma pair_q (p : Nat.Primes) :
    ∃ q : Nat.Primes, p ≠ q ∧ ∀ g, tariff p g + tariff q g +
      reward 1 g + Real.log 2 / 2 + 2 * (g * Real.log 2) = 0 := by
  by_cases h : p.val = 2
  · exact ⟨⟨3, by decide⟩, by rintro rfl; simp at h,
      fun g => by simp [tariff,h,zinc,reward]; ring⟩
  · exact ⟨⟨2, by decide⟩, by rintro rfl; exact h rfl,
      fun g => by simp [tariff,h,zinc,reward]; ring⟩

variable [Gauge.ScalarCover.{0}] (relay : Principle) (hv : Seed v)
include relay hv

lemma reap (p : Nat.Primes)
    (b : Braid L L' I) {x : X → K} (hx : NonzeroIntegral x) (ha : ArchimedeanNormBound x a) :
    ∃ (c : FinPlace K) (P : CoefficientWeight v c), c.resPrime = p ∧ P.HasTriangleBound ∧ P.IsExtremal ∧
      2 * frost v L' x - frost v L x + ∑ i, reward 1 (b.gap i) ≤ P.log L x + a := by
  obtain ⟨q,ne,eq⟩ := pair_q p
  obtain ⟨S,hS⟩ := pair_columns (K := K) ne
  obtain ⟨ps,h,s⟩ := exists_extremalWeights (S := S) relay hv b.deck (b.sturdy hx) (ha.turn b)
  obtain ⟨i,j,hi,hj,e⟩ := hS (fun i =>
    (leaf ps i).log b.deck (b.turn x) - frost v b.deck (b.turn x))
  have net := h.trans (add_le_add le_rfl e)
  refine ⟨_,leaf ps i,hi,(ps i).property,s i,?_⟩
  have pi := (leaf ps i).turn (ps i).property hv.tight b hx
  have pj := (leaf ps j).turn (ps j).property hv.tight b hx
  rw [hi] at pi; rw [hj] at pj
  have eqn := Finset.sum_eq_zero (s := Finset.univ) (fun i _ => eq (b.gap i))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at eqn
  linarith only [net,pi,pj,(leaf ps j).sturdy L hx,b.frost_turn hv.tight hx,eqn]

omit relay hv

@[expose] public def HasColdPriceBound (v : Profile) (c : FinPlace K) :
    letI := placeNorm c; NonarchimedeanPrice K 1 → Prop :=
  letI := placeNorm c
  fun P => ∀ {X : Type} [Fintype X] [Nonempty X] (L : Layout Plane X) (x : X → K),
    P.ρ L x ≤ cold v L x * vectorSupNorm x

include relay hv

public theorem available (c : FinPlace K) : ∃ P, HasColdPriceBound v c P := by
  have ha : ArchimedeanNormBound (1 : Unit → K) 0 := by
    intro σ
    rw [show realises K σ ∘ (1 : Unit → K) = Pi.single () 1 from by ext ⟨⟩; simp,
        eu_single,norm_one,Real.exp_zero]
  obtain ⟨ps,_,s⟩ := exists_extremalWeights (S := {c}) relay hv ground sturdy_ground ha
  let i : ({c} : Finset (FinPlace K)) := ⟨c,Finset.mem_singleton_self _⟩
  let := placeNorm c
  exact ⟨(leaf ps i).toNonarchimedeanPrice hv.tight (ps i).property (s i),
    fun L x => (leaf ps i).ceiling L (norm_le_vectorSupNorm x)⟩

public theorem exists_price_of_bridge (p : Nat.Primes)
    (hm : Move 1 L L' r)
    {x : X → K} (hx : NonzeroIntegral x) (ha : ArchimedeanNormBound x a) {d} (hd : d < r) :
    ∃ c : FinPlace K, c.resPrime = p ∧
      letI := placeNorm c
      ∃ P, HasColdPriceBound v c P ∧
        2 * frost v L' x - frost v L x + d ≤ P.log L x + a := by
  obtain ⟨Y,_,_,z,J,_,b,h⟩ := GridMoves.weave hm hd
  obtain ⟨c,P,e,rel,s,money⟩ := reap relay hv p b
    (sturdy_prod (fun _ : Y => hx)) (ArchimedeanNormBound.prod (fun _ : Y => ha))
  rw [frost_prod v _ (fun _ => hx.ne), frost_prod v _ (fun _ => hx.ne),
    P.log_prod _ (fun _ => hx.ne)] at money
  obtain ⟨y,_,top⟩ := Finset.univ.exists_max_image
    (fun y => P.log (L.map (z y + ·)) x) Finset.univ_nonempty
  have bound := Finset.sum_le_sum top
  simp only [frost_shift hv.toTightConic.stable, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    at money bound
  let := placeNorm c
  refine ⟨c,e,(P.toNonarchimedeanPrice hv.tight rel s).translate (z y), ?_, ?_⟩
  · intro B _ _ N t
    rw [NonarchimedeanPrice.translate_ρ,cold,← hv.toTightConic.stable N _ (z y)]
    exact P.ceiling _ (norm_le_vectorSupNorm t)
  · rw [NonarchimedeanPrice.translate_log]
    change _ ≤ P.log (L.map (z y + ·)) x + a
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < Fintype.card Y)
    linarith only [money,h,bound]

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
