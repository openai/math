module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.CoefficientBounds
import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.TensorPowers
import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.DirectSum

/-!
# Thermal prices from extremal weights at finite places

For a finite place of a number field, the extremal bound for unit
coefficients fixes the normalization. The resulting coefficient weight
satisfies the product, contraction, sum, and direct sum laws.
-/

@[expose] public section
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

namespace CoefficientWeight
variable (P : CoefficientWeight v c)

def label (s : Finset Plane) (X : Type) [Finite X] :=
  P.ρ (sh s X) (shared s X K)

lemma label_pos (s : Finset Plane) (X : Type) [Finite X] [Nonempty X] :
    0 < P.label s X :=
  P.pos _ (label_ne _ _)

def IsExtremal : Prop :=
  ∀ s : Finset Plane, s.Nonempty → P.label s (ZMod 2) = (2 : ℝ) ^ (width s)

lemma label_le (hv : v.Tight) (s : Finset Plane) (X : Type) [Fintype X] [Nonempty X] :
    P.label s X ≤ (Fintype.card X : ℝ) ^ width s := by
  unfold label
  rw [← label_cold K hv, ← mul_one (cold ..)]
  exact P.ceiling _ (fun i => by unfold shared; split <;> simp)

lemma label_mono (s : Finset Plane)
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (h : Fintype.card X ≤ Fintype.card Y) :
    P.label s X ≤ P.label s Y := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  let g : (s → X) → (s → Y) := fun p => f ∘ p
  have hl : (sh s X).Local (sh s Y) g :=
    fun _ _ _ h i hi => congrArg f (h i hi)
  have e : shared s Y K ∘ g = shared s X K := by
    funext p
    simp [shared,g]
  unfold label
  rw [← e]
  exact P.pull hl _

lemma label_pow (s : Finset Plane) (X : Type) [Finite X] (n : ℕ) :
    P.label s X ^ n = P.label s (Fin n → X) := by
  unfold label ρ
  rw [← map_pow]
  exact congrArg _ (Raw.label_pow K (X := X) (fun i : s => (i : Plane)) n)

lemma label_eq (hv : v.Tight) (hs : s.Nonempty) (hp : P.IsExtremal)
    (X : Type) [Fintype X] [Nonempty X] :
    P.label s X = (Fintype.card X : ℝ) ^ (width s) := by
  let u := width s
  have hu : 0 ≤ u := PeriodRelations.TensorCost.width_nonneg _
  refine le_antisymm (P.label_le hv s X) ?_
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

section
variable [Fintype I] [Finite X] [Nonempty X] {x : I → X → K}

/-- Isomorphic selected blocks can be pushed out to a shared label times a template. -/
lemma take (hs : s.Nonempty) (hL : L.supp ⊆ s) (hx : RespectsBlockDecomposition s L x)
    (p : I → Prop) [Nonempty (Subtype p)] (z : X → K)
    (h : ∀ i, p i → ∃ e : Equiv.Perm X, L.Local L e ∧ ∀ j, x i j = z (e j)) :
    P.ρ L z * P.label s (Subtype p) ≤ P.ρ L (∑ i, x i) := by
  cases nonempty_fintype X
  have : Nonempty I := ⟨(Classical.arbitrary (Subtype p)).val⟩
  have each i : ∃ e : Equiv.Perm X, L.Local L e ∧ (p i → ∀ j, x i j = z (e j)) := by
    by_cases hi : p i
    · obtain ⟨e,l,m⟩ := h i hi; exact ⟨e,l,fun _ => m⟩
    · exact ⟨Equiv.refl _, L.local_id,fun a => (hi a).elim⟩
  choose e le agree using each
  let J := {u : I × X // x u.1 u.2 ≠ 0}
  let draw (u : J) := u.val.2
  let tag i j : X × (s → I) := (e i j, fun _ => i)
  let send (u : J) := tag u.val.1 u.val.2
  let R := L.prod (sh s I)
  have good (u v : J) a (hr : L.rel a (draw u) (draw v)) :
      R.rel a (send u) (send v) := by
    rcases u with ⟨⟨i,k⟩,hu⟩
    rcases v with ⟨⟨j,l⟩,hv⟩
    change L.rel a (e i k) (e j l) ∧ ∀ b : s, a = b → i = j
    by_cases ha : a ∈ s
    · obtain rfl := hx a ha i j k l hr hu hv
      exact ⟨le i a hr, fun _ _ => rfl⟩
    · exact ⟨L.rel_of_notMem (fun haL => ha (hL haL)) ..,
        by rintro b rfl; exact (ha b.property).elim⟩
  obtain ⟨f,hf,ok⟩ := ThermalPrice.LocalPrice.extend_local good
  let T := L.prod (sh s (Subtype p))
  let incl := fun (u : X × (s → Subtype p)) => (u.1,Subtype.val ∘ u.2)
  have hi : T.Local R incl :=
    fun _ _ _ hr => ⟨hr.1,fun a ha => congrArg Subtype.val (hr.2 a ha)⟩
  let M := Matrix.of fun u j => if incl u = f j then (1 : K) else 0
  rw [label, ← mul, ← one_mul (P.ρ L _)]
  refine P.pay (.free M (Layout.pure_eq
    (hi.comp (T.local_fst L)) (hf.comp (T.local_snd L))) ?_ ?_)
  · intro u j
    dsimp [M]; split <;> simp
  rw [Matrix.mulVec_sum]
  obtain ⟨a,ha⟩ := hs
  funext ⟨k,g⟩
  let l := g ⟨a,ha⟩
  have row (i : I) :
      (M *ᵥ x i) (k,g) =
      if incl (k,g) = tag i ((e i).symm k) then x i ((e i).symm k) else 0 := by
    have rowterm j : M (k,g) j * x i j =
        if incl (k,g) = tag i j then x i j else 0 := by
      by_cases hj : x i j = 0
      · simp [hj]
      have fj : f j = tag i j := ok ⟨(i,j),hj⟩
      simp [M,fj]
    rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single_of_mem ((e i).symm k) (Finset.mem_univ _)]
    · exact rowterm _
    intro j _ h
    rw [rowterm,ite_eq_right]
    intro eq
    exact h ((e i).eq_symm_apply.mpr (congrArg Prod.fst eq).symm)
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem l.val (Finset.mem_univ _)]
  · have iff : incl (k,g) = tag l.val ((e l).symm k) ↔ ∀ a b, g a = g b := by
      simp only [incl,tag,Equiv.apply_symm_apply,Prod.mk.injEq,true_and,funext_iff,
        Function.comp_apply,Subtype.val_inj]
      exact ⟨fun h a b => (h a).trans (h b).symm, fun h b => h b ⟨a,ha⟩⟩
    rw [row, agree _ l.property, Equiv.apply_symm_apply]
    simp [iff,shared]
  · intro i _ h
    rw [row,ite_eq_right]
    intro eq
    exact h (congrFun (congrArg Prod.snd eq) ⟨a,ha⟩).symm

lemma direct (hv : v.Tight) (hr : P.HasTriangleBound) (hp : P.IsExtremal)
    (hx : RespectsBlockDecomposition s L x) (hs : s.Nonempty) (hL : L.supp ⊆ s) (hw : 0 < width s) :
    P.ρ L (∑ i, x i) ^ (width s)⁻¹ = ∑ i, P.ρ L (x i) ^ (width s)⁻¹ := by
  refine le_antisymm (Plus.sum hw (hr hw le_rfl hL) x)
    (P.low L x hw fun n f => ?_)
  have : Nonempty (Profile.fiber f) := ⟨⟨f,rfl⟩⟩
  rw [charge, ← P.label_eq hv hs hp, ← P.pow,
      show tpow (∑ i, x i) n = ∑ g, ThermalPrice.LocalPrice.word x g by
        ext; simp [ThermalPrice.LocalPrice.word,Fintype.prod_sum]]
  exact P.take hs ((L.supp_pow n).trans hL) (ThermalPrice.LocalPrice.Apart.word hx n)
    (fun g => wordType g = wordType f) _ (fun _ eq => ThermalPrice.LocalPrice.word_equiv L x eq.symm)
end

omit [NumberField K] in
lemma batch_cold (hv : v.Tight) [Finite X] [Nonempty X] {x : X → K} {a}
    (h : TensorSupplyBound L x a) : cold v L x ≤ 2 ^ a := by
  obtain ⟨s,_,hL,p,I,_,z,W,hc,eq,hz⟩ := h.hom K.subtype
  rw [cold,eq]
  refine (v.bound_sum hL (fun i => hv.good.supply ⟨W i,(hz i).1,(hz i).2⟩)).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  rwa [hv.overhead]

end CoefficientWeight

abbrev placeNorm (c : FinPlace K) : UltrametricAbsoluteValue K := ⟨c.abv, c.isNonarchimedean⟩

namespace CoefficientWeight
variable (P : CoefficientWeight v c)

def toNonarchimedeanPrice (hv : v.Tight) (hr : P.HasTriangleBound) (hp : P.IsExtremal) :
    letI := placeNorm c; NonarchimedeanPrice K 1 :=
  letI := placeNorm c
  { tpos := zero_lt_one
    ρ := fun L => P.ρ L
    nonneg := fun _ _ => P.nn _ _
    prod := fun L => P.prod L
    sum := fun _ hL _ hu hw => Plus.sum hu (hr hu hw hL)
    direct := fun hx => P.direct hv hr hp hx
    batch := fun {X Y} _ _ _ _ _ _ {M} _ h y => by
      rw [Real.rpow_one]
      exact P.pay ⟨M, _, _, batch_cold hv h, norm_le_matrixMaxNorm M, rfl,rfl⟩ }

end CoefficientWeight

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
