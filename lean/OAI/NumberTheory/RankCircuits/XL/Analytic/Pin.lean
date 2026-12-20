module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Near
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Diagonal
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Valuations on the base projective line

Let v be a valuation on X trivial on K; it is then trivial also
on constants algebraic over K. Its restriction to the level-one
field over K (the rational functions K(j)) is controlled by the
"pin" (geometric center on the base projective line). We will need
both the case K = ℂ (for geometric places) and the case of smaller
coefficient fields.

Use the finite SG orbit to bound exceptional sets for functions
of higher level.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart
open UpperHalfPlane OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped LaurentSeries

open Polynomial hiding X map_ne_zero

variable {Γ Δ : Type*} [LinearOrderedCommGroupWithZero Γ]
    [LinearOrderedCommGroupWithZero Δ]
variable {v : Valuation X Γ} {K : Subfield ℂ} {x : X}

lemma val_le_of_root {p : Polynomial X} (hm : p.Monic) (hc : ∀ i, v (p.coeff i) ≤ 1)
    (hx : p.eval x = 0) : v x ≤ 1 := by
  let g := algebraMap v.valuationSubring X
  have hg : Function.Injective g := Subtype.val_injective
  have hl : p ∈ lifts g := (lifts_iff_coeff_lifts p).mpr
    fun i => ⟨⟨_, hc i⟩, rfl⟩
  obtain ⟨q, rfl⟩ := (mem_lifts _).mp hl
  rw [Monic, leadingCoeff_map_of_injective hg] at hm
  rw [eval_map] at hx
  rw [← v.mem_valuationSubring_iff]
  exact Subring.isIntegrallyClosedIn_iff.mp inferInstance
    ⟨q, hg (hm.trans (map_one g).symm), hx⟩

def Flat (K : Subfield ℂ) (v : Valuation X Γ) : Prop :=
  ∀ c ∈ K, v (constX c) ≤ 1

namespace Flat

lemma alg_le (h : Flat K v) {c : ℂ} (hc : IsAlgebraic K c) :
    v (constX c) ≤ 1 := by
  obtain ⟨p, hm, he⟩ := hc.isIntegral
  refine val_le_of_root (hm.map (constX.comp K.subtype)) (fun i => ?_) ?_
  · rw [coeff_map]
    exact h _ (p.coeff i).prop
  · change eval₂ K.subtype c p = 0 at he
    rw [eval_map, ← hom_eval₂, he, map_zero]

lemma alg_eq (h : Flat K v) {c : ℂ} (hc : IsAlgebraic K c) (hn : c ≠ 0) :
    v (constX c) = 1 := by
  refine (h.alg_le hc).antisymm ?_
  have e := h.alg_le hc.inv
  rw [map_inv₀, map_inv₀,
    inv_le_one₀ (v.pos_iff.mpr ((map_ne_zero _).mpr hn))] at e
  exact e

lemma pin_finite (h : Flat K v) {a b : ℂ}
    (ha : IsAlgebraic K a) (hb : IsAlgebraic K b)
    (hne : a ≠ b) (hp : v (pin (some a)) < 1) :
    v (pin (some b)) = 1 := by
  have hd := h.alg_eq (ha.sub hb) (sub_ne_zero.mpr hne)
  rw [show pin (some b) = pin (some a) + constX (a-b) by
    rw [pin, pin, map_sub]; abel]
  exact (v.map_add_eq_of_lt_right (hp.trans_eq hd.symm)).trans hd

lemma pin_inf (h : Flat K v) {b : ℂ} (hb : IsAlgebraic K b)
    (hp : v (pin none) < 1) :
    v (pin (some b)) = v (pin none) ^ (-1 : ℤ) := by
  rw [pin, map_inv₀, inv_lt_one₀ (v.pos_iff.mpr jX_ne)] at hp
  rw [pin, pin, map_inv₀, zpow_neg_one, inv_inv]
  exact v.map_sub_eq_of_lt_left ((h.alg_le hb).trans_lt hp)

end Flat

lemma alg_of_mem {a : ℂ} (ha : a ∈ K) : IsAlgebraic K a :=
  isAlgebraic_algebraMap (x := (⟨a,ha⟩ : K))

lemma Here.alg_root {p : Polynomial ℂ} (hp : Here K p) {a : ℂ} (ha : a ∈ p.roots) :
    IsAlgebraic K a := by
  obtain ⟨q,rfl⟩ := hp.lift
  have hq : q ≠ 0 := by rintro rfl; simp at ha
  have e := isRoot_of_mem_roots ha
  rw [IsRoot, eval_map] at e
  exact ⟨q,hq,e⟩

variable [Weighted]

/-- Every nonzero element of K(j) is a multiplicative combination
of constants and linear factors (geometric roots algebraic over K). -/
lemma j_rat_induct (hx : x ∈ fiber 1 K) (hn : x ≠ 0)
    (P : X → Prop) (const : ∀ c ∈ K, c ≠ 0 → P (constX c))
    (root : ∀ a : ℂ, IsAlgebraic K a → P (pin (some a)))
    (mul : ∀ x y, P x → P y → P (x*y))
    (div : ∀ x y, P x → P y → P (x/y)) :
    P x := by
  let L : Submonoid X := {
    carrier := {x | P x}
    one_mem' := map_one constX ▸ const _ (one_mem K) one_ne_zero
    mul_mem' := mul _ _
  }
  have eval {p} (hp : Here K p) (hp' : p ≠ 0) : P (aeval jX p) := by
    rw [(IsAlgClosed.splits p).eq_prod_roots, map_mul, aeval_C,
      _root_.map_multiset_prod, Multiset.map_map]
    apply mul _ _ (const _ (hp _) (leadingCoeff_ne_zero.mpr hp'))
    refine L.multiset_prod_mem _ ?_
    intro y hy
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hy
    rw [Function.comp_apply, map_sub, aeval_X, aeval_C]
    exact root a (hp.alg_root ha)
  obtain ⟨p,q,hp,hq,hq',rfl⟩ := fiber_one_rat hx
  exact div _ _ (eval hp (by rintro rfl; simp at hn)) (eval hq hq')

def AlgPoint (K : Subfield ℂ) : Option ℂ → Prop
  | none => True
  | some a => IsAlgebraic K a

/-- Two valuations centered at the same algebraic point agree up to
scaling on K(j), made concrete using the value of the pin. -/
lemma pin_values (h : Flat K v) {w : Valuation X Δ} (h' : Flat K w)
    {a} (ha : AlgPoint K a) (hv : v (pin a) < 1) (hw : w (pin a) < 1)
    (hx : x ∈ fiber 1 K) (hn : x ≠ 0) :
    ∃ i : ℤ, v x = v (pin a) ^ i ∧ w x = w (pin a) ^ i := by
  have nv := (map_ne_zero v).mpr (pin_ne a)
  have nw := (map_ne_zero w).mpr (pin_ne a)
  apply j_rat_induct hx hn
  · intro c hc hc'
    exact ⟨0, by rw [zpow_zero, h.alg_eq (alg_of_mem hc) hc'],
      by rw [zpow_zero, h'.alg_eq (alg_of_mem hc) hc']⟩
  · intro b hb
    cases a with
    | none => exact ⟨-1, h.pin_inf hb hv, h'.pin_inf hb hw⟩
    | some a =>
      by_cases he : a = b
      · exact he ▸ ⟨1, (zpow_one _).symm, (zpow_one _).symm⟩
      exact ⟨0, by rw [zpow_zero, h.pin_finite ha hb he hv],
        by rw [zpow_zero, h'.pin_finite ha hb he hw]⟩
  · rintro _ _ ⟨i,hi,hi'⟩ ⟨j,hj,hj'⟩
    exact ⟨i+j, by rw [map_mul, hi, hj, zpow_add₀ nv],
      by rw [map_mul, hi', hj', zpow_add₀ nw]⟩
  · rintro _ _ ⟨i,hi,hi'⟩ ⟨j,hj,hj'⟩
    exact ⟨i-j, by rw [map_div₀, hi, hj, zpow_sub₀ nv],
      by rw [map_div₀, hi', hj', zpow_sub₀ nw]⟩

lemma pin_agree (h : Flat K v) {w : Valuation X Δ} (h' : Flat K w)
    {a} (ha : AlgPoint K a) (hv : v (pin a) < 1) (hw : w (pin a) < 1)
    (hx : x ∈ fiber 1 K) :
    v x ≤ 1 ↔ w x ≤ 1 := by
  by_cases hn : x = 0
  · simp [hn]
  obtain ⟨i,hi,hi'⟩ := pin_values h h' ha hv hw hx hn
  rw [hi, hi', zpow_le_one_iff_right_of_lt_one₀ (v.pos_iff.mpr (pin_ne a)) hv,
    zpow_le_one_iff_right_of_lt_one₀ (w.pos_iff.mpr (pin_ne a)) hw]

open Filter
variable (K Γ)

/-- Away from finitely many pins. -/
def pinFilter : Filter (Valuation X Γ) where
  sets := {s | ∃ A : Set (Option ℂ), A.Finite ∧
    ∀ v, Flat K v → (∀ a ∈ A, AlgPoint K a → 1 ≤ v (pin a)) → v ∈ s}
  univ_sets := ⟨∅, Set.finite_empty, fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨A,hA,h⟩ hs
    exact ⟨A,hA,fun v hv hp => hs (h v hv hp)⟩
  inter_sets := by
    rintro _ _ ⟨A,hA,h⟩ ⟨B,hB,h'⟩
    exact ⟨A∪B,hA.union hB,fun v hv hp =>
      ⟨h v hv (fun a ha => hp a (.inl ha)), h' v hv (fun a ha => hp a (.inr ha))⟩⟩

variable {K}

lemma pin_eventually_one (hx : x ∈ fiber 1 K) (hn : x ≠ 0) :
    ∀ᶠ v in pinFilter Γ K, v x = 1 := by
  apply j_rat_induct hx hn
  · intro c hc hc'
    exact ⟨∅, Set.finite_empty, fun _ hv _ => hv.alg_eq (alg_of_mem hc) hc'⟩
  · intro a ha
    refine ⟨{none, some a}, by simp, fun v hv hp => le_antisymm ?_ (hp _ (by simp) ha)⟩
    have hj := hp none (by simp) trivial
    rw [pin, map_inv₀, one_le_inv₀ (v.pos_iff.mpr jX_ne)] at hj
    exact v.map_sub_le hj (hv.alg_le ha)
  · intro _ _ ha hb
    filter_upwards [ha,hb] with v ha hb
    rw [map_mul, ha, hb, mul_one]
  · intro _ _ ha hb
    filter_upwards [ha,hb] with v ha hb
    rw [map_div₀, ha, hb, div_one]

variable {N : ℕ} [NeZero N]

lemma pin_eventually_le (hK : HasRoots K N) (hx : x ∈ fiber N K) :
    ∀ᶠ v in pinFilter Γ K, v x ≤ 1 := by
  let p := conjugates x
  have h : ∀ᶠ v in pinFilter Γ K, ∀ i : p.support, v (p.coeff i) = 1 :=
    eventually_all.mpr fun i => pin_eventually_one Γ
      (conjugates_fiber hK hx i) (mem_support_iff.mp i.prop)
  filter_upwards [h] with v hv
  refine val_le_of_root (monic_conjugates x) ?_ (eval_conjugates x)
  intro i
  change v (p.coeff i) ≤ 1
  by_cases hi : p.coeff i = 0
  · simp [hi]
  exact (hv ⟨_, mem_support_iff.mpr hi⟩).le

lemma finite_pins (hK : HasRoots K N) (hx : x ∈ fiber N K) (hn : x ≠ 0) :
    ∃ A : Set (Option ℂ), A.Finite ∧
      ∀ v : Valuation X Γ, Flat K v → v x ≠ 1 →
        ∃ a ∈ A, AlgPoint K a ∧ v (pin a) < 1 := by
  have h : ∀ᶠ v in pinFilter Γ K, v x = 1 := by
    filter_upwards [pin_eventually_le Γ hK hx, pin_eventually_le Γ hK (inv_mem hx)]
      with v hv hv'
    rw [map_inv₀, inv_le_one₀ (v.pos_iff.mpr hn)] at hv'
    exact hv.antisymm hv'
  obtain ⟨A,hA,h⟩ := h
  refine ⟨A,hA,fun v hv hne => ?_⟩
  by_contra! hc
  exact hne (h v hv hc)

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
