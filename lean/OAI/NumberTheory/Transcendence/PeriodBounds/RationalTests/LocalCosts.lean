module

public import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.ShortDecomposition
import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.Charge

/-!
## Malls

A mall is a shift-stable set of quotes on all of K
offering all tradeoffs. Once we have such a mall,
the full envelope law follows. Each tensor can get the peak price
from a quote in any mall. Moreover malls scale to all temperatures.

Some adaptations (compactness, scaling) after
`Schanuel.ThermalPrice`, especially Reliable and Scale,
and `PeriodBounds.ExactCosts` (Charge, Warm).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel ThermalPrice ExactCosts HeightBound Arith
open scoped Classical Matrix Kronecker

variable {K : Type} [Field K]
variable {I X Y Z : Type}

namespace Slip

variable {D : Type}

instance : T2Space (Slip D) := inferInstanceAs (T2Space (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.PriceCoordinate D → ℝ))

variable {U : Type*} [TopologicalSpace U]

lemma agree {q r : Slip D}
    (h : ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x),
      q.ρ L x = r.ρ L x) : q = r :=
  funext fun c => h c.layout c.val

lemma continuous_iff (f : U → Slip D) :
    Continuous f ↔ ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x),
      Continuous (fun u => (f u).ρ L x) := by
  refine continuous_pi_iff.trans ⟨fun h => fun _ _ => h _, fun h c => h c.layout c.val⟩

variable [Finite X] [Nonempty X] (L : Layout Plane X)

lemma continuous_ρ (x : X → D) : Continuous (fun q : Slip D => q.ρ L x) :=
  continuous_apply _

def cut (s : Finset Plane) (q : Slip D) : Slip D :=
  fun c => if c.layout.supp ⊆ s then q c else 0

lemma cut_ρ (s : Finset Plane) (q : Slip D) (x) :
    (q.cut s).ρ L x = if L.supp ⊆ s then q.ρ L x else 0 := rfl

lemma continuous_cut (s : Finset Plane) : Continuous (cut (D := D) s) := by
  refine (continuous_iff _).mpr fun L x => ?_
  by_cases h : L.supp ⊆ s <;> simp [cut_ρ, h, continuous_ρ, continuous_const]

def shift (z : Plane) (q : Slip D) : Slip D :=
  fun c => q.ρ (c.layout.map (z + ·)) c.val

lemma shift_ρ (z : Plane) (q : Slip D) (x) :
    (q.shift z).ρ L x = q.ρ (L.map (z + ·)) x := rfl

lemma continuous_shift (z : Plane) : Continuous (shift (D := D) z) :=
  (continuous_iff _).mpr fun _ _ => continuous_ρ ..

lemma shift_zero (q : Slip D) : q.shift 0 = q :=
  agree fun _ _ => by rw [shift_ρ, show ((0 : Plane) + ·) = id by ext; simp, Layout.map_id]

lemma shift_shift (q : Slip D) (a b : Plane) :
    (q.shift a).shift b = q.shift (a + b) :=
  agree fun _ _ => by simp [shift_ρ, ← Layout.map_comp, Function.comp_def, add_assoc]

def temper (t : ℝ) (q : Slip D) : Slip D :=
  fun c => q.ρ (c.layout.map (t⁻¹ • ·)) c.val ^ t

lemma temper_ρ (t : ℝ) (q : Slip D) (x) :
    (q.temper t).ρ L x = q.ρ (L.map (t⁻¹ • ·)) x ^ t := rfl

lemma temper_shift (q : Slip D) (z : Plane) (t : ℝ) :
    (q.shift (t⁻¹ • z)).temper t = (q.temper t).shift z :=
  agree fun _ _ => by
    simp [shift_ρ, temper_ρ, ← Layout.map_comp, Function.comp_def, smul_add]

end Slip

variable [NumberField K]
variable {B : ConicProfile K} {v : Place K} {t w : ℝ}
variable {L : Layout Plane X} {N : Layout Plane Y}
open Filter Topology

variable {q : Slip K}

lemma Quote.le_peak [Finite X] [Nonempty X] (h : Quote B v t q) (L : Layout Plane X) (x) :
    q.ρ L x ≤ (peak B v t).ρ L x := by
  let := Fintype.ofFinite X
  refine le_csSup ⟨cap B v t L x, ?_⟩ ⟨q,h,rfl⟩
  rintro _ ⟨_, hq, rfl⟩
  exact hq.upper L x

lemma Quote.cut (h : Quote B v t q) (s : Finset Plane) :
    Admissible B v t s (q.cut s) where
  nn L x := by rw [Slip.cut_ρ]; split; exact h.nn ..; exact le_rfl
  zero L := by simp [Slip.cut_ρ,h.zero]
  prod L hL x := by
    simpa [Slip.cut_ρ,hL,supports_pi hL] using h.prod L (fun _ => Set.subset_univ _) x
  inheritOp L hL N hN M y := by
    simpa [Slip.cut_ρ,hL,hN] using h.inheritOp L (Set.subset_univ _) N (Set.subset_univ _) M y
  adds L hL x := by simpa [Slip.cut_ρ,hL] using h.adds s L hL x
  outside L hL x := by simp [Slip.cut_ρ,hL]
  le_peak L hL x := by simpa [Slip.cut_ρ,hL] using h.le_peak L x

lemma closed_principles (B : ConicProfile K) (v : Place K) (t : ℝ) (s) :
    IsClosed {q | Principles B v t s q} := by
  simp only [principles_iff, Inherit, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  all_goals repeat' refine isClosed_iInter fun _ => ?_
  · exact isClosed_le continuous_const (Slip.continuous_ρ ..)
  · exact isClosed_eq (Slip.continuous_ρ ..) continuous_const
  · exact isClosed_eq (Slip.continuous_ρ ..)
      (continuous_finsetProd _ fun _ _ => Slip.continuous_ρ ..)
  · exact isClosed_le (Slip.continuous_ρ ..) (continuous_const.mul (Slip.continuous_ρ ..))

lemma compact_admissible (B : ConicProfile K) (v : Place K) (ht : 0 < t) (s) :
    IsCompact {q | Admissible B v t s q} := by
  have closed : IsClosed {q | Admissible B v t s q} := by
    simp only [admissible_iff, Adds, Set.ofPred_and, Set.ofPred_forall]
    refine (closed_principles ..).inter (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
    all_goals repeat' refine isClosed_iInter fun _ => ?_
    · rename_i X I _ _ _ L _ x
      have con (y : X → K) : Continuous (fun q => Slip.ρ q L y ^ (width s+t)⁻¹) :=
        (Slip.continuous_ρ ..).rpow_const fun _ => .inr (inv_pos.mpr (span_pos ht s)).le
      exact isClosed_le (con _) (continuous_finsetSum _ fun _ _ => con _)
    · exact isClosed_eq (Slip.continuous_ρ ..) continuous_const
    · exact isClosed_le (Slip.continuous_ρ ..) continuous_const
  have box : IsCompact {q : Slip K | ∀ c, q c ∈ Set.Icc 0 (max (peak B v t c) 0)} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  refine box.of_isClosed_subset closed fun q (hq : Admissible ..) c => ⟨hq.nn .., ?_⟩
  by_cases h : c.layout.supp ⊆ s
  · exact le_max_of_le_left (hq.le_peak c.layout h c.val)
  · exact le_max_of_le_right (hq.outside c.layout h c.val).le

structure PriceSubfamily (B : ConicProfile K) (v : Place K) (t : ℝ) (g : Set (Slip K)) : Prop where
  temp : 0 < t
  valid {q : Slip K} (h : q ∈ g) : Quote B v t q
  stable {q : Slip K} (h : q ∈ g) (z : Plane) : q.shift z ∈ g
  trades {X : Type} [Fintype X] [Nonempty X] (L : Layout Plane X) {x} (hx : x ≠ 0) :
    ∃ q ∈ g, Cuts B v t L x (Real.log (q.ρ L x))

variable {g : Set (Slip K)}

namespace PriceSubfamily

variable (M : PriceSubfamily B v t g)

include M

lemma nonempty : g.Nonempty := by
  obtain ⟨q,hq,-⟩ := M.trades (Layout.subsingle Plane Unit) (one_ne_zero (α := Unit → K))
  exact ⟨q,hq⟩

lemma maximal [Finite X] [Nonempty X] (L : Layout Plane X) (x)
    (hq : q ∈ g)
    (h : ∀ r, Quote B v t r → r.ρ L x ≤ q.ρ L x) :
    (peak B v t).ρ L x = q.ρ L x := by
  refine le_antisymm ?_ ((M.valid hq).le_peak ..)
  refine csSup_le ⟨_,q,M.valid hq,rfl⟩ ?_
  rintro _ ⟨r,hr,rfl⟩
  exact h r hr

lemma peak_eq [Fintype X] [Nonempty X] {x} (hx : x ≠ 0)
    (hq : q ∈ g) (c : Cuts B v t L x (Real.log (q.ρ L x))) :
    (peak B v t).ρ L x = q.ρ L x :=
  M.maximal L x hq fun _ h =>
    (h.le_cheap M.temp (c.short M.temp hx).cheap).trans_eq
      (Real.exp_log ((M.valid hq).strict M.temp _ hx))

section
variable [Finite X] [Nonempty X] (L : Layout Plane X)

lemma top (x) : ∃ q ∈ g, (peak B v t).ρ L x = q.ρ L x := by
  by_cases hx : x = 0
  · subst x
    obtain ⟨q,hq⟩ := M.nonempty
    refine ⟨q,hq,M.maximal _ _ hq fun _ h => ?_⟩
    rw [h.zero,(M.valid hq).zero]
  · let := Fintype.ofFinite X
    obtain ⟨q,hq,c⟩ := M.trades L hx
    exact ⟨q,hq,M.peak_eq hx hq c⟩

lemma zero : (peak B v t).ρ L 0 = 0 := by
  obtain ⟨q,hq,e⟩ := M.top L 0
  exact e.trans ((M.valid hq).zero L)

lemma pos {x} (hx : x ≠ 0) : 0 < (peak B v t).ρ L x := by
  obtain ⟨q,hq,e⟩ := M.top L x
  exact ((M.valid hq).strict M.temp _ hx).trans_eq e.symm

lemma shift (x z) : (peak B v t).ρ (L.map (z + ·)) x = (peak B v t).ρ L x := by
  obtain ⟨q,hq,e⟩ := M.top (L.map (z + ·)) x
  refine le_antisymm (e.trans_le ((M.valid (M.stable hq z)).le_peak L x)) ?_
  obtain ⟨r,hr,e⟩ := M.top L x
  rw [e, ← r.shift_zero, ← neg_add_cancel z, ← r.shift_shift]
  exact (M.valid (M.stable hr (-z))).le_peak (L.map (z + ·)) x
end

section
variable [Fintype X] [Nonempty X] (L : Layout Plane X) {x : X → K}

lemma cuts (hx : x ≠ 0) :
    Cuts B v t L x (Real.log ((peak B v t).ρ L x)) := by
  obtain ⟨q,hq,c⟩ := M.trades L hx
  rwa [M.peak_eq hx hq c]

lemma limit (s : Finset Plane) (hL : L.supp ⊆ s) (hx : x ≠ 0) :
    Tendsto (rate B v t (width s+t) L x) atTop (𝓝 (Real.log ((peak B v t).ρ L x))) := by
  obtain ⟨q,hq,c⟩ := M.trades L hx
  rw [M.peak_eq hx hq c]
  exact (M.valid hq).tendsto M.temp hL hx (c.short M.temp hx)

lemma lower (x) : F v x ^ t ≤ (peak B v t).ρ L x := by
  by_cases hx : x = 0
  · rw [hx, M.zero, F_zero, Real.zero_rpow M.temp.ne']
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos (F_pos _ hx) _) (M.pos _ hx)]
  exact ge_of_tendsto
    (M.limit L L.finite_supp.toFinset (by simp) hx)
    ((eventually_gt_atTop 0).mono fun _ hn => F_le_rate B v M.temp _ L hx hn)

end

theorem market : Market B v t where
  root_rules hw := root_rules B v M.temp hw
  zero L := M.zero L
  lower L x := M.lower L x
  upper L x := by
    obtain ⟨q,hq,e⟩ := M.top L x
    exact e.trans_le ((M.valid hq).upper ..)
  prod L x := by
    obtain ⟨q,hq,e⟩ := M.top (Layout.pi L) (tpi x)
    have h := M.valid hq
    rw [e, h.prod L (fun _ => Set.subset_univ _)]
    exact Finset.prod_le_prod₀ (fun _ _ => h.nn ..) (fun _ _ => h.le_peak ..)
  pow L x n := by
    apply le_antisymm
    · obtain ⟨q,hq,e⟩ := M.top (L.pow n) (tpow x n)
      have h := M.valid hq
      rw [e,h.pow]
      exact pow_le_pow_left₀ (h.nn ..) (h.le_peak ..) n
    · obtain ⟨q,hq,e⟩ := M.top L x
      have h := M.valid hq
      rw [e,← h.pow]
      exact h.le_peak ..
  adds s _ _ _ _ _ L hL x := by
    obtain ⟨q,hq,e⟩ := M.top L (∑ i, x i)
    have h := M.valid hq
    rw [e]
    exact (h.adds s L hL x).trans (Finset.sum_le_sum fun _ _ =>
      Real.rpow_le_rpow (h.nn ..) (h.le_peak ..) (inv_pos.mpr (span_pos M.temp s)).le)
  shift L x z := M.shift L x z
  inheritOp L hL N hN A y := by
    obtain ⟨q,hq,e⟩ := M.top L (A *ᵥ y)
    have h := M.valid hq
    rw [e]
    exact (h.inheritOp L hL N hN A y).trans
      (mul_le_mul_of_nonneg_left (h.le_peak ..)
        (mul_nonneg (B.nn ..) (Real.rpow_nonneg (op_nn ..) _)))
  limit s _ _ _ L h _ hx := M.limit L s h hx
  short {X} _ _ L x := by
    by_cases hx : x = 0
    · subst x
      refine ⟨fun _ => 0,tendsto_const_nhds,?_⟩
      filter_upwards [eventually_gt_atTop 0] with n hn
      refine ⟨Empty,inferInstance,0,by simp,fun i => i.elim,?_⟩
      -- As Tensor.Price.Basic
      ext; simp [hn.ne']
    exact ((M.cuts L hx).short M.temp hx).diagonal (M.pos _ hx)
  cheap L x _ h := by
    obtain ⟨q,hq,e⟩ := M.top L x
    exact e.trans_le ((M.valid hq).le_cheap M.temp h)
  compact s := compact_admissible B v M.temp s
  attains s _ _ _ L hL x := by
    obtain ⟨q,hq,e⟩ := M.top L x
    exact ⟨q.cut s, (M.valid hq).cut s, by rw [Slip.cut_ρ, ite_eq_left hL, e]⟩

end PriceSubfamily

section Scale

lemma Quote.temper (h : Quote B v 1 q) (ht : 0 < t) :
    Quote B v t (q.temper t) where
  nn _ _ := Real.rpow_nonneg (h.nn ..) _
  zero L := by rw [Slip.temper_ρ, h.zero, Real.zero_rpow ht.ne']
  prod L _ x := by
    simp only [Slip.temper_ρ]
    rw [Layout.map_pi, h.prod _ (fun _ => Set.subset_univ _),
      Real.finsetProd_rpow _ _ (fun _ _ => h.nn ..)]
  inheritOp L _ N _ A y := by
    have e := B.scale_cost zero_lt_one ht (L.prod N) (vec A) (op_nn v A)
    rw [div_one] at e
    rw [Slip.temper_ρ,Slip.temper_ρ, ← e, Layout.map_prod,
      ← Real.mul_rpow (mul_nonneg (B.nn ..) (Real.rpow_nonneg (op_nn ..) _)) (h.nn ..)]
    exact Real.rpow_le_rpow (h.nn ..)
      (h.inheritOp _ (Set.subset_univ _) _ (Set.subset_univ _) _ _) ht.le
  adds s _ _ _ _ _ L hL x := by
    let f : Plane → Plane := (t⁻¹ • ·)
    have hw : t * (width s + t)⁻¹ = (width (s.image f) + 1)⁻¹ := by
      conv_lhs => lhs; rw [← inv_inv t]
      rw [← mul_inv, mul_add, inv_mul_cancel₀ ht.ne', width_scale s (inv_pos.mpr ht).le]
    simp only [Slip.temper_ρ, ← Real.rpow_mul (h.nn ..), hw]
    exact h.adds _ _ (by simpa [Layout.supp_map,f] using Set.image_mono (f := f) hL) x
  upper L x := by
    have e := B.scale_cost zero_lt_one ht L x (F_nn v x)
    rw [div_one] at e
    rw [cap, ← e]
    exact Real.rpow_le_rpow (h.nn ..) (h.upper ..) ht.le

lemma Cuts.temper [Fintype X] [Nonempty X] (ht : 0 < t) {x p}
    (h : Cuts B v 1 (L.map (t⁻¹ • ·)) x p) :
    Cuts B v t L x (t*p) := by
  intro a b hab
  have ab : p < a / t + b * 1 := by
    apply lt_of_mul_lt_mul_right _ ht.le
    rw [add_mul, div_mul_cancel₀ _ ht.ne', mul_one, mul_comm p]
    exact hab
  filter_upwards [h _ _ ab] with n hn
  obtain ⟨z,hz,hz'⟩ := hn
  refine ⟨z,?_,hz'⟩
  have e := B.ρ_scale zero_lt_one ht (L.pow n) z
  rw [div_one, Layout.pow, Layout.map_pi] at e
  refine e.symm.trans_le ((Real.rpow_le_rpow (B.nn ..) hz ht.le).trans_eq ?_)
  rw [← Real.exp_mul,mul_assoc,div_mul_cancel₀ _ ht.ne']

theorem PriceSubfamily.temper (M : PriceSubfamily B v 1 g) (ht : 0 < t) :
    PriceSubfamily B v t (Slip.temper t '' g) where
  temp := ht
  valid := by
    rintro _ ⟨q,hq,rfl⟩
    exact (M.valid hq).temper ht
  stable := by
    rintro _ ⟨q,hq,rfl⟩ z
    exact ⟨_, M.stable hq _, q.temper_shift z t⟩
  trades _ _ _ L {x} hx := by
    obtain ⟨q,hq,c⟩ := M.trades (L.map (t⁻¹ • ·)) hx
    refine ⟨_, Set.mem_image_of_mem _ hq, ?_⟩
    rw [Slip.temper_ρ, Real.log_rpow ((M.valid hq).strict M.temp _ hx)]
    exact c.temper ht

end Scale

end OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests
