module

public import OAI.Probability.Langlands.Amal.Grade
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.UrysohnsLemma

/-!
# Child rank observables
-/

noncomputable section

open OAI.NumberTheory.Langlands

namespace OAI.Probability.Langlands.Amal

open scoped Ac

open Alg Slots

variable {Λ κ : Type} {A : Ac.{0}} [Abel A] [Measured A] [Tensor A]
local notation "S" => Slots Λ κ
local notation "K" => Cube S A

def Visible (r : (W : World A) → Env S W.B → ℝ) : Prop :=
  ∃ f : K → ℝ, Continuous f ∧
    ∀ W T, r W T = f (T.law W) * T.mass

namespace Visible

variable {p q : (W : World A) → Env (Slots Λ κ) W.B → ℝ}

theorem add (hp : Visible p) (hq : Visible q) :
    Visible (fun W T => p W T + q W T) := by
  obtain ⟨f,hf,h⟩ := hp
  obtain ⟨g,hg,k⟩ := hq
  exact ⟨_, hf.add hg, fun W T => by dsimp; rw [h,k,add_mul]⟩

theorem sub (hp : Visible p) (hq : Visible q) :
    Visible (fun W T => p W T - q W T) := by
  obtain ⟨f,hf,h⟩ := hp
  obtain ⟨g,hg,k⟩ := hq
  exact ⟨_, hf.sub hg, fun W T => by dsimp; rw [h,k,sub_mul]⟩

theorem mul (hp : Visible p) (c : ℝ) :
    Visible (fun W T => p W T * c) := by
  obtain ⟨f,hf,h⟩ := hp
  exact ⟨fun z => f z * c, hf.mul continuous_const, fun W T => by dsimp; rw [h,mul_right_comm]⟩

variable [TensorMeasured A] [AllLengths A]

section
variable {X Y Z U : Alg (Slots Λ κ) A}

theorem rk (f : Mor X Y) :
    Visible fun (W : World A) (T : Env S W.B) => (len W.B).rk ((T.evalAF W.j).map f) := by
  cases X using objInd; cases Y using objInd
  obtain ⟨t,c,ht⟩ := exists_test f
  refine ⟨fun z => obs t z * c, by fun_prop, fun W T => ?_⟩
  change T.rk W f = _
  rw [ht, T.rk_obs W, mul_right_comm]

theorem cut (f : Mor X Z) (g : Mor Y Z) :
    Visible fun (W : World A) (T : Env S W.B) =>
      (len W.B).sb ((T.evalAF W.j).preRange f g) := by
  simp only [cut_len]; exact ((rk _).add (rk _)).sub (rk _)

theorem sub_read (f : Mor X Z) (g : Mor Y Z) (k : Mor X U) :
    Visible fun (W : World A) (T : Env S W.B) =>
      subRead ((T.evalAF W.j).preRange f g) ((T.evalAF W.j).map k) := by
  simp only [subRead_cut]; exact (cut _ _).sub (cut _ _)

theorem quo_read (f : Mor X Z) (g : Mor Y Z) (k : Mor U X) :
    Visible fun (W : World A) (T : Env S W.B) =>
      quoRead ((T.evalAF W.j).preRange f g) ((T.evalAF W.j).map k) := by
  simp only [quoRead_cut]; exact (rk _).sub (cut _ _)

end

variable (a : Fork Λ κ A)

theorem rk_child (b : Bool) {X Y : A} (k : Arr S X Y) :
    Visible fun (W : World A) (T : Env S W.B) => (a.child W T b).rk W k := by
  cases b
  · simp only [Fork.child, Env.rk_right, Shear.rk_sub]
    have he (W : World A) : len W.B (W.j a.p) = len A a.p := W.scales.len_eq _
    simp only [he]
    exact (sub_read (zip a.s.f (aid (obj S X))) (zip a.s.g (aid _))
      (zip (aid _) k)).mul _
  · simp only [Fork.child, Env.rk_right, Shear.rk_quo]
    have he (W : World A) : len W.B (W.j a.p) = len A a.p := W.scales.len_eq _
    simp only [he]
    exact (quo_read (zip a.s.f (aid (obj S Y))) (zip a.s.g (aid _))
      (zip (aid _) k)).mul _

theorem mass_child (b : Bool) :
    Visible fun (W : World A) (T : Env S W.B) => (a.child W T b).mass := by
  simpa only [Env.rk_aid, len_tUnit, mul_one] using rk_child a b (aid (obj S (tUnit A)))

theorem defect (b : Bool) (t : Test S A) :
    Visible fun (W : World A) (T : Env S W.B) =>
      (a.child W T b).rk W t.f - (a.child W T b).mass * obs t (T.law W) := by
  apply (rk_child a b t.f).sub
  obtain ⟨f,hf,h⟩ := mass_child a b
  dsimp only at h
  exact ⟨fun z => f z * obs t z, by fun_prop, fun W T => by dsimp; rw [h,mul_right_comm]⟩

end Visible

def score (x : ℝ) := -((1 - x)^2)

@[fun_prop] theorem continuous_score : Continuous score := by unfold score; fun_prop

private theorem score_gap {m n c x y z : ℝ}
    (hc : m + n = c) (h : x * m + y * n ≤ z * c) (hz : z ≤ 1) :
    (score x * m + score y * n) + ((x-z)^2 * m + (y-z)^2 * n) ≤ score z * c := by
  subst c
  unfold score
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hz)]

private theorem gap_part {m c x z d : ℝ} (hm : 0 ≤ m) (hc : m ≤ c)
    (hd : x * m - m * z = d * c) :
    d^2 * c ≤ (x-z)^2 * m := by
  rcases (hm.trans hc).eq_or_lt with h | h
  · rw [← h, mul_zero]; exact mul_nonneg (sq_nonneg _) hm
  apply (mul_le_mul_iff_left₀ h).mp
  calc
    _ = (d * c)^2 := by ring
    _ = (x-z)^2 * m * m := by rw [← hd]; ring
    _ ≤ (x-z)^2 * m * c := mul_le_mul_of_nonneg_left hc (mul_nonneg (sq_nonneg _) hm)

def Env.cost (W : World A) (T : Env S W.B) (f : K → ℝ) := f (T.law W) * T.mass

variable [TensorMeasured A] [AllLengths A]

theorem score_loss (a : Fork Λ κ A) (b : Bool) (t : Test S A) :
    ∃ d : K → ℝ, Continuous d ∧
    (∀ (W : World A) (T : Env S W.B),
      (a.child W T b).rk W t.f - (a.child W T b).mass * obs t (T.law W) = T.cost W d) ∧
    (∀ (W : World A) (T : Env S W.B),
      (a.child W T false).cost W (score ∘ obs t) + (a.child W T true).cost W (score ∘ obs t)
        + T.cost W (fun z => (d z)^2) ≤ T.cost W (score ∘ obs t)) := by
  obtain ⟨d,hd,h⟩ := Visible.defect a b t
  refine ⟨d,hd,h,fun W T => ?_⟩
  have hn := (a.child W T false).mass_nonneg
  have hn' := (a.child W T true).mass_nonneg
  have hc := a.mass W T
  have hr := a.rk_le W T t.f
  rw [Env.rk_obs, Env.rk_obs, Env.rk_obs] at hr
  apply le_trans _ (score_gap hc hr (obs_le_one ..))
  refine add_le_add le_rfl ?_
  specialize h W T
  dsimp only at h
  rw [Env.rk_obs] at h
  cases b
  · exact (gap_part hn (by linarith only [hc,hn']) h).trans
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hn'))
  · exact (gap_part hn' (by linarith only [hc,hn]) h).trans
      (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) hn))

end OAI.Probability.Langlands.Amal

/-!
# Realizing a limiting positive functional
-/

namespace OAI.Probability.Langlands.Amal

open Filter MeasureTheory
open scoped Topology

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]

omit [T2Space X] in
theorem vanishes_on_support (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ)
    (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) (hint : ∫ x, f x ∂μ ≤ 0)
    {x} (hx : x ∈ μ.support) : f x = 0 := by
  have ha := (integral_eq_zero_iff_of_nonneg hn (hf.integrable_of_hasCompactSupport
    (.of_compactSpace _))).mp (hint.antisymm (integral_nonneg hn))
  exact μ.support_subset_of_isClosed (isClosed_eq hf continuous_const) ha hx

omit [CompactSpace X] [T2Space X] [BorelSpace X] in
private theorem support_full (μ : Measure X) [μ.Regular] :
    ∀ᵐ x ∂μ, x ∈ μ.support := by
  classical
  change μ μ.supportᶜ = 0
  rw [Measure.isOpen_compl_support.measure_eq_iSup_isCompact μ]
  simp only [ENNReal.iSup_eq_zero]
  intro K h hK
  have hx : ∀ x : X, ∃ V ∈ 𝓝 x, x ∈ K → μ V = 0 := by
    intro x
    by_cases hk : x ∈ K
    · obtain ⟨V,hV,hμ⟩ := Measure.notMem_support_iff_exists.mp (show x ∉ μ.support from h hk)
      exact ⟨V,hV,fun _ => hμ⟩
    · exact ⟨_, Filter.univ_mem, by intro; contradiction⟩
  choose V hV hμ using hx
  obtain ⟨t,ht,hs⟩ := hK.elim_nhds_subcover V (fun x _ => hV x)
  apply measure_mono_null hs
  exact (measure_biUnion_null_iff t.countable_toSet).mpr (fun x hx => hμ x (ht x hx))

theorem radon_limit {I : Type} (U : Ultrafilter I)
    (m : I → (X → ℝ) → ℝ) (S : Set X)
    (hc : ∀ i c, m i (fun _ => c) = c)
    (ha : ∀ i f g, m i (fun x => f x + g x) = m i f + m i g)
    (hs : ∀ i (c : ℝ) f, m i (fun x => c * f x) = c * m i f)
    (hm : ∀ i f g, (∀ x ∈ S, f x ≤ g x) → m i f ≤ m i g) :
    ∃ μ : Measure X,
      IsProbabilityMeasure μ ∧
      (∀ᵐ x ∂μ, x ∈ μ.support) ∧
      μ.support ⊆ closure S ∧
      ∀ f : X → ℝ, Continuous f → Tendsto (fun i => m i f) U (𝓝 (∫ x, f x ∂μ)) := by
  have hlim (f : CompactlySupportedContinuousMap X ℝ) :
      ∃ y, Tendsto (fun i => m i f) U (𝓝 y) := by
    obtain ⟨a,ha'⟩ := (isCompact_range f.continuous).bddBelow
    obtain ⟨b,hb'⟩ := (isCompact_range f.continuous).bddAbove
    have hb : ∀ i, m i f ∈ Set.Icc a b := fun i =>
      ⟨(hc i a).symm.trans_le (hm i _ _ (fun x _ => ha' ⟨x,rfl⟩)),
        (hm i _ _ (fun x _ => hb' ⟨x,rfl⟩)).trans_eq (hc i b)⟩
    obtain ⟨y,-,hy⟩ := (isCompact_Icc (a:=a) (b:=b)).ultrafilter_le_nhds'
      (U.map (fun i => m i f)) (show ∀ᶠ i in (U : Filter I), _ from Eventually.of_forall hb)
    exact ⟨y,hy⟩
  choose l hl using hlim
  let L : PositiveLinearMap ℝ (CompactlySupportedContinuousMap X ℝ) ℝ := {
    toFun := l
    map_add' f g := tendsto_nhds_unique (hl _) (((hl f).add (hl g)).congr
      (fun i => (ha i f g).symm))
    map_smul' c f := tendsto_nhds_unique (hl _) (((hl f).const_mul c).congr
      (fun i => (hs i c f).symm))
    monotone' f g h := le_of_tendsto_of_tendsto' (hl f) (hl g)
      (fun i => hm i f g (fun x _ => h x)) }
  let μ := RealRMK.rieszMeasure L
  have hint (f : X → ℝ) (hf : Continuous f) :
      Tendsto (fun i => m i f) U (𝓝 (∫ x, f x ∂μ)) := by
    let F : CompactlySupportedContinuousMap X ℝ :=
      ⟨⟨f,hf⟩, HasCompactSupport.of_compactSpace _⟩
    change Tendsto _ _ (𝓝 (∫ x, F x ∂(RealRMK.rieszMeasure L)))
    rw [RealRMK.integral_rieszMeasure]
    exact hl F
  refine ⟨μ, ⟨?_⟩, support_full μ, ?_, hint⟩
  · have ht := hint (fun _ => 1) continuous_const
    simp only [hc, integral_const, smul_eq_mul, mul_one] at ht
    exact (ENNReal.toReal_eq_one_iff _).mp (tendsto_nhds_unique ht tendsto_const_nhds)
  · intro x hx
    by_contra h
    obtain ⟨f,hf,hx',hn⟩ := exists_continuous_zero_one_of_isClosed
      isClosed_closure isClosed_singleton (Set.disjoint_singleton_right.mpr h)
    have hz := vanishes_on_support μ f f.continuous (fun y => (hn y).1)
      (le_of_tendsto' (hint f f.continuous) (fun i =>
        (hm i f (fun _ => 0) (fun _ hy => (hf (subset_closure hy)).le)).trans_eq (hc i 0))) hx
    exact one_ne_zero ((hx' (Set.mem_singleton x)).symm.trans hz)

end OAI.Probability.Langlands.Amal

namespace OAI.Probability.Langlands.Amal

open Filter

/-- A simultaneous minimum up to vanishing error, for moves that can
only lower all the costs. -/
theorem minimizing_ultra {T I M : Type} [Nonempty I]
    (c : T → I → ℝ) (hb : ∀ t, BddBelow (Set.range (c t)))
    (move : M → I → I) (hm : ∀ a t i, c t (move a i) ≤ c t i) :
    ∃ U : Ultrafilter I, ∀ t ε, 0 < ε →
      ∀ᶠ i in (U : Filter I), ∀ a, c t i ≤ c t (move a i) + ε := by
  classical
  choose b hb' using hb
  let cost (s : Finset T) (i : I) := ∑ t ∈ s, c t i
  have hl (s : Finset T) : BddBelow (Set.range (cost s)) :=
    ⟨∑ t ∈ s, b t, by
      rintro _ ⟨i,rfl⟩
      exact Finset.sum_le_sum (fun t _ => hb' t ⟨i,rfl⟩)⟩
  let P := Finset T × {ε : ℝ // 0 < ε}ᵒᵈ
  have hm' (p : P) : ∃ i, ∀ a, ∀ t ∈ p.1, c t i ≤ c t (move a i) + p.2.ofDual.1 := by
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := exists_lt_of_csInf_lt (Set.range_nonempty (cost p.1))
      (lt_add_of_pos_right _ p.2.ofDual.2)
    refine ⟨i, fun a t ht => ?_⟩
    have h : c t i - c t (move a i) ≤ cost p.1 i - cost p.1 (move a i) := by
      unfold cost
      rw [← Finset.sum_sub_distrib]
      exact Finset.single_le_sum (f := fun u => c u i - c u (move a i))
        (fun _ _ => sub_nonneg.mpr (hm ..)) ht
    linarith only [h,hi,csInf_le (hl p.1) (Set.mem_range_self (move a i))]
  choose j hj using hm'
  have : Nonempty P := ⟨⟨∅,⟨1,zero_lt_one⟩⟩⟩
  refine ⟨(Ultrafilter.of (atTop : Filter P)).map j, fun t ε hε => ?_⟩
  change ∀ᶠ p in (Ultrafilter.of (atTop : Filter P) : Filter P), ∀ a, c t (j p) ≤ c t (move a (j p)) + ε
  apply (Ultrafilter.of_le _)
  filter_upwards [eventually_ge_atTop (⟨{t},⟨ε,hε⟩⟩ : P)] with p hp a
  exact (hj p a t (hp.1 (Finset.mem_singleton_self _))).trans (add_le_add le_rfl hp.2)

end OAI.Probability.Langlands.Amal

/-!
# Splitting to cleanliness
-/

namespace OAI.Probability.Langlands.Amal

open scoped Ac

open Filter MeasureTheory
open scoped Topology

open Alg Slots

variable {Λ κ : Type} {A : Ac.{0}} [Abel A] [Measured A] [Tensor A]
local notation "S" => Slots Λ κ
local notation "K" => Cube S A

local notation "R" => Recipe Λ κ A

namespace Purify

variable (W : World A)

def avg : R → Env S W.B → (K → ℝ) → ℝ
  | [], T, f => T.cost W f
  | a :: r, T, f => avg r (a.child W T false) f + avg r (a.child W T true) f

variable (r : Recipe Λ κ A) (T : Env (Slots Λ κ) W.B)

theorem avg_const (c : ℝ) : avg W r T (fun _ => c) = c * T.mass := by
  induction r generalizing T with
  | nil => rfl
  | cons a r ih => rw [avg, ih, ih, ← mul_add, a.mass]

theorem avg_add (f g : K → ℝ) :
    avg W r T (fun z => f z + g z) = avg W r T f + avg W r T g := by
  induction r generalizing T with
  | nil => exact add_mul _ _ _
  | cons a r ih => rw [avg, ih, ih, avg, avg, add_add_add_comm]

theorem avg_mul (c : ℝ) (f : K → ℝ) :
    avg W r T (fun z => c * f z) = c * avg W r T f := by
  induction r generalizing T with
  | nil => exact mul_assoc _ _ _
  | cons a r ih => rw [avg, ih, ih, avg, mul_add]

theorem avg_obs (t : Test S A) :
    avg W r T (obs t) = (grade W r T).rk W t.f := by
  induction r generalizing T with
  | nil => exact (T.rk_obs W t).symm
  | cons a r ih => rw [avg, ih, ih, grade, Env.rk_plus]

theorem obs_le (t : Test S A) :
    avg W r T (obs t) ≤ T.rk W t.f := by
  induction r generalizing T with
  | nil => exact (T.rk_obs W t).symm.le
  | cons a r ih => rw [avg]; exact (add_le_add (ih _) (ih _)).trans (a.rk_le W T _)

theorem depth_le {b : K → ℝ} {n} (hn : r.length ≤ n) {X : A} {f : Arr S X X}
    (hd : Depth b n f) :
    T.rk W f ≤ avg W r T b := by
  induction r generalizing T n f with
  | nil => exact hd.bound W T
  | cons a r ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hn
      obtain ⟨g,h,rfl,hg,hh⟩ := hd
      exact (a.rk_seq_le W T g h).trans (add_le_add (ih _ hn hh) (ih _ hn hg))

variable [AllLengths A]

def normal := {z : K | ∃ T : Env S W.B, T.mass = 1 ∧ T.law W = z}

theorem avg_mono {f g : K → ℝ} (h : ∀ z ∈ normal W, f z ≤ g z) :
    avg W r T f ≤ avg W r T g := by
  induction r generalizing T with
  | nil =>
    simp only [avg, Env.cost]
    rcases T.mass_nonneg.eq_or_lt with hz | hp
    · simp [← hz]
    exact mul_le_mul_of_nonneg_right (h _ (T.normalize W hp)) hp.le
  | cons a r ih => rw [avg, avg]; exact add_le_add (ih _) (ih _)

variable [TensorMeasured A]

def charge (t : Test S A) := avg W r T (score ∘ obs t)

theorem loss (t : Test S A) (a : Fork Λ κ A) (b : Bool) :
    ∃ d : K → ℝ, Continuous d ∧
      (∀ (V : World A) (T : Env S V.B),
        (a.child V T b).rk V t.f - (a.child V T b).mass * obs t (T.law V) = T.cost V d) ∧
      ∀ r, charge W (r++[a]) T t + avg W r T (fun z => (d z)^2) ≤ charge W r T t := by
  obtain ⟨d,hd,h,h'⟩ := score_loss a b t
  refine ⟨d,hd,h,fun r => ?_⟩
  induction r generalizing T with
  | nil => exact h' W T
  | cons a' r ih =>
    unfold charge
    rw [List.cons_append, avg, avg, avg, add_add_add_comm]
    exact add_le_add (ih _) (ih _)

theorem charge_append (t : Test S A) (a : Fork Λ κ A) :
    charge W (r++[a]) T t ≤ charge W r T t := by
  obtain ⟨d,-,-,h⟩ := loss W T t a false
  apply le_trans _ (h r)
  apply le_add_of_nonneg_right
  rw [← zero_mul T.mass, ← avg_const W r]
  exact avg_mono W r T (fun z _ => sq_nonneg (d z))

variable (hn : T.mass = 1)
include hn

omit [TensorMeasured A] in
theorem charge_bdd (t : Test S A) :
    BddBelow (Set.range fun r => charge W r T t) := by
  obtain ⟨x,hx⟩ := (isCompact_range (continuous_score.comp (continuous_obs t))).bddBelow
  refine ⟨x, ?_⟩
  rintro _ ⟨r,rfl⟩
  have he := avg_const W r T x
  rw [hn, mul_one] at he
  exact he.symm.trans_le (avg_mono W r T (g := score ∘ obs t) (fun z _ => hx ⟨z,rfl⟩))

public theorem purify (hl : LiftLaws (Λ := Λ) (κ := κ) W) :
    HasGradeSpectrum W T := by
  obtain ⟨U,hU⟩ := minimizing_ultra (fun t r => charge W r T t) (charge_bdd W T hn)
    (fun a r => r ++ [a]) (fun a t r => charge_append W r T t a)
  obtain ⟨μ,hμ,hfull,hs,hint⟩ := radon_limit U (fun r => avg W r T) (normal W)
    (fun r c => (avg_const W r T c).trans (by rw [hn,mul_one]))
    (fun r => avg_add W r T) (fun r => avg_mul W r T) (fun r _ _ => avg_mono W r T)
  have clean : ∀ z ∈ μ.support, CleanLaw z := by
    intro z hz
    obtain ⟨V,T',hn',rfl⟩ := hl z (hs hz)
    refine ⟨V,T',clean_of_child V T' hn' ?_,rfl⟩
    intro a b t
    obtain ⟨d,hd,h,h'⟩ := loss W T t a b
    have hc : Continuous (fun z => (d z)^2) := hd.pow 2
    have hzle : (∫ z, (d z)^2 ∂μ) ≤ 0 := by
      apply le_of_forall_pos_le_add
      intro ε hε
      rw [zero_add]
      apply le_of_tendsto (hint _ hc)
      filter_upwards [hU t ε hε] with r hr
      exact le_of_add_le_add_left ((h' r).trans (hr a))
    have hvan := vanishes_on_support μ _ hc (fun z => sq_nonneg _) hzle hz
    have hv : d (T'.law V) = 0 := by simpa using hvan
    rw [← T'.obs_law V hn', ← sub_eq_zero, h, Env.cost, hv, zero_mul]
  have sp : ∃ s : Spectrum (T.law W), s.μ = μ := by
    refine ⟨{ μ, full := hfull, clean, lower := ?_, upper := ?_ },rfl⟩
    · intro t
      rw [T.obs_law W hn]
      exact le_of_tendsto' (hint _ (continuous_obs t)) (fun r => obs_le W r T t)
    · intro b hb ε hε
      obtain ⟨r,hr⟩ := ((hint _ hb).eventually
        (gt_mem_nhds (lt_add_of_pos_right _ hε))).exists
      filter_upwards [eventually_ge_atTop r.length] with n hn' t hd
      exact (T.obs_law W hn t).trans_le ((depth_le W r T hn' hd).trans hr.le)
  obtain ⟨s,hs⟩ := sp
  refine ⟨s,U,fun t => ?_⟩
  rw [hs]
  exact (hint _ (continuous_obs t)).congr (fun r => avg_obs W r T t)

end Purify

end OAI.Probability.Langlands.Amal
