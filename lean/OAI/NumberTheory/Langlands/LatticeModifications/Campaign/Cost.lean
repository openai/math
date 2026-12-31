module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.TollLaw
public import OAI.NumberTheory.Langlands.PressureBook
import OAI.NumberTheory.Langlands.LatticeModifications.Convex

/-!
# Toll bridge — cost calculus

`fund_many`: without presupposing a global affordable domain, pay
a family of poles (only finite subsums need controlling). All prices
are bounded at this stage so we can use completeness through one width.

`Registry.bid_finite_tail`: continuity ingredient; even prior to
the sharp estimate a slope is bounded because of the headroom.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign

open Filter Topology Set

variable {I : Type*} {S : I → Type*} {U : UFrame I}
  {X D : Type} {A : Type*}


variable [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
  {ι : Type*}

omit [OrderBot A] in
lemma tail_of_gap {x y : A} {b : ℝ}
    (approx : ∀ ε > 0, ∃ z, gap x z ≤ ε ∧ TailLE z y b) :
    TailLE x y b := by
  intro s hs
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨z,xz,zy⟩ := approx ε e
  rw [add_comm]
  exact (clip_triangle x z y s).trans
    (add_le_add ((clip_le ..).trans xz) (zy s hs))


lemma pool (complete : CompleteThrough A) (f : ι → A) {fee : ι → ℝ}
    {b H : ℝ} (hH : 0 ≤ H)
    (cost : ∀ i, TailLE (f i) ⊥ (fee i))
    (width : ∀ i, lower H (f i) = ⊥) (budget : Budget fee b) :
    ∃ a, (∀ i, f i ≤ a) ∧ TailLE a ⊥ b ∧ gap a ⊥ ≤ H * b := by
  classical
  have fin (s : Finset ι) : TailLE (s.sup f) ⊥ b ∧ lower H (s.sup f) = ⊥ := by
    refine And.imp (fun h => TailLE.mono h (budget s)) id ?_
    induction s using Finset.induction_on with
    | empty => simpa using tailLE_of_le (le_refl (⊥ : A))
    | @insert i s hi ih =>
      rw [Finset.sup_insert,Finset.sum_insert hi,lower_sup,width,ih.2,sup_bot_eq]
      exact ⟨by simpa using (cost i).sup ih.1, rfl⟩
  have fg (s : Finset ι) : gap (s.sup f) ⊥ ≤ H * b :=
    (fin s).1.gap_le hH (fin s).2.le
  obtain ⟨a,hi,ap⟩ := directed_rank_limit (range (fun s : Finset ι => s.sup f))
    (range_nonempty _) (by
      rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩
      exact ⟨_, mem_range_self (s ∪ t), Finset.sup_mono Finset.subset_union_left,
        Finset.sup_mono Finset.subset_union_right⟩)

    (b := H * b + rk (⊥ : A)) (by
      rintro _ ⟨s,rfl⟩
      simpa [gap_eq, sub_le_iff_le_add] using fg s)
    (complete H) (by rintro _ ⟨s,rfl⟩; exact (fin s).2)
  refine ⟨a, fun i => ?_, tail_of_gap ?_, le_of_forall_pos_le_add ?_⟩
  · simpa using hi (mem_range_self ({i} : Finset ι))
  · intro ε e
    obtain ⟨_,⟨s,rfl⟩,g⟩ := ap ε e
    exact ⟨_,g.le,(fin s).1⟩
  · intro ε e
    obtain ⟨_,⟨s,rfl⟩,g⟩ := ap ε e
    rw [add_comm]
    exact (gap_triangle ..).trans (add_le_add g.le (fg s))

omit [OrderBot A] in
lemma tail_of_lower_one (x y : A) : TailLE (lower 1 x) y (gap x y) := by
  intro s hs
  have e := (convexOn_iff_slope_mono_adjacent.mp (convexOn_gap_lower x y)).2
    (show 0 ∈ Ici (0 : ℝ) from self_mem_Ici)
    (show s + 1 ∈ Ici (0 : ℝ) from (add_pos hs one_pos).le)
    zero_lt_one (by linarith)
  rw [lower_zero, lower_add hs.le zero_le_one, sub_zero, add_sub_cancel_right, div_one,
    le_div_iff₀ hs] at e
  unfold clip
  linarith [mul_nonneg (gap_nonneg (lower 1 x) y) hs.le]


lemma Registry.bid_finite_tail {G : Registry S X D} {P : Surface (U.Sky S) A}
    (r : P.Rich (G.country U)) {h : D → X → ℝ} (hc : Capped h) :
    ∃ b, TailLE (G.bid P h) ⊥ b := by
  have qc : Capped (fun z x => h z x + 1) := hc.add (.const 1)
  have he : lower 1 (G.bid P (fun z x => h z x + 1)) = G.bid P h := by
    rw [Registry.lower_bid r qc zero_le_one]
    simp only [add_sub_cancel_right]
  rw [← he]
  exact ⟨_, tail_of_lower_one _ _⟩

lemma tail_gap_lower {x : A} {b s} (tail : TailLE x ⊥ b) (hs : 0 < s) :
    gap x (lower s x) ≤ s * b := by
  simpa only [clip_eq_gap, sup_bot_eq] using tail s hs

lemma tail_of_lower {x y : A} (fin : ∃ b, TailLE x ⊥ b) {K}
    (th : ∀ ε > 0, TailLE (lower ε x) y K) : TailLE x y K := by
  obtain ⟨b,tail⟩ := fin
  apply tail_of_gap
  intro ε e
  have bp := add_pos_of_nonneg_of_pos tail.nonneg zero_lt_one
  have pd := div_pos e bp
  exact ⟨_, (tail_gap_lower tail pd).trans
    ((mul_le_mul_of_nonneg_left (show b ≤ b+1 by simp) pd.le).trans
      (div_mul_cancel₀ _ bp.ne').le),
    th _ pd⟩


open Sampling

variable {J F : Type} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
  {G : Plaques J D}
  {P : Surface (U.Sky S) A} {W : Wharf P X D F}

/-- Wharf cost law at power r and coefficient K (includes the factorial). -/
structure Wharf.Bankable (W : Wharf P X D F)
    (p : Port G X F) (area : F → ℝ) (r : ℕ) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  complete : CompleteThrough A
  rich :
    (∀ c : ℝ, ∃ a, P.Covers a (W.registry.country U) (fun _ => c)) →
    P.Rich (W.registry.country U)
  forms (b) (hon : p.honest b) (R : ℝ) (hR : 0 < R) (H : ℝ) :
    P.Forms (P.env (W.pole b R) (fun _ => H)) (W.pole b R) (fun _ => H)
  cost (b) (hon : p.honest b) (R : ℝ) (hR : 0 < R) (H : ℝ) (hH : 0 ≤ H) :
    TailLE (P.env (W.pole b R) (fun _ => H)) ⊥ (K * (H / R) ^ r * area b.foot)

namespace Wharf
variable {p : Port G X F} {area : F → ℝ} {r : ℕ} {K R H cap : ℝ}

lemma Bankable.monotone (bank : W.Bankable p area r K)
    {K'} (kk : K ≤ K') (nn : ∀ f, 0 ≤ area f) :
    W.Bankable p area r K' :=

  ⟨bank.nonneg.trans kk, bank.complete, bank.rich, bank.forms,
    fun b hon R hR H hH => (bank.cost b hon R hR H hH).mono
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right kk (by positivity)) (nn _))⟩

lemma Bankable.fund_many (bank : W.Bankable p area r K)
    (b : ι → Bill X D F) (hon : ∀ i, p.honest (b i))
    (budget : Budget (fun i => area (b i).foot) cap)
    (hR : 0 < R) (hH : 0 ≤ H) :
    ∃ a, (∀ i, P.Covers a (W.pole (b i) R) (fun _ => H)) ∧
      TailLE a ⊥ (K * (H / R) ^ r * cap) ∧
      gap a ⊥ ≤ H * (K * (H / R) ^ r * cap) := by
  have full i := bank.forms _ (hon i) R hR H
  have width i : lower H (P.env (W.pole (b i) R) (fun _ => H)) = ⊥ :=
    le_bot_iff.mp ((full i H hH _).mpr (P.covers_free fun _ _ => by simp))
  obtain ⟨a,hi,t,g⟩ := pool (b := K * (H / R) ^ r * cap)
    bank.complete _ hH (fun i => bank.cost _ (hon i) R hR H hH) width
    (fun s => by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (budget s) (mul_nonneg bank.nonneg (by positivity)))
  exact ⟨a,fun i => (full i).covers.up (hi i),t,g⟩


lemma Bankable.pledge {h g : D → X → ℝ} {t μ j : ℝ}
    (bank : W.Bankable p area r K)
    (b : ι → Bill X D F) (hon : ∀ i, p.honest (b i))
    (budget : Budget (fun i => area (b i).foot) cap)
    (hR : 0 < R) (hH : 0 ≤ H)
    (high : ∀ z x, h z x - μ + t * j * R ≤ H) :
    ∃ a, (∀ i, W.Pays h g a t μ j R (b i)) ∧
      TailLE a ⊥ (K * (H / R) ^ r * cap) ∧
      gap a ⊥ ≤ H * (K * (H / R) ^ r * cap) := by
  obtain ⟨a,c,t,g⟩ := bank.fund_many b hon budget hR hH
  exact ⟨a,fun i _ _ _ => (c i).down (fun _ _ => high _ _),t,g⟩

omit [Ranked A] [Lowers A] [OrderBot A] in
lemma Pays.up {h g : D → X → ℝ} {t μ j : ℝ} {a a' b}
    (ha : W.Pays h g a t μ j R b) (le : a ≤ a') :
    W.Pays h g a' t μ j R b :=
  fun _ hz act => (ha _ hz act).up le

variable [SMul J X]

/-- Rescue an incomplete list of pole payments. -/
lemma Tuned.rescue (bank : W.Bankable p area r K)
    {h g : D → X → ℝ} {t ε μ ξ c d j : ℝ} {M : DispatchList X D F}
    (tuned : W.Tuned p h g t ε μ)
    (cM : p.Cleared μ ξ c d j M)
    (hR : d ≤ R) (hH : 0 ≤ H)

    (high : ∀ z x, h z x - μ + t * j * R ≤ H)
    (keep : M.Id → Prop)
    (except : Exceptions (fun i => area (M i).foot) keep cap)
    (y : A) (hy : W.registry.Strikes P y g)
    (pay : ∀ i, keep i → W.Pays h g y t μ j R (M i)) :
    ∃ b ≥ y, W.registry.Strikes P b (fun z x => h z x - ε) ∧
      gap b y ≤ H * (K * (H / R) ^ r * cap) := by
  obtain ⟨a,pa,-,ga⟩ := bank.pledge (g := g) (cap := cap)
    (fun i : {i // ¬keep i} => M i) (fun i => cM.honest _)
    (fun s => by
      let f : {i // ¬keep i} ↪ M.Id := ⟨Subtype.val, Subtype.val_injective⟩
      simpa [f] using except (s.map f) (by
        simp only [Finset.mem_map]
        rintro _ ⟨i,-,rfl⟩
        exact i.property))
    (cM.c_pos.trans (cM.lt.trans_le hR)) hH high
  refine ⟨a ⊔ y, le_sup_right, tuned _ _ _ _ _ cM R hR _
    (hy.up le_sup_right) (fun i => ?_), ?_⟩
  · by_cases k : keep i
    · exact (pay i k).up le_sup_right
    · exact (pa ⟨i,k⟩).up le_sup_left
  · have e : gap (a ⊔ y) y = gap a y := by simp [gap_eq]
    rw [e]
    exact (gap_anti_right bot_le a).trans ga

omit [Ranked A] [Lowers A] [OrderBot A] in
lemma TollLaw.raise {h g : D → X → ℝ} {t u : ℝ}
    (law : W.TollLaw p h g t) (tu : t ≤ u) :
    W.TollLaw p h g u := by
  intro ε e
  obtain ⟨μ,pos,tuned⟩ := law ε e
  refine ⟨μ,pos,fun _ _ _ _ _ cM R rd _ sg pay =>
    tuned _ _ _ _ _ cM R rd _ sg (fun i _ hz act => (pay i _ hz act).down (fun _ _ => ?_))⟩
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right tu cM.j_pos.le)
      (cM.c_pos.trans (cM.lt.trans_le rd)).le)

/-- Lag with some bills unpurchased, uniform in R on a bounded price range. -/
lemma Bankable.lag (bank : W.Bankable p area r K)
    {h g : D → X → ℝ} (hc : Capped h)
    (rich : P.Rich (W.registry.country U))
    {ε t : ℝ} (he : 0 < ε) (ht : 0 ≤ t)
    {hi dust : A} (gross : hi ≤ W.registry.bid P h ⊔ dust)
    (reserve : W.registry.Strikes P dust g) :
    ∀ᶠ bad in 𝓝[>] (0 : ℝ),
      ∀ μ, W.Tuned p h g t ε μ →
      ∀ ξ c d j M, p.Cleared μ ξ c d j M →
      ∀ keep, Exceptions (fun i => area (M i).foot) keep bad →
      ∀ R, d ≤ R → 1 ≤ R → j * R ≤ 1 →
      ∀ a, (∀ i, keep i → W.Pays h g a t μ j R (M i)) →
        gap (lower ε hi) (dust ⊔ a) ≤ ε := by

  obtain ⟨C,hC⟩ := hc
  let H := max 0 C + t
  have hH : 0 ≤ H := add_nonneg (le_max_left ..) ht
  have ev : ∀ᶠ bad in 𝓝[>] (0 : ℝ), H * (K * H ^ r * bad) ≤ ε := by
    have cont : Continuous fun bad => H * (K * H ^ r * bad) := by fun_prop
    exact cont.continuousWithinAt.eventually (ge_mem_nhds (by simpa))
  filter_upwards [ev,self_mem_nhdsWithin] with bad bc bp
  intro μ tuned ξ c d j M cM keep exc R rd r1 jr a pay
  have high z x : h z x - μ + t*j*R ≤ H := by
    rw [mul_assoc]
    exact add_le_add ((sub_le_self _ cM.μ_pos.le).trans (le_max_of_le_right (hC _ _)))
      (mul_le_of_le_one_right ht jr)
  obtain ⟨b,hb,s,cost⟩ := tuned.rescue bank cM rd hH high keep exc (dust ⊔ a)
    (reserve.up le_sup_left) (fun i k => (pay i k).up le_sup_right)
  have hi_le : lower ε hi ≤ b := by
    refine (lower_mono _ gross).trans ?_
    rw [lower_sup]
    exact sup_le ((Registry.lower_bid_le rich ⟨C,hC⟩ he.le).mpr s)
      ((lower_le ..).trans (le_sup_left.trans hb))
  have rp := one_pos.trans_le r1
  refine (gap_mono_left hi_le _).trans (cost.trans (le_trans ?_ bc))
  have le : H / R ≤ H := div_le_self hH r1
  have kn := bank.nonneg
  change 0 < bad at bp
  gcongr

end Wharf
end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
