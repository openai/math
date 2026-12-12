module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.RungeExhaustion
public import OAI.NumberTheory.Transcendence.Geo.Analytic.DbarLocal
import OAI.NumberTheory.Transcendence.Geo.Analytic.FormCR
import OAI.NumberTheory.Transcendence.Geo.Analytic.Montel

/-! # Global ∂̄ solvability by exhaustion

We already have solutions on each exhausted product. We choose
successive solutions whose differences are analytic and summably
small on smaller products, then pass to the limit.
The correction uses Runge approximation in degree zero,
exactness and cutoffs in higher degrees.

-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

namespace RungeExhaustion

open Ext Module

variable {ι : Type*} [Fintype ι]
local notation "E" => (ι → ℂ)
variable {w : Set (ι → ℂ)} (r : RungeExhaustion w)
  {f : (ι → ℂ) → Ext (ι → ℂ)} {p q : ℤ} {n : ℕ}

private abbrev W (n : ℕ) := univ.pi (r.u n)

private lemma op (n) : IsOpen (r.W n) :=
  isOpen_set_pi finite_univ (fun i _ => r.isOpen n i)

private lemma cp (n) : IsCompact (closure (r.W n)) := by
  rw [W, closure_pi_set]
  exact isCompact_univ_pi (r.compact n)

private lemma nextW (n) : closure (r.W n) ⊆ r.W (n+1) := by
  rw [W, closure_pi_set]
  exact pi_mono (fun i _ => r.step n i)

private lemma mono : Monotone r.W :=
  monotone_nat_of_le_succ fun n => subset_closure.trans (r.nextW n)

private lemma sub (n) : r.W n ⊆ w :=
  (subset_iUnion _ n).trans r.exhaust.subset

private lemma lift (hf : SmoothTypeOn (r.W (n+1)) p q f)
    (hd : ∀ x ∈ r.W (n+1), dbar f x = 0) (hq : 0 < q) :
    ∃ g, SmoothTypeOn (r.W n) p (q-1) g ∧ EqOn (dbar g) f (r.W n) :=
  hf.solve_pi hd hq (r.isOpen _) (r.isOpen n) (r.compact n) (r.step n)


private lemma approx_type (ha : AnalyticOnNhd ℂ f (r.W (n+1)))
    (ht : ∀ x ∈ r.W n, (f x).HasType p q) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, SmoothTypeOn w p q g ∧ AnalyticOnNhd ℂ g w ∧
      ∀ x ∈ r.W n, ‖f x - g x‖ ≤ ε := by
  let e := (finBasis ℂ (Ext E)).equivFun.toContinuousLinearEquiv
  let L := (biproj p q).toContinuousLinearMap.comp e.symm.toContinuousLinearMap
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp L.uniformContinuous ε hε
  have hi (i) : AnalyticOnNhd ℂ (fun x => e (f x) i) (r.W (n+1)) :=
    fun x hx => ((ContinuousLinearMap.proj (φ:=fun _ => ℂ) (R:=ℂ) i).analyticAt _).comp ((e.analyticAt _).comp (ha x hx))
  choose g hg he using fun i => r.approx n _ (hi i) (δ/2) (half_pos hδ)
  have hL : AnalyticOnNhd ℂ (fun x => L (fun i => g i x)) w :=
    fun x hx => (L.analyticAt _).comp
      ((regAt_pi.mpr fun i => holAt_of_analyticAt (hg i x hx)).analyticAt)
  refine ⟨_, ⟨fun x hx => ((hL x hx).contDiffAt).restrict_scalars ℝ, fun x _ => hasType_biproj ..⟩,
    hL, fun x hx => ?_⟩
  have hxL : L (e (f x)) = f x := by simp [L,(ht x hx).biproj_self]
  rw [← dist_eq_norm, ← hxL]
  apply le_of_lt
  apply h
  refine lt_of_le_of_lt ((dist_pi_le_iff (half_pos hδ).le).mpr (fun i => ?_)) (half_lt_self hδ)
  rw [dist_eq_norm]
  exact he i x hx

private lemma approx_closed (hf : SmoothTypeOn (r.W (n+2)) p q f)
    (hd : ∀ x ∈ r.W (n+2), dbar f x = 0) (hq : 0 ≤ q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g, SmoothTypeOn w p q g ∧ (∀ x ∈ w, dbar g x = 0) ∧
      AnalyticOnNhd ℂ (f-g) (r.W n) ∧ ∀ x ∈ r.W n, ‖f x - g x‖ ≤ ε := by
  rcases hq.eq_or_lt with (rfl|hq)
  · have ha : AnalyticOnNhd ℂ f (r.W (n+2)) := by
      intro x hx
      rw [analyticAt_iff]
      refine ((r.op _).eventually_mem hx).mono fun y hy => ?_
      exact (analyticity (hf.diff hy)
        (((r.op _).eventually_mem hy).mono fun _ hz => hf.type hz)).mpr (hd y hy)
    obtain ⟨g,hg,hga,e⟩ := r.approx_type (n:=n)
      (ha.mono (r.mono (by omega))) (fun _ hx => hf.type (r.mono (by omega) hx)) hε
    exact ⟨g,hg,fun x hx => dbar_eq_zero (hga x hx).differentiableAt,
      (ha.mono (r.mono (by omega))).sub (hga.mono (r.sub n)),e⟩
  · obtain ⟨v,hv,ev⟩ := r.lift hf hd hq
    obtain ⟨z,hz,ez⟩ := hv.extend (r.op _) (r.cp _) (r.nextW n)
    have dz := hz.dbar isOpen_univ
    rw [sub_add_cancel] at dz
    have eq : EqOn (dbar z) f (r.W n) := by
      intro x hx
      rw [dbar_congr (ez.eventuallyEq_of_mem ((r.op n).mem_nhds hx))]
      exact ev (r.mono (Nat.le_succ n) hx)
    refine ⟨_, dz.mono (subset_univ _), fun x _ => hz.dbar_sq isOpen_univ (mem_univ x),
      fun x hx => (analyticAt_const (v:=0)).congr ?_, fun x hx => by rw [eq hx]; simp [hε.le]⟩
    filter_upwards [(r.op n).eventually_mem hx] with y hy
    rw [Pi.sub_apply, eq hy, sub_self]

private lemma relation_seq {A : Type*} (P : ℕ → A → Prop)
    (R : ℕ → ℕ → A → A → Prop)
    (init : ∃ a, P 0 a)
    (step : ∀ n a, P n a → ∃ b, P (n+1) b ∧ R n (n+1) a b)
    (refl : ∀ n a, R n n a a)
    (trans : ∀ i j k a b c, i ≤ j → R i j a b → R j k b c → R i k a c) :
    ∃ s : ℕ → A, (∀ n, P n (s n)) ∧ ∀ i j, i ≤ j → R i j (s i) (s j) := by
  obtain ⟨a,ha⟩ := init
  choose f hf he using step
  let s : ∀ n, {x // P n x} := Nat.rec ⟨a,ha⟩ (fun n x => ⟨_, hf n x.1 x.2⟩)
  refine ⟨fun n => (s n).1, fun n => (s n).2, fun i j h => ?_⟩
  induction j, h using Nat.le_induction with
  | base => exact refl ..
  | succ j h ih => exact trans _ _ _ _ _ _ h ih (he j _ (s j).2)

private def radius (n : ℕ) : ℝ := (1/2)^n

private lemma seq (hf : SmoothTypeOn w p q f) (hd : ∀ x ∈ w, dbar f x = 0)
    (hq : 0 < q) :
    ∃ s : ℕ → E → Ext E,
      (∀ n, SmoothTypeOn (r.W (n+2)) p (q-1) (s n) ∧ EqOn (dbar (s n)) f (r.W (n+2))) ∧
      ∀ i j, i ≤ j → AnalyticOnNhd ℂ (s j - s i) (r.W i) ∧
        ∀ x ∈ r.W i, dist (s j x) (s i x) ≤ radius i - radius j := by
  have sol (n) := r.lift (n:=n) (hf.mono (r.sub _)) (fun x hx => hd x (r.sub _ hx)) hq
  refine relation_seq
    (fun n a => SmoothTypeOn (r.W (n+2)) p (q-1) a ∧ EqOn (dbar a) f (r.W (n+2)))
    (fun i j a b => AnalyticOnNhd ℂ (b-a) (r.W i) ∧
      ∀ x ∈ r.W i, dist (b x) (a x) ≤ radius i - radius j)
    (sol _) ?_ ?_ ?_
  · rintro n a ⟨ha,ea⟩
    obtain ⟨b,hb,eb⟩ := sol (n+1+2)
    have hsub : r.W (n+2) ⊆ r.W (n+1+2) := r.mono (by omega)
    have hd' (x) (hx : x ∈ r.W (n+2)) : dbar (b-a) x = 0 := by
      rw [dbar_sub (hb.diff (hsub hx)) (ha.diff hx), ea hx, eb (hsub hx), sub_self]
    have hε : 0 < radius n - radius (n+1) :=
      sub_pos.mpr (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self n))
    obtain ⟨c,hc,ec,han,e⟩ := r.approx_closed ((hb.mono hsub).sub ha) hd' (by omega) hε
    refine ⟨b-c, ⟨hb.sub (hc.mono (r.sub _)), fun x hx => ?_⟩, ?_, fun x hx => ?_⟩
    · rw [dbar_sub (hb.diff hx) (hc.diff (r.sub _ hx)), ec x (r.sub _ hx), sub_zero, eb hx]
    · rwa [sub_right_comm]
    · rw [dist_eq_norm, Pi.sub_apply, sub_right_comm]
      exact e x hx
  · intro n a
    rw [sub_self]
    exact ⟨fun _ _ => analyticAt_const, by simp⟩
  · rintro i j k a b c hij ⟨han,e⟩ ⟨han',e'⟩
    constructor
    · rw [← sub_add_sub_cancel c b a]
      exact (han'.mono (r.mono hij)).add han
    · intro x hx
      rw [← sub_add_sub_cancel _ (radius j), add_comm]
      exact (dist_triangle _ (b x) _).trans (add_le_add (e' x (r.mono hij hx)) (e x hx))

include r in
theorem solve (hf : SmoothTypeOn w p q f) (hd : ∀ x ∈ w, dbar f x = 0) (hq : 0 < q) :
    ∃ g, SmoothTypeOn w p (q-1) g ∧ EqOn (dbar g) f w := by
  obtain ⟨s,hs,e⟩ := r.seq hf hd hq
  let g := fun x => limUnder atTop (fun n => s n x)
  have lim (n) : TendstoUniformlyOn s g atTop (r.W n) := by
    suffices h : UniformCauchySeqOn s atTop (r.W n) from
      h.tendstoUniformlyOn_of_tendsto (fun _ hx => (h.cauchySeq hx).tendsto_limUnder)
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    have h0 : Tendsto radius atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      ((eventually_ge_atTop n).and (h0.eventually (gt_mem_nhds hε)))
    have aux (i j) (hi : N ≤ i) (hij : i ≤ j) (x) (hx : x ∈ r.W n) :
        dist (s j x) (s i x) < ε :=
      ((e i j hij).2 x (r.mono (hN i hi).1 hx)).trans_lt
        ((sub_le_self _ (by unfold radius; positivity)).trans_lt (hN i hi).2)
    refine ⟨N, fun i hi j hj x hx => ?_⟩
    rcases le_total j i with h|h
    · exact aux j i hj h x hx
    · exact (dist_comm ..).trans_lt (aux i j hi h x hx)
  have an (n) : AnalyticOnNhd ℂ (g - s n) (r.W n) := by
    have hc : TendstoUniformlyOn (fun _ : ℕ => s n) (s n) atTop (r.W n) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε; simp [hε]
    exact analyticOnNhd_of_limit ((lim n).sub hc).tendstoLocallyUniformlyOn
      ((eventually_ge_atTop n).mono fun i hi => (e n i hi).1.differentiableOn)
      (r.op _)
  have pt (x) (hx : x ∈ w) :
      ContDiffAt ℝ ∞ g x ∧ HasType (g x) p (q-1) ∧ dbar g x = f x := by
    obtain ⟨n,hx⟩ := mem_iUnion.mp (r.exhaust.symm.subset hx)
    have hx' : x ∈ r.W (n+2) := r.mono (by omega) hx
    have ha : ContDiffAt ℝ ∞ (g - s n) x := (an n x hx).contDiffAt.restrict_scalars ℝ
    refine ⟨by simpa using ha.add ((hs n).1.smooth hx'), ?_, ?_⟩
    · rw [← biproj_eq_self_iff]
      refine (isClosed_eq (biproj p (q-1)).continuous_of_finiteDimensional continuous_id).mem_of_tendsto
        ((lim n).tendsto_at hx) ?_
      exact (eventually_ge_atTop n).mono fun i hi =>
        ((hs i).1.type (r.mono (by omega) hx)).biproj_self
    · rw [← sub_add_cancel g (s n), dbar_add (ha.differentiableAt (by simp)) ((hs n).1.diff hx'),
        dbar_eq_zero (an n x hx).differentiableAt, zero_add]
      exact (hs n).2 hx'
  exact ⟨g, ⟨fun x hx => (pt x hx).1, fun x hx => (pt x hx).2.1⟩, fun x hx => (pt x hx).2.2⟩

end RungeExhaustion

open Form

variable {X : Type*} [TopologicalSpace X] [Plots X] [CManifold X]

variable (X) in
@[expose] def DolbeaultAcyclic : Prop :=
  ∀ ⦃p q : ℤ⦄ ⦃α : Form X⦄, α.HasType p q → dbar α = 0 → 0 < q →
    ∃ β : Form X, β.HasType p (q-1) ∧ dbar β = α

theorem dolbeaultAcyclic_of_runge {ι : Type*} [Fintype ι]
    (e : Chart X (ι → ℂ)) (he : e.source = univ) (r : RungeExhaustion e.target) :
    DolbeaultAcyclic X := by
  intro p q α ha hd hq
  have r' : RungeExhaustion (e.imageOpen ⊤ : Set (ι → ℂ)) := by rw [e.imageOpen_top]; exact r
  obtain ⟨g,hg,eq⟩ := r'.solve (ha.smoothType_chart e) (dbar_eval_chart hd e) hq
  simpa only [restr_refl] using solve_of_chart e le_rfl he.symm.subset hg eq

end OAI.NumberTheory.Transcendence.Analytic
