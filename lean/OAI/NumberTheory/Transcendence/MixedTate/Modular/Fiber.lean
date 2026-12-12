module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.SimplicityInputs
import OAI.NumberTheory.Transcendence.Shared.AnalyticSard
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Analysis.Analytic.Order

/-! # Compact analytic fiber argument

We prove FiberRelation. On a generic (residual) fiber the charts are smooth
curves, by analytic Sard. Compact reduction permits a Siegel dimension
argument: the bi-homogeneous monomials in the two projective quantities
are only linearly many in the bi-degree as sections on this curve, by
jets and Schwarz on finitely many small disks.

An analytic elimination argument (equivalently analytic minors) passes to the chosen family at base point zero,
without requiring smoothness of the whole special fiber.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

open Set Filter Topology Metric

namespace FiberCharts

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (C : FiberCharts E ι)

def fiber (t : E) (i : ι) :=
  {x ∈ ball (0 : E × ℂ) 1 | C.f i x - t ∈ C.periods}

def regular (t : E) :=
  ∀ i x, x ∈ C.fiber t i → Function.Surjective (fderiv ℂ (C.f i) x)

lemma residual_regular [FiniteDimensional ℂ E] [Countable ι] : ∀ᶠ t in residual E, C.regular t := by
  let := C.periods_discrete
  have : Countable C.periods := countable_of_Lindelof_of_discrete
  have h (i) (p : C.periods) := (AnalyticSard.meagre (𝕜 := ℂ) (C.f i)).preimage_of_isOpenMap
    (continuous_add_const (p:E)) (isOpenMap_add_right p.val)
  refine mem_of_superset (isMeagre_iUnion (fun i => isMeagre_iUnion (h i))) ?_
  intro t ht i x hx
  by_contra he
  exact ht (mem_iUnion₂.mpr ⟨i, ⟨_,hx.2⟩, x, ⟨C.analytic_f _ _ hx.1,he⟩,
    (add_sub_cancel _ _).symm⟩)

def weight (i) x := ‖C.u i x‖ * ‖C.v i x‖

lemma weight_pos (i) {x} (hx : x ∈ ball (0 : E × ℂ) 1) : 0 < C.weight i x :=
  mul_pos (norm_pos_iff.mpr (C.u_ne_zero i x hx)) (norm_pos_iff.mpr (C.v_ne_zero i x hx))

lemma weight_cont (i) {x} (hx : x ∈ ball (0 : E × ℂ) 1) :
    ContinuousAt (C.weight i) x :=
  (C.analytic_u i x hx).continuousAt.norm.mul (C.analytic_v i x hx).continuousAt.norm

structure Disk (t : E) where
  i : ι
  c : ℂ
  r : ℝ
  rpos : 0 < r
  p : ℂ → E × ℂ
  mem : MapsTo p (ball c r) (C.fiber t i)
  analytic : AnalyticOnNhd ℂ p (ball c r)
  distort : ∀ z ∈ ball c r, ∀ w ∈ ball c r, C.weight i (p z) ≤ 2 * C.weight i (p w)

def inside {t} (d : C.Disk t) (i : ι) : Set (E × ℂ) :=
  {x | d.i = i ∧ x ∈ d.p '' ball d.c (d.r/4)}

section Cover

variable [FiniteDimensional ℂ E]

lemma exists_disk {t} (ht : C.regular t) (i) {x} (hx : x ∈ C.fiber t i) :
    ∃ d : C.Disk t, C.inside d i ∈ 𝓝[C.fiber t i] x := by
  obtain ⟨e,hxe,e₁,_,hi⟩ := AnalyticSard.chart ℂ
    (C.analytic_f i x hx.1) (ht i x hx) (by simp)
  let c := (e x).2
  let q (z : ℂ) := ((e x).1,z)
  have hq : AnalyticAt ℂ q c := analyticAt_const.prod analyticAt_id
  let p := e.symm ∘ q
  have hp : AnalyticAt ℂ p c := (show AnalyticAt ℂ e.symm (q c) from hi).comp hq
  have pc : p c = x := e.left_inv hxe
  have pt : Tendsto p (𝓝 c) (𝓝 x) := by
    have m := hp.continuousAt
    rwa [ContinuousAt,pc] at m
  let w := C.weight i x
  have hw : 0 < w := C.weight_pos i hx.1
  have eve : ∀ᶠ z in 𝓝 c, p z ∈ C.fiber t i ∧ AnalyticAt ℂ p z ∧
      C.weight i (p z) ∈ Ioo (2*w/3) (4*w/3) := by
    have wt : Tendsto (fun z => C.weight i (p z)) (𝓝 c) (𝓝 w) :=
      (C.weight_cont i hx.1).tendsto.comp pt
    filter_upwards [pt (isOpen_ball.mem_nhds hx.1), hp.eventually_analyticAt,
      hq.continuousAt (e.open_target.mem_nhds (e.map_source hxe)),
      wt (Ioo_mem_nhds (show 2*w/3 < w by linarith) (show w < 4*w/3 by linarith))]
      with z hball ha hz hw'
    refine ⟨⟨hball,?_⟩,ha,hw'⟩
    show C.f i (e.symm (q z)) - t ∈ C.periods
    rw [← e₁,e.right_inv hz]
    change (e x).1 - t ∈ C.periods
    rw [e₁]
    exact hx.2
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp eve
  refine ⟨⟨i,c,r,hr,p, fun _ hz => (h hz).1, fun _ hz => (h hz).2.1, fun z hz y hy => ?_⟩, ?_⟩
  · linarith [(h hz).2.2.2, (h hy).2.2.1]
  have localEq : ∀ᶠ y in 𝓝[C.fiber t i] x, C.f i y = C.f i x := by
    let := C.periods_discrete
    have hh : ({C.f i x - t} : Set E) ∈ 𝓝[(C.periods : Set E)] (C.f i x - t) := by
      have hd : IsDiscrete (C.periods : Set E) :=
        isDiscrete_iff_discreteTopology.mpr C.periods_discrete
      rw [hd.nhdsWithin _ hx.2]
      exact mem_pure.mpr rfl
    have htend : ContinuousWithinAt (fun y => C.f i y - t) (C.fiber t i) x :=
      ((C.analytic_f i x hx.1).continuousAt.sub continuousAt_const).continuousWithinAt
    filter_upwards [(htend.tendsto_nhdsWithin (fun y hy => hy.2)) hh]
      with y hy
    exact sub_left_inj.mp hy
  filter_upwards [localEq, mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hxe),
    mem_nhdsWithin_of_mem_nhds ((e.continuousAt hxe).snd
      (ball_mem_nhds c (show 0 < r/4 by positivity)))] with y he hye hy
  refine ⟨rfl,_,hy, ?_⟩
  have qe : q (e y).2 = e y :=
    Prod.ext (show (e x).1 = (e y).1 by rw [e₁,e₁,he]) rfl
  exact (congrArg e.symm qe).trans (e.left_inv hye)

lemma disk_subcover {t} (ht : C.regular t) (i) {r : ℝ} (hr : r < 1) :
    ∃ D : Finset (C.Disk t), ∀ y ∈ C.fiber t i, y ∈ closedBall 0 r →
      ∃ d ∈ D, y ∈ C.inside d i := by
  let K := closedBall (0 : E × ℂ) r ∩ {x | C.f i x - t ∈ C.periods}
  have sub := closedBall_subset_ball (x := (0 : E × ℂ)) hr
  have c : ContinuousOn (fun x => C.f i x - t) (closedBall 0 r) :=
    ((C.analytic_f i).continuousOn.mono sub).sub continuousOn_const
  have kc : IsCompact K := (isCompact_closedBall ..).of_isClosed_subset
    (c.preimage_isClosed_of_isClosed isClosed_closedBall C.periods_closed) inter_subset_left
  let U (d : C.Disk t) := interior ((C.fiber t i)ᶜ ∪ C.inside d i)
  have cover : K ⊆ ⋃ d, U d := by
    rintro x ⟨hx,hx'⟩
    obtain ⟨d,hd⟩ := C.exists_disk ht i ⟨sub hx,hx'⟩
    obtain ⟨s,hs,h⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hd
    refine mem_iUnion.mpr ⟨d, mem_interior_iff_mem_nhds.mpr (mem_of_superset hs ?_)⟩
    exact fun y hy => or_iff_not_imp_left.mpr fun hy' => h ⟨hy,not_not.mp hy'⟩
  obtain ⟨D,hD⟩ := kc.elim_finite_subcover U (fun _ => isOpen_interior) cover
  refine ⟨D, fun y hy hy' => ?_⟩
  obtain ⟨d,hd,he⟩ := mem_iUnion₂.mp (hD ⟨hy',hy.2⟩)
  exact ⟨d,hd, (interior_subset he).resolve_left (not_not.mpr hy)⟩

lemma disk_cover {t} (ht : C.regular t) :
    ∃ D : Finset (C.Disk t), ∀ i x, x ∈ C.fiber t i →
      ∃ d ∈ D, ∃ z ∈ ball d.c (d.r/4), ∃ a b : ℂ,
        C.u i x = a • C.u d.i (d.p z) ∧ C.v i x = b • C.v d.i (d.p z) := by
  classical
  obtain ⟨s,r,hr,h⟩ := C.reduces
  choose D hD using fun i => C.disk_subcover ht i hr
  refine ⟨s.biUnion D, fun i x hx => ?_⟩
  obtain ⟨j,hj,y,hy,he,⟨a,ha⟩,b,hb⟩ := h i x hx.1
  have hmem : y ∈ C.fiber t j :=
    ⟨closedBall_subset_ball hr hy,
      by simpa using C.periods.sub_mem hx.2 he⟩
  obtain ⟨d,hd,rfl,z,hz,rfl⟩ := hD j y hmem hy
  exact ⟨d,Finset.mem_biUnion.mpr ⟨_,hj,hd⟩,z,hz,a,b,ha,hb⟩

end Cover

abbrev Ix (n : ℕ) := Fin (n+1) × Fin (n+1)

def mon {n : ℕ} (j : Fin (n+1)) (u : ℂ × ℂ) :=
  u.1^j.val * u.2^(n-j.val)

def ev {n : ℕ} (a : Ix n → ℂ) (u v : ℂ × ℂ) :=
  ∑ k : Ix n, a k * (mon k.1 u * mon k.2 v)

lemma mon_smul {n} (j : Fin (n+1)) (b : ℂ) (u : ℂ × ℂ) :
    mon j (b • u) = b^n * mon j u := by
  unfold mon
  rw [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_eq_mul,mul_pow,mul_pow,
      mul_mul_mul_comm,← pow_add,Nat.add_sub_cancel' (by omega : j.val ≤ n)]

lemma ev_smul {n} (a : Ix n → ℂ) (b c : ℂ) (u v) :
    ev a (b • u) (c • v) = (b*c)^n * ev a u v := by
  unfold ev
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [mon_smul, mon_smul]; ring

lemma ev_bound {n} (a : Ix n → ℂ) (u v) :
    ‖ev a u v‖ ≤ (∑ k, ‖a k‖) * (‖u‖ * ‖v‖)^n := by
  have h (j : Fin (n+1)) (w) : ‖mon j w‖ ≤ ‖w‖^n := by
    rw [mon,norm_mul,norm_pow,norm_pow]
    calc
      _ ≤ ‖w‖^j.val * ‖w‖^(n-j.val) :=
        mul_le_mul_of_nonneg (pow_le_pow_left₀ (norm_nonneg _) (le_max_left ..) _)
          (pow_le_pow_left₀ (norm_nonneg _) (le_max_right ..) _) (by positivity) (by positivity)
      _ = _ := by rw [← pow_add,Nat.add_sub_cancel' (by omega : j.val ≤ n)]
  rw [Finset.sum_mul, ev]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul,norm_mul,mul_pow]
  gcongr <;> apply h

lemma analytic_mon {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n} (j : Fin (n+1)) {u : X → ℂ × ℂ} {x}
    (h : AnalyticAt ℂ u x) : AnalyticAt ℂ (fun y => mon j (u y)) x :=
  ((((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp h).pow _).mul
    ((((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp h).pow _)

namespace Disk

variable {C} {t} (d : C.Disk t) {n : ℕ}

def sectionFn (a : Ix n → ℂ) (z : ℂ) := ev a (C.u d.i (d.p z)) (C.v d.i (d.p z))

lemma analytic_section (a : Ix n → ℂ) :
    AnalyticOnNhd ℂ (d.sectionFn a) (ball d.c d.r) := by
  intro z hz
  unfold sectionFn ev
  exact Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul
    ((analytic_mon _ ((C.analytic_u _ _ (d.mem hz).1).comp (d.analytic _ hz))).mul
     (analytic_mon _ ((C.analytic_v _ _ (d.mem hz).1).comp (d.analytic _ hz))))

def jet (m : ℕ) : (Ix n → ℂ) →ₗ[ℂ] ℂ where
  toFun a := iteratedDeriv m (d.sectionFn a) d.c
  map_add' a b := by
    have e : d.sectionFn (a+b) = d.sectionFn a + d.sectionFn b := by
      ext; simp [sectionFn, ev, add_mul, Finset.sum_add_distrib]
    rw [e]
    exact iteratedDeriv_add
      (d.analytic_section _ _ (mem_ball_self d.rpos)).contDiffAt
      (d.analytic_section _ _ (mem_ball_self d.rpos)).contDiffAt
  map_smul' b a := by
    have e : d.sectionFn (b • a) = (fun z => b * d.sectionFn a z) := by
      ext; simp [sectionFn,ev,mul_assoc,Finset.mul_sum]
    rw [e]
    exact iteratedDeriv_const_mul b
      (d.analytic_section _ _ (mem_ball_self d.rpos)).contDiffAt

open Asymptotics

lemma contract {a : Ix n → ℂ} (jet : ∀ k ≤ n, d.jet k a = 0)
    {M : ℝ} (hM : 0 ≤ M)
    (bound : ∀ z ∈ ball d.c d.r, ‖d.sectionFn a z‖ ≤ M * C.weight d.i (d.p z)^n)
    {z} (hz : z ∈ ball d.c (d.r/4)) :
    ‖d.sectionFn a z‖ ≤ (M/2) * C.weight d.i (d.p z)^n := by
  have hz' : z ∈ ball d.c d.r := ball_subset_ball (by linarith [d.rpos]) hz
  have hc := d.analytic_section a _ (mem_ball_self d.rpos)
  have hv : ↑(n+1) ≤ analyticOrderAt (d.sectionFn a) d.c :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hc).mpr (fun k hk => jet k (by omega))
  obtain ⟨g,hg,e⟩ := (natCast_le_analyticOrderAt hc).mp hv
  have e0 : d.sectionFn a d.c = 0 := by rw [e.self_of_nhds]; simp
  have o : (fun w => (w-d.c) * g w) =o[𝓝 d.c] (fun _ => (1:ℂ)) :=
    (isLittleO_one_iff _).mpr (by
      simpa using! ((continuousAt_id.sub continuousAt_const).mul hg.continuousAt :
        ContinuousAt (fun w => (w-d.c) * g w) d.c).tendsto)
  let W := C.weight d.i (d.p z)
  have w0 : 0 ≤ W := (C.weight_pos _ (d.mem hz').1).le
  have o' : (fun w => d.sectionFn a w - d.sectionFn a d.c) =o[𝓝 d.c] (fun w => (w-d.c)^n) := by
    refine ((isBigO_refl (fun w => (w-d.c)^n) _).mul_isLittleO o).congr' ?_
      (.of_forall fun _ => mul_one _)
    filter_upwards [e] with w ew
    rw [e0, ew, pow_succ, smul_eq_mul, sub_zero, mul_assoc]
  have b : MapsTo (d.sectionFn a) (ball d.c d.r)
      (closedBall (d.sectionFn a d.c) (M * (2*W)^n)) := by
    intro w hw
    rw [mem_closedBall,e0,dist_zero_right]
    exact (bound w hw).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (C.weight_pos _ (d.mem hw).1).le (d.distort _ hw _ hz') n) hM)
  have h := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n := n)
    (d.analytic_section a).differentiableOn b (by simpa using o'.norm_right) hz'
  rw [e0, dist_zero_right, dist_eq_norm] at h
  apply h.trans
  calc
    _ ≤ M * (2*W)^n * (1/2)^(n+1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (div_nonneg (norm_nonneg _) d.rpos.le)
      rw [div_le_iff₀ d.rpos]
      rw [mem_ball_iff_norm] at hz
      linarith [d.rpos]
    _ = (M/2)*W^n := by
      rw [pow_succ, ← mul_assoc, mul_assoc M, ← mul_pow, show 2*W*(1/2)=W by ring]; ring

end Disk

lemma relation_regular [FiniteDimensional ℂ E] {t} (ht : C.regular t) :
    ∃ n, ∃ a : Ix n → ℂ, a ≠ 0 ∧
      ∀ i x, x ∈ C.fiber t i → ev a (C.u i x) (C.v i x) = 0 := by
  obtain ⟨D,hD⟩ := C.disk_cover ht
  let n := D.card
  let L : (Ix n → ℂ) →ₗ[ℂ] (D × Fin (n+1) → ℂ) :=
    LinearMap.pi fun p => p.1.val.jet p.2
  have hi : ¬Function.Injective L := by
    intro h
    have e := L.finrank_le_finrank_of_injective h
    simp [Module.finrank_fintype_fun_eq_card, Ix,n, Nat.succ_mul] at e
  rw [← LinearMap.ker_eq_bot, ← ne_eq, Submodule.ne_bot_iff] at hi
  obtain ⟨a,ha,ha0⟩ := hi
  refine ⟨n,a,ha0,?_⟩
  let M := ∑ k, ‖a k‖
  have h (m : ℕ) (i) (x) (hx : x ∈ C.fiber t i) :
      ‖ev a (C.u i x) (C.v i x)‖ ≤ (M * (1/2)^m) * C.weight i x^n := by
    induction m generalizing i x with
    | zero => simpa only [pow_zero,mul_one,M,weight] using ev_bound a (C.u i x) (C.v i x)
    | succ m ih =>
      obtain ⟨d,hd,z,hz,b,c,hu,hv⟩ := hD i x hx
      have jet (k) (hk : k ≤ n) : d.jet k a = 0 :=
        congr_fun (LinearMap.mem_ker.mp ha) (⟨d,hd⟩, ⟨k,by omega⟩)
      have v := d.contract jet (M := M * (1/2)^m) (by unfold M; positivity)
        (fun _ hw => ih _ _ (d.mem hw)) hz
      have hw : C.weight i x = ‖b*c‖ * C.weight d.i (d.p z) := by
        unfold weight
        rw [hu,hv,norm_smul,norm_smul,norm_mul,mul_mul_mul_comm]
      rw [hu,hv,ev_smul,norm_mul,norm_pow,hw,mul_pow,pow_succ]
      exact (mul_le_mul_of_nonneg_left v (by positivity)).trans (le_of_eq (by ring))
  intro i x hx
  have lim : Tendsto (fun m : ℕ => M * (1/2)^m * C.weight i x^n) atTop (𝓝 0) := by
    have p : Tendsto (fun m : ℕ => (1/2:ℝ)^m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using (p.const_mul M).mul_const (C.weight i x^n)
  exact norm_le_zero_iff.mp (ge_of_tendsto' lim (fun m => h m i x hx))

section Specialization

variable {U : Set E}

lemma residual_ne_zero (ho : IsOpen U) (hc : IsPreconnected U)
    {g : E → ℂ} (hg : AnalyticOnNhd ℂ g U)
    (h0 : (0:E) ∈ U) (hne : g 0 ≠ 0) :
    ∀ᶠ t in residual E, t ∈ U → g t ≠ 0 := by
  let s := {t ∈ U | g t = 0}
  have z (t) (ht : t ∈ U) (he : t ∈ closure s) : g t = 0 := by
    by_contra hn
    obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp he _ ((hg t ht).continuousAt.eventually_ne hn)
    exact hy hy'.2
  have hs : IsNowhereDense s := by
    rw [isNowhereDense_iff_forall_notMem_nhds]
    intro t ht he
    have htz : g =ᶠ[𝓝 t] 0 := by
      filter_upwards [ho.mem_nhds ht.1, he] with y using z y
    exact hne (hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc ht.1 htz h0)
  exact mem_of_superset hs.isMeagre (fun t ht hU h => ht ⟨hU,h⟩)

variable {α X : Type}

def Separates (s : Finset α) (g : X → α → ℂ) : Prop :=
  ∀ a : α → ℂ, (∀ x, ∑ i ∈ s, a i * g x i = 0) → ∀ i ∈ s, a i = 0

lemma residual_separates (ho : IsOpen U) (hc : IsPreconnected U) (h0 : (0:E) ∈ U)
    (s : Finset α) (g : E → X → α → ℂ)
    (hg : ∀ x i, AnalyticOnNhd ℂ (fun t => g t x i) U) (hs : Separates s (g 0)) :
    ∀ᶠ t in residual E, t ∈ U → Separates s (g t) := by
  classical
  induction s using Finset.induction_on generalizing g with
  | empty => exact .of_forall fun _ _ _ _ _ hi => (Finset.notMem_empty _ hi).elim
  | @insert i s hi ih =>
    obtain ⟨y,hy⟩ : ∃ y, g 0 y i ≠ 0 := by
      by_contra! h
      simpa using hs (fun j => if i=j then 1 else 0) (by intro; simp [h]) i (by simp)
    let f (t : E) x j := g t x j * g t y i - g t y j * g t x i
    have hsf : Separates s (f 0) := by
      intro a ha
      let c := -(∑ j ∈ s, a j * g 0 y j)
      let b j := if j=i then c else a j * g 0 y i
      have be (j) (hj : j ∈ s) : b j = a j * g 0 y i := ite_eq_right (fun e : j = i => hi (e ▸ hj))
      have hb (x) : ∑ j ∈ insert i s, b j * g 0 x j = 0 := by
        rw [Finset.sum_insert hi, show b i = c from ite_eq_left rfl]
        dsimp only [c]
        rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← ha x]
        exact Finset.sum_congr rfl (fun j hj => by rw [be j hj]; unfold f; ring)
      intro j hj
      have := hs b hb j (Finset.mem_insert_of_mem hj)
      rwa [be j hj, mul_eq_zero, or_iff_left hy] at this
    have him := ih f (fun x j => ((hg _ _).mul (hg _ _)).sub ((hg _ _).mul (hg _ _))) hsf
    filter_upwards [him,residual_ne_zero ho hc (hg y i) h0 hy] with t ht hty htU
    intro a ha
    have hf (x) : ∑ j ∈ s, a j * f t x j = 0 := by
      have fi : f t x i = 0 := sub_eq_zero.mpr (mul_comm ..)
      suffices (∑ j ∈ insert i s, a j * f t x j) = 0 by
        rwa [Finset.sum_insert hi, fi, mul_zero, zero_add] at this
      simp_rw [f,mul_sub, ← mul_assoc]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ha,ha]
      simp
    have hv := ht htU a hf
    have e := ha y
    rw [Finset.sum_insert hi, Finset.sum_eq_zero (fun j hj => by rw [hv j hj,zero_mul]),
        add_zero, mul_eq_zero, or_iff_left (hty htU)] at e
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact e
    · exact hv j hj

end Specialization

lemma relation_family [FiniteDimensional ℂ E] [Countable ι] (i : ι)
    (p : E × ℂ → E × ℂ) (hp0 : p 0 = 0) (hp : AnalyticAt ℂ p 0)
    (he : ∀ᶠ t in 𝓝 0, C.f i (p t) = t.1) :
    ∃ n, ∃ a : Ix n → ℂ, a ≠ 0 ∧ ∀ᶠ z : ℂ in 𝓝 0,
      ev a (C.u i (p (0,z))) (C.v i (p (0,z))) = 0 := by
  have h : ∀ᶠ x in 𝓝 0, p x ∈ C.fiber x.1 i ∧ AnalyticAt ℂ p x := by
    filter_upwards [hp.continuousAt (isOpen_ball.mem_nhds
      (show p 0 ∈ ball 0 1 by rw [hp0]; exact mem_ball_self one_pos)),
      he,hp.eventually_analyticAt] with x hx e ha
    exact ⟨⟨hx,by rw [e,sub_self]; exact C.periods.zero_mem⟩,ha⟩
  obtain ⟨r,hr,h'⟩ := Metric.mem_nhds_iff.mp h
  rw [show (0:E × ℂ) = (0,0) from rfl, ← ball_prod_same] at h'
  let U := ball (0:E) r
  let Z := ball (0:ℂ) r
  let g n t (z : Z) (k : Ix n) :=
    mon k.1 (C.u i (p (t,z))) * mon k.2 (C.v i (p (t,z)))
  have h0 : (0:E) ∈ U := mem_ball_self hr
  have hg n z k : AnalyticOnNhd ℂ (fun t => g n t z k) U := by
    intro t ht
    obtain ⟨mem,ha⟩ := h' (show (t,z.val) ∈ _ from ⟨ht,z.property⟩)
    let v (t : E) := (t,z.val)
    change AnalyticAt ℂ p (v t) at ha
    exact (((analytic_mon k.1 (C.analytic_u i _ mem.1)).mul
      (analytic_mon k.2 (C.analytic_v i _ mem.1))).comp ha).comp (f := v)
      (analyticAt_id.prod analyticAt_const)
  obtain ⟨n,hn⟩ : ∃ n, ¬Separates Finset.univ (g n 0) := by
    by_contra! hs
    have eve : ∀ᶠ t in residual E, ∀ n, t ∈ U → Separates Finset.univ (g n t) :=
      eventually_countable_forall.mpr (fun n =>
        residual_separates isOpen_ball ((convex_ball ..).isPreconnected) h0 _ _
          (hg n) (hs n))
    obtain ⟨t,ht,hr',hs'⟩ := (dense_of_mem_residual (C.residual_regular.and eve)).inter_open_nonempty
      U isOpen_ball ⟨_,h0⟩
    obtain ⟨n,a,ha,hv⟩ := C.relation_regular hr'
    exact ha (funext fun k => hs' n ht a (fun z => hv i _ (h' ⟨ht,z.property⟩).1)
      k (Finset.mem_univ _))
  unfold Separates at hn
  push Not at hn
  obtain ⟨a,ha,k,_,hk⟩ := hn
  refine ⟨n,a,fun e => hk (congr_fun e k),?_⟩
  filter_upwards [ball_mem_nhds _ hr] with z hz
  exact ha ⟨z,hz⟩

lemma dehomogenize {n} {a : Ix n → ℂ} {u v : ℂ × ℂ}
    (hu : u.2 ≠ 0) (hv : v.2 ≠ 0) (h : ev a u v = 0) :
    (∑ j : Fin (n+1), ∑ k : Fin (n+1), a (j,k) * (u.1/u.2)^j.val * (v.1/v.2)^k.val) = 0 := by
  have hz : ev a (u.2⁻¹ • u) (v.2⁻¹ • v) = 0 := by rw [ev_smul,h,mul_zero]
  simpa [ev, Fintype.sum_prod_type, mon, hu,hv, div_eq_inv_mul,mul_assoc] using hz

end FiberCharts

public theorem FiberRelation.assemblyStep : FiberRelation := by
  intro E ι _ _ _ _ C i p h0 hp he hu hv
  obtain ⟨n,a,ha,hz⟩ := C.relation_family i p h0 hp he
  refine ⟨n+1, fun j k => a (j,k), ?_, ?_⟩
  · exact fun e => ha (funext fun k => congr_fun (congr_fun e k.1) k.2)
  · have lim : Tendsto (fun z : ℂ => p (0,z)) (𝓝 0) (𝓝 0) := by
      rw [← h0]
      exact hp.continuousAt.tendsto.comp ((continuous_const.prodMk continuous_id).tendsto 0)
    have hm := mem_ball_self (x := (0 : E × ℂ)) one_pos
    filter_upwards [hz,
      lim.eventually ((C.analytic_u i 0 hm).continuousAt.snd.eventually_ne hu),
      lim.eventually ((C.analytic_v i 0 hm).continuousAt.snd.eventually_ne hv)]
      with z h hu hv
    exact FiberCharts.dehomogenize hu hv h

end OAI.NumberTheory.Transcendence.MixedTate.Modular
