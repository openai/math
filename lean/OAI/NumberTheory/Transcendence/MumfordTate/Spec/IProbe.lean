module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Complex.OpenMapping

@[expose] public section
noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec.Patch

abbrev E (n : ℕ) := Fin n → ℂ

structure Chart (m n : ℕ) where
  toFun : E m → E n
  zero : toFun 0 = 0
  analytic : AnalyticAt ℂ toFun 0

variable {m n k : ℕ} {S : Type*} {U : Ultrafilter S}

instance : CoeFun (Chart m n) fun _ => E m → E n := ⟨Chart.toFun⟩
attribute [simp] Chart.zero

namespace Chart

def id (n : ℕ) : Chart n n := ⟨_root_.id, rfl, analyticAt_id⟩

@[simp] theorem id_apply (z : E n) : id n z = z := rfl

def comp (φ : Chart m n) (ψ : Chart k m) : Chart k n :=
  ⟨_, by simp, φ.analytic.comp_of_eq ψ.analytic ψ.zero⟩

@[simp] theorem comp_apply (φ : Chart m n) (ψ : Chart k m) (z : E k) :
    φ.comp ψ z = φ (ψ z) := rfl

theorem tendsto (φ : Chart m n) : Tendsto φ (𝓝 0) (𝓝 0) :=
  φ.zero ▸ φ.analytic.continuousAt.tendsto

end Chart

structure Probe (U : Ultrafilter S) (n : ℕ) where
  toFun : S → E n
  tendsto : Tendsto toFun U (𝓝 0)

instance : CoeFun (Probe U n) fun _ => S → E n := ⟨Probe.toFun⟩

theorem Probe.tendsto_coord (x : Probe U n) (i : Fin n) :
    Tendsto (fun s => x s i) U (𝓝 0) :=
  tendsto_pi_nhds.mp x.tendsto i

def Probe.map (φ : Chart m n) (y : Probe U m) : Probe U n :=
  ⟨_, φ.tendsto.comp y.tendsto⟩

@[simp] theorem Probe.map_apply (φ : Chart m n) (y : Probe U m) (s) :
    y.map φ s = φ (y s) := rfl

def Probe.Min (x : Probe U n) : Prop :=
  ∀ ⦃m⦄ (y : Probe U m) (φ : Chart m n), (∀ᶠ s in U, φ (y s) = x s) → n ≤ m

variable {x : Probe U n} {y : Probe U m} {z : Probe U k} {φ : Chart m n} {ψ : Chart k m}

lemma refinement_comp (h : ∀ᶠ s in U, φ (y s) = x s) (h' : ∀ᶠ s in U, ψ (z s) = y s) :
    ∀ᶠ s in U, φ.comp ψ (z s) = x s := by
  filter_upwards [h,h'] with s hs ht
  rw [Chart.comp_apply, ht, hs]

theorem Probe.Min.pull (h : x.Min) {a : Probe U n} {f : Chart n n}
    (he : ∀ᶠ s in U, f (a s) = x s) : a.Min :=
  fun _ _ _ e => h _ _ (refinement_comp he e)

/-- Locally open along the probe. -/
structure Dom (x : Probe U n) (φ : Chart m n) (y : Probe U m) : Prop where
  eq : ∀ᶠ s in U, φ (y s) = x s
  maps : ∀ᶠ s in U, 𝓝 (x s) ≤ map φ (𝓝 (y s))

theorem Dom.trans (h : Dom x φ y) (h' : Dom y ψ z) : Dom x (φ.comp ψ) z where
  eq := refinement_comp h.eq h'.eq
  maps := by
    filter_upwards [h.maps,h'.maps] with s hs ht
    exact hs.trans ((map_mono ht).trans (le_of_eq map_map))

theorem Dom.id (x : Probe U n) : Dom x (Chart.id n) x :=
  ⟨.of_forall fun _ => rfl, .of_forall fun _ => map_id.ge⟩

theorem Probe.Min.dom (h : x.Min) {a : Probe U n} {f : Chart n n} (ha : Dom x f a) :
    a.Min := h.pull ha.eq

theorem Probe.exists_min (x : Probe U n) :
    ∃ m ≤ n, ∃ y : Probe U m, ∃ φ : Chart m n, (∀ᶠ s in U, φ (y s) = x s) ∧
      y.Min ∧ (m = n → Dom x φ y) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hx : x.Min
    · exact ⟨_, le_rfl, x, _, (Dom.id x).eq, hx, fun _ => Dom.id x⟩
    unfold Probe.Min at hx
    push Not at hx
    obtain ⟨m,y,φ,he,hm⟩ := hx
    obtain ⟨k,hk,z,ψ,he',hz,-⟩ := ih m hm y
    exact ⟨k, hk.trans hm.le, z, φ.comp ψ, refinement_comp he he', hz, by omega⟩

lemma analytic_coord (i : Fin n) (a : E n) : AnalyticAt ℂ (fun z => z i) a :=
  (ContinuousLinearMap.proj i : E n →L[ℂ] ℂ).analyticAt a

/-! Splitting off a coordinate. -/

def split (i : Fin (n+1)) : E (n+1) ≃L[ℂ] E n × ℂ :=
  LinearEquiv.toContinuousLinearEquiv {
    toEquiv := (Fin.insertNthEquiv (fun _ => ℂ) i).symm.trans (Equiv.prodComm ..)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

@[simp] lemma split_snd (i) (z : E (n+1)) : (split i z).2 = z i := rfl

def dropChart (i : Fin (n+1)) : Chart (n+1) n :=
  ⟨fun z => (split i z).1, by simp,
    analyticAt_fst.comp ((split i).analyticAt _)⟩

lemma split_fst (i) (z : E (n+1)) : (split i z).1 = dropChart i z := rfl

@[simp] lemma dropChart_apply (i) (z : E (n+1)) (j) :
    dropChart i z j = z (i.succAbove j) := rfl

@[simp] lemma drop_split_symm (i) (p : E n × ℂ) :
    dropChart i ((split i).symm p) = p.1 :=
  congrArg Prod.fst ((split i).apply_symm_apply p)

@[simp] lemma split_symm_apply (i) (p : E n × ℂ) :
    (split i).symm p i = p.2 :=
  congrArg Prod.snd ((split i).apply_symm_apply p)

@[simp] lemma split_join (i) (z : E (n+1)) : (split i).symm (dropChart i z, z i) = z :=
  (split i).symm_apply_apply z

lemma eq_of_drop {i} {z z' : E (n+1)} (h : dropChart i z = dropChart i z') (h' : z i = z' i) :
    z = z' :=
  (split i).injective (Prod.ext h h')

def embedChart (i : Fin (n+1)) : Chart n (n+1) :=
  ⟨fun z => (split i).symm (z,0), map_zero (split i).symm,
    ((split i).symm.analyticAt _).comp (analyticAt_id.prod analyticAt_const)⟩

lemma embedChart_apply (i) (z : E n) : embedChart i z = (split i).symm (z,0) := rfl

theorem Probe.Min.nonzero (h : x.Min) (i : Fin n) : ∀ᶠ s in U, x s i ≠ 0 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    by_contra! hfreq
    have := h (x.map (dropChart i)) (embedChart i) (by
      filter_upwards [hfreq] with s hs
      rw [embedChart_apply, Probe.map_apply, ← hs, split_join])
    omega

/-! Lifting base refinements. Here the vertical coordinate is `0`. -/

abbrev base {n : ℕ} : Chart (n+1) n := dropChart 0

def lift (φ : Chart m n) : Chart (m+1) (n+1) :=
  ⟨fun z => (split 0).symm (φ (base z), z 0), by rw [Chart.zero, Chart.zero]; exact map_zero _,
    ((split 0).symm.analyticAt _).comp ((φ.comp base).analytic.prod (analytic_coord _ _))⟩

@[simp] lemma base_lift (φ : Chart m n) (z) : base (lift φ z) = φ (base z) :=
  drop_split_symm ..

@[simp] lemma vert_lift (φ : Chart m n) (z) : lift φ z 0 = z 0 :=
  split_symm_apply ..

variable {p : Probe U (n+1)}

def Probe.weave (p : Probe U (n+1)) (y : Probe U m) : Probe U (m+1) :=
  ⟨fun s => (split 0).symm (y s, p s 0), by
    rw [← map_zero (split (n:=m) 0).symm]
    exact ((split 0).symm.continuous.tendsto _).comp (y.tendsto.prodMk_nhds (p.tendsto_coord 0))⟩

lemma lift_eq (h : ∀ᶠ s in U, φ (y s) = p.map base s) :
    ∀ᶠ s in U, lift φ (p.weave y s) = p s := by
  filter_upwards [h] with s hs
  apply eq_of_drop (i:=0)
  · rw [base_lift]
    refine Eq.trans ?_ hs
    exact congrArg φ (drop_split_symm ..)
  · rw [vert_lift]
    exact split_symm_apply ..

theorem Probe.Min.base_min (hp : p.Min) : (p.map base).Min :=
  fun _ _ _ h => Nat.le_of_succ_le_succ (hp _ _ (lift_eq h))

theorem Dom.lifted (h : Dom (p.map base) φ y) : Dom p (lift φ) (p.weave y) where
  eq := lift_eq h.eq
  maps := by
    filter_upwards [h.maps] with s hs
    change _ ≤ map ((split 0).symm ∘ (Prod.map φ _root_.id ∘ split 0))
      (𝓝 ((split 0).symm (y s, p s 0)))
    rw [← map_map, ← map_map, ContinuousLinearEquiv.map_nhds_eq,
      ContinuousLinearEquiv.apply_symm_apply]
    have H : 𝓝 (base (p s), p s 0) ≤ map (Prod.map φ _root_.id) (𝓝 (y s, p s 0)) := by
      rw [nhds_prod_eq, nhds_prod_eq]
      exact (prod_mono hs map_id.ge).trans_eq prod_map_map_eq
    apply le_trans _ (map_mono H)
    rw [ContinuousLinearEquiv.map_nhds_eq, split_join]

/-! Triangular substitutions. -/

open Function

lemma tendsto_update {α : Type*} {l : Filter α} {f : α → E n} {g : α → ℂ} {a : E n} {b : ℂ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (i : Fin n) :
    Tendsto (fun t => update (f t) i (g t)) l (𝓝 (update a i b)) := by
  rw [tendsto_pi_nhds]
  intro j
  by_cases e : j = i
  · simpa [e] using hg
  · simpa [e] using tendsto_pi_nhds.mp hf j

theorem triangle {i : Fin n} {a b : E n → ℂ}
    (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0) (hb0 : b 0 = 0)
    (hai : ∀ z c, a (update z i c) = a z) (hbi : ∀ z c, b (update z i c) = b z)
    (hne : ∀ᶠ s in U, a (x s) ≠ 0)
    (ht : Tendsto (fun s => (x s i - b (x s)) / a (x s)) U (𝓝 0)) :
    ∃ y : Probe U n, ∃ ψ : Chart n n, Dom x ψ y ∧
      (∀ z, ψ z i = a z * z i + b z) ∧ (∀ z j, j ≠ i → ψ z j = z j) := by
  let ψ : Chart n n :=
    { toFun := fun z => update z i (a z * z i + b z)
      zero := by simp [hb0]
      analytic := by
        rw [analyticAt_pi_iff]
        intro j
        by_cases e : j = i
        · subst j; simp only [update_self]
          exact (ha.mul (analytic_coord i _)).add hb
        · simpa [e] using analytic_coord j 0 }
  let g (z : E n) := update z i ((z i - b z) / a z)
  let y : Probe U n :=
    ⟨fun s => g (x s), by simpa [g] using tendsto_update x.tendsto ht i⟩
  have he (z : E n) (h : a z ≠ 0) : ψ (g z) = z := by
    simp [ψ, g, hai, hbi, mul_div_cancel₀ _ h]
  refine ⟨y,ψ,⟨hne.mono fun _ h => he _ h, ?_⟩, fun _ => update_self ..,
    fun _ _ h => update_of_ne h ..⟩
  filter_upwards [hne, x.tendsto.eventually ha.eventually_analyticAt,
    x.tendsto.eventually hb.eventually_analyticAt] with s hs has hbs
  have hc : ContinuousAt g (x s) :=
    tendsto_update tendsto_id
      (((analytic_coord i _).continuousAt.sub hbs.continuousAt).div has.continuousAt hs) i
  apply le_trans _ (map_mono hc.tendsto)
  have ee : ψ ∘ g =ᶠ[𝓝 (x s)] id :=
    (has.continuousAt.eventually_ne hs).mono he
  rw [map_map, map_congr ee, map_id]

theorem dilation {i : Fin n} {a : E n → ℂ} {c : ℂ}
    (ha : AnalyticAt ℂ a 0) (ha0 : a 0 = 0) (hai : ∀ z w, a (update z i w) = a z)
    (hne : ∀ᶠ s in U, a (x s) ≠ 0)
    (ht : Tendsto (fun s => x s i / a (x s)) U (𝓝 c)) :
    ∃ y : Probe U n, ∃ ψ : Chart n n, Dom x ψ y ∧
      (∀ z, ψ z i = a z * (z i + c)) ∧ (∀ z j, j ≠ i → ψ z j = z j) := by
  simp_rw [mul_add]
  apply triangle (b:=fun z => a z * c) ha (ha.mul analyticAt_const) (by simp [ha0]) hai
    (fun _ _ => by rw [hai]) hne
  apply Tendsto.congr' (f₁:=fun s => x s i / a (x s) - c)
  · filter_upwards [hne] with s hs
    rw [sub_div, mul_div_cancel_left₀ _ hs]
  · simpa using ht.sub_const c

/-! Power substitutions. -/

def power {d : Fin n → ℕ} (hd : ∀ i, 0 < d i) : Chart n n where
  toFun z i := z i ^ d i
  zero := funext fun i => zero_pow (hd i).ne'
  analytic := analyticAt_pi_iff.mpr fun i => (analytic_coord i _).pow _

@[simp] theorem power_apply {d : Fin n → ℕ} (hd : ∀ i, 0 < d i) (z) (i) :
    power hd z i = z i ^ d i := rfl

theorem refine_power (x : Probe U n) {d : Fin n → ℕ} (hd : ∀ i, 0 < d i) :
    ∃ y, Dom x (power hd) y := by
  have h (i) : IsOpenQuotientMap (· ^ d i : ℂ → ℂ) := by
    have : NeZero (d i) := ⟨(hd i).ne'⟩
    exact Complex.isOpenQuotientMap_pow _
  have hopen : IsOpenMap (power hd) := IsOpenMap.piMap (fun i => (h i).isOpenMap)
    (.of_forall fun i => (h i).surjective)
  choose y hy using fun s i => (h i).surjective (x s i)
  have he (s) : power hd (y s) = x s := funext (hy s)
  refine ⟨⟨y, ?_⟩, .of_forall he, .of_forall fun s => ?_⟩
  · refine tendsto_pi_nhds.mpr fun i => Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp (x.tendsto_coord i) _ (pow_pos hε (d i))] with s hs
    rw [← hy, dist_zero_right, norm_pow] at hs
    exact lt_of_pow_lt_pow_left₀ _ hε.le (by simpa using hs)
  · rw [← he]
    exact hopen.nhds_le _

lemma limit_in_compact {X : Type*} [TopologicalSpace X] {f : S → X} {K : Set X}
    (hK : IsCompact K) (hf : ∀ᶠ s in U, f s ∈ K) : ∃ z ∈ K, Tendsto f U (𝓝 z) :=
  isCompact_iff_ultrafilter_le_nhds'.mp hK (U.map f) hf

/-- One step towards principalizing a pair of monomials. -/
theorem toric_chart (hx : x.Min) {i j : Fin n} (hij : i ≠ j) {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q)
    (h : ∀ᶠ s in U, ‖x s i‖ ^ p ≤ ‖x s j‖ ^ q) :
    ∃ y : Probe U n, ∃ φ : Chart n n, Dom x φ y ∧ ∃ c : ℂ,
      (∀ z, φ z i = z j ^ q * (z i + c)) ∧
      (∀ z, φ z j = z j ^ p) ∧
      (∀ z k, k ≠ i → k ≠ j → φ z k = z k) := by
  let d (k) := if k = j then p else 1
  have hd : ∀ k, 0 < d k := fun k => by unfold d; split <;> omega
  obtain ⟨y,hy⟩ := refine_power x hd
  let a (z : E n) := z j ^ q
  have ha : ∀ᶠ s in U, a (y s) ≠ 0 :=
    ((hx.dom hy).nonzero j).mono fun _ hj => pow_ne_zero _ hj
  have hb : ∀ᶠ s in U, y s i / a (y s) ∈ Metric.closedBall (0 : ℂ) 1 := by
    filter_upwards [ha,h,hy.eq] with s hs hs' e
    rw [Metric.mem_closedBall, dist_zero_right, norm_div, div_le_one (norm_pos_iff.mpr hs),
      ← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hp.ne']
    rw [← e] at hs'
    simpa [a,d,hij,norm_pow,← pow_mul,Nat.mul_comm] using hs'
  obtain ⟨c,-,hc⟩ := limit_in_compact (isCompact_closedBall ..) hb
  obtain ⟨z,ψ,hz,hzi,hzk⟩ := dilation ((analytic_coord j 0).pow q)
    (zero_pow hq.ne') (fun _ _ => by simp [hij.symm]) ha hc
  refine ⟨z,_,hy.trans hz,c, fun v => ?_, fun v => ?_, fun v k hi hj => ?_⟩
  · simpa [d,hij] using hzi v
  · simp [d,hzk _ _ hij.symm]
  · simpa [d,hj] using hzk v k hi

lemma dropChart_update (i) (z : E (n+1)) (c) :
    dropChart i (update z i c) = dropChart i z :=
  funext fun _ => update_of_ne (Fin.succAbove_ne i _) ..

lemma dropChart_of_eq {i} {z w : E (n+1)} (h : ∀ j, j ≠ i → z j = w j) :
    dropChart i z = dropChart i w :=
  funext fun _ => h _ (Fin.succAbove_ne i _)

def linear (L : E n ≃L[ℂ] E n) : Chart n n :=
  ⟨L, map_zero L, L.analyticAt _⟩

theorem dom_linear (L : E n ≃L[ℂ] E n) (x : Probe U n) :
    Dom x (linear L) (x.map (linear L.symm)) where
  eq := .of_forall fun _ => L.apply_symm_apply _
  maps := .of_forall fun s => by
    change _ ≤ map L (𝓝 (L.symm (x s)))
    rw [L.map_nhds_eq, L.apply_symm_apply]

end OAI.NumberTheory.Transcendence.MumfordTate.Spec.Patch
