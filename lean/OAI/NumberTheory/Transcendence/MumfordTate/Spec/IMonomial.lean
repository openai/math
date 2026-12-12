module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.IProbe
public import OAI.NumberTheory.Transcendence.Geo.An.HolDomain
import OAI.NumberTheory.Transcendence.Geo.An.HolDiff

/-! # Monomial analytic germs
-/

@[expose] public section
noncomputable section

open Filter Topology
open OAI.NumberTheory.Transcendence.Analytic

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec.Patch

variable {m n k : ℕ} {S : Type*} {U : Ultrafilter S}

abbrev R (n : ℕ) := HolOs (0 : E n)
abbrev val : R n →ₐ[ℂ] ℂ := HolRing.value
abbrev K (c : ℂ) : R n := algebraMap ℂ _ c
abbrev coord (i : Fin n) : R n := HolOs.coord 0 i

def Rep (r : R n) (f : E n → ℂ) : Prop := r.rep =ᶠ[𝓝 0] f

def Chart.pbHol (φ : Chart m n) : HolRing.Hom (R n) (R m) :=
  HolOs.pull' _ (holAt_iff.mpr φ.analytic) φ.zero

def Chart.pb (φ : Chart m n) : R n →ₐ[ℂ] R m := φ.pbHol.toAlgHom

@[simp] theorem val_coord (i : Fin n) : val (coord i) = 0 := HolOs.value_coord i

@[simp] theorem val_K (c : ℂ) : val (K c : R n) = c := by simp [K]

@[simp] theorem pb_K (φ : Chart m n) (c : ℂ) : φ.pb (K c) = K c :=
  φ.pb.commutes _

variable {r t : R n} {f g : E n → ℂ}

namespace Rep

theorem self (r : R n) : Rep r r.rep := EventuallyEq.rfl

theorem ev (hf : Rep r f) : r.rep =ᶠ[𝓝 0] f := hf

theorem congr (hf : Rep r f) (h : f =ᶠ[𝓝 0] g) : Rep r g := hf.ev.trans h

theorem val_eq (hf : Rep r f) : val r = f 0 :=
  r.rep_self.symm.trans hf.ev.self_of_nhds

theorem eq (hf : Rep r f) (hg : Rep t g) (h : f =ᶠ[𝓝 0] g) : r = t :=
  HolOs.ext_rep (hf.ev.trans (h.trans hg.ev.symm))

theorem unique (hf : Rep r f) (hg : Rep t f) : r = t := hf.eq hg .rfl

theorem analytic (hf : Rep r f) : AnalyticAt ℂ f 0 :=
  (holAt_iff.mp r.holAt_rep).congr hf.ev

theorem hol (hf : Rep r f) : HolAt f 0 := holAt_iff.mpr hf.analytic

theorem germ (hf : AnalyticAt ℂ f 0) : Rep (holGerm 0 f) f :=
  rep_holGerm (holAt_iff.mpr hf)

theorem germ_eq (hf : Rep r f) : holGerm 0 f = r :=
  (germ hf.analytic).unique hf

theorem const (c : ℂ) : Rep (K c : R n) (fun _ => c) := by
  simpa [K] using germ (analyticAt_const (v:=c) (x:=(0 : E n)))

theorem coordinate (i : Fin n) : Rep (coord i) (fun z => z i) :=
  germ (analytic_coord i 0)

theorem zero : Rep (0 : R n) (fun _ => 0) := by simpa [K] using const (n:=n) 0

theorem one : Rep (1 : R n) (fun _ => 1) := by simpa [K] using const (n:=n) 1

theorem add (hf : Rep r f) (hg : Rep t g) : Rep (r + t) (fun z => f z + g z) := by
  rw [← hf.germ_eq, ← hg.germ_eq, ← holGerm_add hf.hol hg.hol]
  exact germ (hf.analytic.add hg.analytic)

theorem mul (hf : Rep r f) (hg : Rep t g) : Rep (r * t) (fun z => f z * g z) := by
  rw [← hf.germ_eq, ← hg.germ_eq, ← holGerm_mul hf.hol hg.hol]
  exact germ (hf.analytic.mul hg.analytic)

theorem pow (hf : Rep r f) (d : ℕ) : Rep (r ^ d) (fun z => f z ^ d) := by
  induction d with
  | zero => simp only [pow_zero]; exact one
  | succ d ih => simp only [pow_succ]; exact ih.mul hf

theorem sum {ι : Type*} (s : Finset ι) {r : ι → R n} {f : ι → E n → ℂ}
    (h : ∀ i, Rep (r i) (f i)) :
    Rep (∑ i ∈ s, r i) (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem prod {ι : Type*} (s : Finset ι) {r : ι → R n} {f : ι → E n → ℂ}
    (h : ∀ i, Rep (r i) (f i)) :
    Rep (∏ i ∈ s, r i) (fun z => ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact one
  | @insert i s hi ih => simp only [Finset.prod_insert hi]; exact (h i).mul ih

theorem pb (hf : Rep r f) (φ : Chart m n) : Rep (φ.pb r) (fun z => f (φ z)) :=
  (HolOs.rep_pull' _ _ _ r).trans (hf.ev.comp_tendsto φ.tendsto)

end Rep

lemma unit_iff : IsUnit r ↔ val r ≠ 0 := HolRing.isUnit_iff

@[simp] lemma comp_pb (φ : Chart m n) (ψ : Chart k m) (r) :
    (φ.comp ψ).pb r = ψ.pb (φ.pb r) :=
  ((Rep.self r).pb _).unique (((Rep.self r).pb φ).pb ψ)

@[simp] lemma id_pb (r : R n) : (Chart.id n).pb r = r :=
  ((Rep.self r).pb _).unique (Rep.self _)

@[simp] lemma val_pb (φ : Chart m n) (r) : val (φ.pb r) = val r := by
  simpa using ((Rep.self r).pb φ).val_eq

@[simp] lemma base_pb_coord (i : Fin n) :
    base.pb (coord i) = coord i.succ :=
  ((Rep.coordinate i).pb base).eq (Rep.coordinate _) (.of_forall fun z => by simp [base])

lemma coord_ne_zero (i : Fin n) : coord i ≠ 0 := by
  intro h
  have e := (Rep.coordinate i).ev
  rw [h] at e
  have hc : Tendsto (fun z : ℂ => fun _ : Fin n => z) (𝓝 0) (𝓝 0) :=
    tendsto_pi_nhds.mpr fun _ => tendsto_id
  obtain ⟨z, hz, hEq⟩ := ((show ∀ᶠ z in 𝓝[≠] (0:ℂ), z ≠ 0 from self_mem_nhdsWithin).and
    ((Rep.zero.ev.symm.trans e).comp_tendsto
      (hc.mono_left (nhdsWithin_le_nhds (s:={(0:ℂ)}ᶜ))))).exists
  exact hz hEq.symm

theorem prime_coord (i : Fin n) : Prime (coord i) := by
  let φ : Chart n n :=
    { toFun := fun z j => if j = i then 0 else z j
      zero := funext fun j => by simp
      analytic := by
        rw [analyticAt_pi_iff]
        intro j
        by_cases e : j = i
        · simp only [e, ite_true]
          exact analyticAt_const
        · simpa [e] using analytic_coord j 0 }
  have hz : φ.pb (coord i) = 0 :=
    ((Rep.coordinate i).pb φ).eq Rep.zero (.of_forall fun _ => ite_eq_left rfl)
  have hd (j) : coord j - φ.pbHol (coord j) ∈ Ideal.span {coord i} := by
    rw [Ideal.mem_span_singleton]
    change coord i ∣ _ - φ.pb (coord j)
    by_cases e : j = i
    · simp [e,hz]
    · have : φ.pb (coord j) = coord j :=
        ((Rep.coordinate j).pb φ).eq (Rep.coordinate _) (.of_forall fun _ => ite_eq_right e)
      simp [this]
  have iff (a : R n) : coord i ∣ a ↔ φ.pb a = 0 := by
    constructor
    · intro h; simpa [hz] using map_dvd φ.pb h
    · intro h
      have H := HolRing.op_sub_mem hd a.rep
      rw [← φ.pbHol.map_op, HolOs.op_coord_rep, Ideal.mem_span_singleton] at H
      change coord i ∣ a - φ.pb a at H
      simpa [h] using H
  exact ⟨coord_ne_zero i, by simp [unit_iff],
    fun a b => by rw [iff,iff,iff,map_mul]; exact mul_eq_zero.mp⟩

/-- Monomial up to a unit, supported on coordinates from `J`. -/
inductive Normal (J : Finset (Fin n)) : R n → Prop
  | unit {r : R n} (h : IsUnit r) : Normal J r
  | step {i : Fin n} {r : R n} (hi : i ∈ J) (hr : Normal J r) : Normal J (coord i * r)

variable {J : Finset (Fin n)}

namespace Normal

theorem ne (h : Normal J r) : r ≠ 0 := by
  induction h with
  | unit h => exact h.ne_zero
  | step _ _ ih => exact mul_ne_zero (coord_ne_zero _) ih

theorem one : Normal J 1 := .unit isUnit_one

theorem coordinate {i} (hi : i ∈ J) : Normal J (coord i) := by
  simpa using step hi one

theorem mul_unit (h : Normal J r) (ht : IsUnit t) : Normal J (r*t) := by
  induction h with
  | unit h => exact .unit (h.mul ht)
  | step hi _ ih => rw [mul_assoc]; exact step hi ih

theorem assoc (h : Normal J r) (he : Associated r t) : Normal J t := by
  obtain ⟨u,rfl⟩ := he
  exact h.mul_unit u.isUnit

theorem mul (hr : Normal J r) (ht : Normal J t) : Normal J (r*t) := by
  induction hr with
  | unit h => rw [mul_comm]; exact ht.mul_unit h
  | step hi _ ih => rw [mul_assoc]; exact step hi ih

theorem pow (hr : Normal J r) (d : ℕ) : Normal J (r ^ d) := by
  induction d with
  | zero => rw [pow_zero]; exact one
  | succ d ih => rw [pow_succ]; exact ih.mul hr

theorem prod {ι : Type*} (s : Finset ι) (a : ι → R n) (h : ∀ i, Normal J (a i)) :
    Normal J (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one
  | @insert i s hi ih => rw [Finset.prod_insert hi]; exact (h _).mul ih

theorem of_dvd (h : Normal J r) (hd : t ∣ r) : Normal J t := by
  induction h generalizing t with
  | unit hu => exact .unit (isUnit_of_dvd_unit hd hu)
  | @step i r hi _ ih =>
    obtain ⟨b,he⟩ := hd
    have hp : coord i ∣ t * b := he ▸ dvd_mul_right _ _
    rcases (prime_coord i).dvd_or_dvd hp with ⟨s,rfl⟩ | ⟨s,rfl⟩
    · rw [mul_assoc] at he
      exact step hi (ih ⟨b,mul_left_cancel₀ (coord_ne_zero i) he⟩)
    · rw [mul_left_comm t] at he
      exact ih ⟨s,mul_left_cancel₀ (coord_ne_zero i) he⟩

theorem mono (h : Normal J r) {J'} (hJ : J ⊆ J') : Normal J' r := by
  induction h with
  | unit h => exact .unit h
  | step hi _ ih => exact step (hJ hi) ih

end Normal

def Preserves (φ : Chart m n) (J : Finset (Fin n)) (L : Finset (Fin m)) : Prop :=
  ∀ ⦃r⦄, Normal J r → Normal L (φ.pb r)

variable {φ : Chart m n} {ψ : Chart k m} {L : Finset (Fin m)} {T : Finset (Fin k)}

theorem preserves (h : ∀ i ∈ J, Normal L (φ.pb (coord i))) : Preserves φ J L := by
  intro r hr
  induction hr with
  | unit hu => exact .unit (hu.map φ.pb)
  | step hi _ ih => rw [map_mul]; exact (h _ hi).mul ih

theorem Preserves.trans (h : Preserves φ J L) (h' : Preserves ψ L T) :
    Preserves (φ.comp ψ) J T := by
  intro r hr
  rw [comp_pb]; exact h' (h hr)

theorem Preserves.id : Preserves (Chart.id n) J J := by
  intro r hr; rwa [id_pb]

theorem Preserves.mono (h : Preserves φ J L) {L'} (hL : L ⊆ L') : Preserves φ J L' :=
  fun _ hr => (h hr).mono hL

abbrev Mono (r : R n) := Normal .univ r

theorem mono_coord (i : Fin n) : Mono (coord i) := Normal.coordinate (Finset.mem_univ i)

theorem mono_base (hr : Mono r) : Mono (base.pb r) := by
  apply preserves _ hr
  intro i _
  rw [base_pb_coord]
  exact mono_coord _

lemma power_pb_coord {d : Fin n → ℕ} (hd : ∀ i, 0 < d i) (i) :
    (power hd).pb (coord i) = coord i ^ d i :=
  ((Rep.coordinate i).pb _).unique ((Rep.coordinate i).pow _)

theorem preserves_power {d : Fin n → ℕ} (hd : ∀ i, 0 < d i) : Preserves (power hd) J J :=
  preserves fun i hi => by rw [power_pb_coord]; exact (Normal.coordinate hi).pow _

def Star (J : Finset (Fin n)) (z : E n) : Prop := ∀ i ∈ J, z i ≠ 0

theorem Probe.Min.star {x : Probe U n} (h : x.Min) (J) : ∀ᶠ s in U, Star J (x s) :=
  (eventually_all.mpr h.nonzero).mono fun _ hs i _ => hs i

theorem Normal.on_star (hr : Normal J r) (hf : Rep r f) :
    ∀ᶠ z in 𝓝 0, Star J z → f z ≠ 0 := by
  induction hr generalizing f with
  | unit hu =>
    have h0 := unit_iff.mp hu
    rw [hf.val_eq] at h0
    exact (hf.analytic.continuousAt.eventually_ne h0).mono fun _ hz _ => hz
  | @step i r hi _ ih =>
    filter_upwards [ih (Rep.self r),
      hf.ev.symm.trans ((Rep.coordinate i).mul (Rep.self r)).ev] with z hz he hz'
    rw [he]
    exact mul_ne_zero (hz' i hi) (hz hz')

theorem Normal.on_probe (hr : Normal J r) (hf : Rep r f) {x : Probe U n} (hx : x.Min) :
    ∀ᶠ s in U, f (x s) ≠ 0 :=
  (hx.star J).mp (x.tendsto.eventually (hr.on_star hf))

abbrev Exp (n : ℕ) := Fin n → ℕ

def mon (a : Exp n) : R n := ∏ i, coord i ^ a i

def monEval (a : Exp n) (z : E n) := ∏ i, z i ^ a i

theorem rep_mon (a : Exp n) : Rep (mon a) (monEval a) :=
  Rep.prod _ (f:=fun i z => z i ^ a i) (fun i => (Rep.coordinate i).pow _)

@[simp] theorem mon_zero : mon (0 : Exp n) = 1 := by simp [mon]

theorem mon_add (a b : Exp n) : mon (a + b) = mon a * mon b := by
  simp [mon,pow_add,Finset.prod_mul_distrib]

theorem mon_single (i : Fin n) (d : ℕ) : mon (Pi.single i d : Exp n) = coord i ^ d := by
  rw [mon, Fintype.prod_eq_single i]
  · simp
  · intro j hj; simp [hj]

theorem val_mon {a : Exp n} (h : a ≠ 0) : val (mon a) = 0 := by
  have : ∃ i, a i ≠ 0 := by by_contra! H; exact h (funext H)
  obtain ⟨i, hi⟩ := this
  rw [mon, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [map_pow, val_coord, zero_pow hi])

def Supp (J : Finset (Fin n)) (a : Exp n) : Prop := ∀ i, i ∉ J → a i = 0

theorem normal_mon {a : Exp n} (ha : Supp J a) : Normal J (mon a) := by
  apply Normal.prod
  intro i
  by_cases hi : i ∈ J
  · exact (Normal.coordinate hi).pow _
  · rw [ha i hi,pow_zero]; exact .one

theorem mono_mon (a : Exp n) : Mono (mon a) :=
  normal_mon fun i hi => (hi (Finset.mem_univ i)).elim

theorem Normal.associated_mon (h : Normal J r) :
    ∃ a, Supp J a ∧ Associated (mon a) r := by
  induction h with
  | unit hu =>
    exact ⟨0, fun _ _ => rfl, hu.unit, by simp⟩
  | @step i r hi _ ih =>
    obtain ⟨a,ha,e⟩ := ih
    refine ⟨(Pi.single i 1 : Exp n) + a, fun j hj => ?_, ?_⟩
    · have : j ≠ i := by rintro rfl; contradiction
      simp [this,ha j hj]
    · rw [mon_add,mon_single,pow_one]
      exact (Associated.refl _).mul_mul e

theorem mono_root {d k : ℕ} (hd : 0 < d) (hk : k ∣ d) (hr : Mono r) :
    ∃ s : R n, Mono s ∧ Associated (s ^ k) ((power (d:=fun _ => d) (fun _ => hd)).pb r) := by
  induction hr with
  | unit h =>
    refine ⟨1,Normal.one,?_⟩
    rw [one_pow]
    exact associated_one_iff_isUnit.mpr (h.map _) |>.symm
  | @step i r hi _ ih =>
    obtain ⟨s,hs,he⟩ := ih
    refine ⟨coord i ^ (d/k) * s, ((mono_coord i).pow _).mul hs, ?_⟩
    rw [mul_pow, ← pow_mul, Nat.div_mul_cancel hk, map_mul,power_pb_coord]
    exact (Associated.refl _).mul_mul he

lemma associated_mul_unit (r : R n) (ht : IsUnit t) : Associated r (r*t) :=
  ⟨ht.unit, by simp⟩

lemma val_factor {g : R n} (he : t = r*g) (h : ¬Associated r t) : val g = 0 := by
  by_contra hg
  exact h (he.symm ▸ associated_mul_unit r (unit_iff.mpr hg))

/-- Divisibility after refinement implies a limit for the ratio. -/
lemma Dom.ratio {x : Probe U n} {y : Probe U m} (h : Dom x φ y)
    (hf : Rep r f) (hg : Rep t g) (hne : ∀ᶠ s in U, f (x s) ≠ 0)
    {c : R m} (he : φ.pb t = φ.pb r * c) :
    Tendsto (fun s => g (x s) / f (x s)) U (𝓝 (val c)) := by
  rw [(Rep.self c).val_eq]
  apply Tendsto.congr' _ ((Rep.self c).analytic.continuousAt.tendsto.comp y.tendsto)
  have hg' := hg.pb φ
  rw [he] at hg'
  have ee := hg'.ev.symm.trans ((hf.pb φ).mul (Rep.self c)).ev
  filter_upwards [h.eq, hne, ee.comp_tendsto y.tendsto] with s hs hn he'
  simp only [Function.comp_apply,hs] at he'
  rw [he', mul_div_cancel_left₀ _ hn]
  rfl

/-! Effect of triangular substitutions on germs. -/

lemma fixed_base_pb {φ : Chart (n+1) (n+1)}
    (h : ∀ z j, j ≠ 0 → φ z j = z j) (r : R n) :
    φ.pb (base.pb r) = base.pb r := by
  have hr := (Rep.self r).pb base
  exact (hr.pb φ).eq hr (.of_forall fun z => congrArg _ (dropChart_of_eq (h z)))

lemma lift_base_pb (φ : Chart m n) (r : R n) :
    (lift φ).pb (base.pb r) = base.pb (φ.pb r) :=
  (((Rep.self r).pb base).pb _).eq (((Rep.self r).pb φ).pb base)
    (.of_forall fun z => congrArg _ (base_lift φ z))

lemma lift_coord_zero (φ : Chart m n) : (lift φ).pb (coord 0) = coord 0 :=
  ((Rep.coordinate _).pb _).eq (Rep.coordinate _) (.of_forall (vert_lift φ))

lemma translate (x : Probe U (n+1)) {r : R n} (hr : val r = 0) :
    ∃ y : Probe U (n+1), ∃ φ, Dom x φ y ∧ (∀ s, φ.pb (base.pb s) = base.pb s) ∧
      φ.pb (coord 0) = coord 0 + base.pb r := by
  have hb := (Rep.self r).pb base
  have hb0 : r.rep (base 0) = 0 := by simp [show HolRing.value r = 0 from hr]
  have ht : Tendsto (fun s => (x s 0 - r.rep (base (x s))) / 1) U (𝓝 0) := by
    simpa only [Function.comp_def,hb0,sub_zero,div_one] using
      (x.tendsto_coord 0).sub (hb.analytic.continuousAt.tendsto.comp x.tendsto)
  obtain ⟨y,φ,hd,h0,hj⟩ := triangle (a:=fun _ => 1) analyticAt_const hb.analytic hb0
    (fun _ _ => rfl) (fun _ _ => congrArg r.rep (dropChart_update ..))
    (.of_forall fun _ => one_ne_zero) ht
  exact ⟨y,φ,hd,fixed_base_pb hj, ((Rep.coordinate _).pb _).eq
    ((Rep.coordinate _).add hb) (.of_forall fun z => by simpa using h0 z)⟩

lemma dilate {x : Probe U (n+1)} (hx : x.Min)
    {r : R n} (hr : Mono r) (hr0 : val r = 0) {c : ℂ}
    (ht : Tendsto (fun s => x s 0 / r.rep (base (x s))) U (𝓝 c)) :
    ∃ y : Probe U (n+1), ∃ φ, Dom x φ y ∧ (∀ s, φ.pb (base.pb s) = base.pb s) ∧
      φ.pb (coord 0) = base.pb r * (coord 0 + K c) := by
  have ha := (Rep.self r).pb base
  have ha0 : r.rep (base 0) = 0 := by simp [show HolRing.value r = 0 from hr0]
  obtain ⟨y,φ,hd,h0,hj⟩ := dilation ha.analytic ha0
    (fun _ _ => congrArg r.rep (dropChart_update ..)) ((mono_base hr).on_probe ha hx) ht
  exact ⟨y,φ,hd,fixed_base_pb hj, ((Rep.coordinate _).pb _).eq
    (ha.mul ((Rep.coordinate _).add (Rep.const _))) (.of_forall h0)⟩

end OAI.NumberTheory.Transcendence.MumfordTate.Spec.Patch
