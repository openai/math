module
public import OAI.NumberTheory.RankCircuits.EC.Theta

/-!
# Calculus of theta sections
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open Filter Topology

@[simp] lemma eps_ne (l) : eps l ≠ 0 := turn_ne _
@[simp] lemma mult_ne (l x) : mult l x ≠ 0 := mul_ne_zero (eps_ne _) (phase.ne_zero _ _)

@[simp] lemma eps_zero : eps 0 = 1 := by simp [eps, AddChar.map_zero_eq_one]
@[simp] lemma eps_neg (l) : eps (-l) = eps l := by simp [eps]
@[simp] lemma mult_zero_left (x) : mult 0 x = 1 := by simp [mult]
@[simp] lemma mult_zero_right (l) : mult l 0 = eps l := by simp [mult]

lemma eps_sq {l} (hl : pr l = 0) : eps l ^ 2 = 1 := by
  obtain ⟨i,j,rfl⟩ := (pr_eq_zero_iff _).mp hl
  exact (turn_sq _).mpr ⟨i^2+i*j+j^2, by simp⟩

lemma eps_add {l k} (hl : pr l = 0) (hk : pr k = 0) :
    eps (l+k) = eps l * eps k * phase l k := by
  rw [eps, eps, eps, phase_def, bar_period hl, bar_period hk,
      ←AddChar.map_add_eq_mul, ←AddChar.map_add_eq_mul]

  obtain ⟨a,b,rfl⟩ := (pr_eq_zero_iff _).mp hl
  obtain ⟨c,d,rfl⟩ := (pr_eq_zero_iff _).mp hk
  let i := a*c+b*c+b*d
  have h := (turn_sq i).mpr ⟨i,rfl⟩
  conv => rhs; rw [← mul_one (turn _), ← h, sq (turn _), ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1; simp [i, Z.area]; ring

lemma eps_zsmul (n : ℤ) (l) : eps (n • l) = eps l ^ (n^2) := by
  rw [eps, eps, ← AddChar.map_zsmul_eq_zpow]
  congr 1; simp; ring

lemma mult_add_left {l k} (hl : pr l = 0) (hk : pr k = 0) (x) :
    mult (l+k) x = mult l (k+x) * mult k x := by
  simp only [mult,eps_add hl hk,expand_bichar]
  ring

lemma mult_add_right (l x y) : mult l (x+y) = mult l x * phase l y := by
  rw [mult,mult,phase.add_right,mul_assoc]

lemma mult_zsmul (n : ℤ) (l x) : mult (n • l) (n • x) = mult l x ^ (n^2) := by
  rw [mult, mult, eps_zsmul, phase.zsmul_left, phase.zsmul_right, mul_zpow, ←zpow_mul, sq]

variable {d e : ℤ} {z w : Z} {f g : Z → ℂ}

lemma Period.congr (hf : Period d f) {x y} (h : pr x = pr y) :
    f x = mult (x-y) y ^ d * f y := by
  simpa only [sub_add_cancel] using hf (l := x-y) (by simp [h]) y

lemma Period.zero_iff (hf : Period d f) {x y} (h : pr x = pr y) : f x = 0 ↔ f y = 0 := by
  rw [hf.congr h]
  exact mul_eq_zero_iff_left (zpow_ne_zero _ (mult_ne _ _))

lemma Period.add (hf : Period d f) (hg : Period d g) : Period d fun x ↦ f x + g x :=
  fun _ hl x ↦ by dsimp only; rw [hf hl, hg hl, mul_add]

lemma Period.mul (hf : Period d f) (hg : Period e g) : Period (d+e) fun x ↦ f x * g x :=
  fun _ hl x ↦ by dsimp only; rw [hf hl, hg hl, mul_mul_mul_comm, zpow_add₀ (mult_ne _ _)]

lemma Period.div (hf : Period d f) (hg : Period e g) : Period (d-e) fun x ↦ f x / g x :=
  fun _ hl x ↦ by dsimp only; rw [hf hl, hg hl, mul_div_mul_comm, zpow_sub₀ (mult_ne _ _)]

lemma Period.translate (hf : Period d f) (u : Z) :
    Period d fun x ↦ f (x+u) * phase (d • u) x :=
  fun {l} hl x ↦ by
    dsimp only
    rw [add_assoc, hf hl, mult_add_right, phase.add_right, phase.zsmul_left, phase_swap l u]
    mon_eq

lemma Period.pull (hf : Period d f) (n : ℤ) : Period (n^2*d) fun x ↦ f (n • x) :=
  fun {l} hl x ↦ by dsimp only; rw [smul_add, hf (by simp [hl]), mult_zsmul, ←zpow_mul]

namespace Theta

variable (T : Theta)

@[simp] lemma changeAt_ne (d z x y) : T.changeAt d z x y ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ (by simp)) (by simp)

@[simp] lemma trace_zero (d z f x) : T.trace d z f x 0 = f x := by simp [trace, changeAt]

lemma trace_const (c x) : T.trace 0 0 (fun _ ↦ c) x = fun _ ↦ c := by
  funext; simp [trace, changeAt]

lemma trace_add (d z f g x) :
    T.trace d z (fun y ↦ f y + g y) x = fun t ↦ T.trace d z f x t + T.trace d z g x t := by
  funext; exact add_div ..

lemma trace_mul (d e z w f g x) :
    T.trace (d+e) (z+w) (fun y ↦ f y * g y) x =
      fun t ↦ T.trace d z f x t * T.trace e w g x t := by
  funext; simp only [trace,changeAt,expand_bichar]; mon_eq

lemma trace_div (d e z w f g x) :
    T.trace (d-e) (z-w) (fun y ↦ f y / g y) x =
      fun t ↦ T.trace d z f x t / T.trace e w g x t := by
  funext; simp only [trace,changeAt,expand_bichar]; mon_eq

lemma trace_translate (d z f u x) :
    T.trace d (z+d • u) (fun y ↦ f (y+u) * phase (d • u) y) x =
      fun t ↦ T.trace d z f (x+u) t * phase (d • u) x := by
  funext; simp only [trace,changeAt,expand_bichar]
  rw [add_right_comm]; mon_eq

lemma trace_pull (d z f) (n : ℤ) (x) :
    T.trace (n^2*d) (n • z) (fun y ↦ f (n • y)) x =
      fun t ↦ T.trace d z f (n • x) (n • t) := by
  funext; simp only [trace,changeAt,map_zsmul,expand_bichar, smul_add]; mon_eq

lemma trace_period (hf : Period d f) {l} (hl : pr l = 0) (z x) :
    T.trace d z f (l+x) = fun t ↦ mult l x ^ d * T.trace d z f x t := by
  funext; simp only [trace, changeAt]
  rw [add_assoc, hf hl, mult_add_right, Bichar.add_left, T.frame_period hl]
  mon_eq

lemma trace_phase_sq {l} (hl : pr l = 0) (x) :
    T.trace 0 l (fun y ↦ phase l y ^ 2) x = fun _ ↦ phase l x ^ 2 := by
  funext; simp only [trace, changeAt, zpow_zero, one_mul, frame_period _ hl, phase.add_right]
  mon_eq

lemma tendsto_inc (x) : Tendsto (fun t ↦ x + T.chart.symm t) (𝓝 0) (𝓝 x) := by
  simpa using tendsto_const_nhds (x := x) |>.add (T.chart.symm.continuous.tendsto 0)

lemma tends_inc_ne (x) :
    Tendsto (fun t ↦ x + T.chart.symm t) (𝓝[≠] 0) (𝓝[≠] x) :=
  (T.tendsto_inc x).inf <| tendsto_principal_principal.mpr fun t ht ↦ by
    simpa using ht

lemma tends_back (x) : Tendsto (fun y ↦ T.chart (y-x)) (𝓝 x) (𝓝 0) := by
  have a : Continuous (fun y ↦ T.chart (y-x)) := by fun_prop
  simpa using a.tendsto x

lemma sec_const (c) : T.Sec 0 0 fun _ ↦ c where
  per _ hl x := by simp
  hol x := by rw [Hol, trace_const]; exact analyticAt_const

lemma sec_zero (d z) : T.Sec d z fun _ ↦ 0 where
  per _ hl x := by simp
  hol x := by
    unfold Hol trace; simp only [zero_div]
    exact analyticAt_const

lemma sec_phase_sq {l} (hl : pr l = 0) : T.Sec 0 l fun y ↦ phase l y ^ 2 where
  per _ he x := by simp [phase.add_right,mul_pow,phase_sq_period hl he]
  hol x := by rw [Hol, trace_phase_sq _ hl]; exact analyticAt_const

variable {T} {x : Z}

lemma Hol.ana (hf : T.Hol d z f x) : AnalyticAt ℂ (T.trace d z f x) 0 := hf

lemma Hol.congr (hf : T.Hol d z f x) (e : f =ᶠ[𝓝 x] g) : T.Hol d z g x :=
  hf.ana.congr <| ((T.tendsto_inc x).eventually e).mono fun _ et ↦ by
    unfold trace; rw [et]

lemma Hol.add (hf : T.Hol d z f x) (hg : T.Hol d z g x) :
    T.Hol d z (fun y ↦ f y + g y) x := by
  rw [Hol, trace_add]; exact hf.ana.add hg.ana

lemma Hol.mul (hf : T.Hol d z f x) (hg : T.Hol e w g x) :
    T.Hol (d+e) (z+w) (fun y ↦ f y * g y) x := by
  rw [Hol, trace_mul]; exact hf.ana.mul hg.ana

lemma Hol.div (hf : T.Hol d z f x) (hg : T.Hol e w g x) (ne : g x ≠ 0) :
    T.Hol (d-e) (z-w) (fun y ↦ f y / g y) x := by
  rw [Hol, trace_div]; exact hf.ana.div hg.ana (by simpa)

lemma Hol.translate {u} (hf : T.Hol d z f (x+u)) :
    T.Hol d (z+d • u) (fun y ↦ f (y+u) * phase (d • u) y) x := by
  rw [Hol, trace_translate]; exact hf.ana.mul analyticAt_const

lemma Hol.pull {n : ℤ} (hf : T.Hol d z f (n • x)) :
    T.Hol (n^2*d) (n • z) (fun y ↦ f (n • y)) x := by
  rw [Hol, trace_pull]
  exact hf.ana.comp_of_eq (f := fun t ↦ n • t)
    (by simp only [zsmul_eq_mul]; fun_prop) (smul_zero _)

lemma Hol.period (hf : T.Hol d z f x) (hp : Period d f) {y} (h : pr y = pr x) :
    T.Hol d z f y := by
  rw [Hol, ←sub_add_cancel y x, trace_period _ hp (by simp [h])]
  exact analyticAt_const.mul hf.ana

lemma Hol.tendsto (hf : T.Hol d z f x) :
    Tendsto (T.trace d z f x) (𝓝 0) (𝓝 (f x)) := by
  simpa using hf.ana.continuousAt.tendsto

lemma Hol.eventually_ne (hf : T.Hol d z f x) (hx : f x ≠ 0) : ∀ᶠ y in 𝓝 x, f y ≠ 0 := by
  filter_upwards [(T.tends_back x).eventually (hf.tendsto.eventually_ne hx)] with y hy
  rw [trace, T.chart.symm_apply_apply, add_sub_cancel] at hy
  exact left_ne_zero_of_mul (by rwa [← div_eq_mul_inv] : f y * _ ≠ 0)

lemma Hol.eq (hf : T.Hol d z f x) (hg : T.Hol d z g x) (h : f =ᶠ[𝓝[≠] x] g) : f x = g x := by
  have t : T.trace d z f x =ᶠ[𝓝[≠] 0] T.trace d z g x :=
    ((T.tends_inc_ne x).eventually h).mono fun _ ht ↦ by rw [trace, trace, ht]
  exact tendsto_nhds_unique_of_eventuallyEq
    (hf.tendsto.mono_left nhdsWithin_le_nhds)
    (hg.tendsto.mono_left nhdsWithin_le_nhds) t

lemma Sec.adjust (hf : T.Sec d z f) (hd : d = e) (hz : z = w) : T.Sec e w f := hd ▸ hz ▸ hf

lemma Sec.congr (hf : T.Sec d z f) (h : ∀ x, f x = g x) : T.Sec d z g := funext h ▸ hf

lemma Sec.add (hf : T.Sec d z f) (hg : T.Sec d z g) : T.Sec d z fun x ↦ f x + g x :=
  ⟨hf.per.add hg.per, fun x ↦ (hf.hol x).add (hg.hol x)⟩

lemma Sec.mul (hf : T.Sec d z f) (hg : T.Sec e w g) : T.Sec (d+e) (z+w) fun x ↦ f x * g x :=
  ⟨hf.per.mul hg.per, fun x ↦ (hf.hol x).mul (hg.hol x)⟩

lemma Sec.div (hf : T.Sec d z f) (hg : T.Sec e w g) (ne : ∀ x, g x ≠ 0) :
    T.Sec (d-e) (z-w) fun x ↦ f x / g x :=
  ⟨hf.per.div hg.per, fun x ↦ (hf.hol x).div (hg.hol x) (ne x)⟩

lemma Sec.translate (hf : T.Sec d z f) (u) :
    T.Sec d (z+d • u) fun x ↦ f (x+u) * phase (d • u) x :=
  ⟨hf.per.translate u, fun x ↦ (hf.hol (x+u)).translate⟩

lemma Sec.pull (hf : T.Sec d z f) (n : ℤ) :
    T.Sec (n^2*d) (n • z) fun x ↦ f (n • x) :=
  ⟨hf.per.pull n, fun _ ↦ (hf.hol _).pull⟩

lemma Sec.pull_nat (hf : T.Sec d z f) (n : ℕ) :
    T.Sec ((n:ℤ)^2*d) (n • z) fun x ↦ f (n • x) := by simpa using hf.pull n

lemma Sec.flip (hf : T.Sec d z f) : T.Sec d (-z) fun x ↦ f (-x) := by simpa using hf.pull (-1)

lemma Sec.relabel (hf : T.Sec d z f) (h : pr w = pr z) :
    T.Sec d w fun x ↦ f x * phase (w-z) x ^ 2 :=
  (hf.mul (T.sec_phase_sq (by simp [h]))).adjust (add_zero _) (add_sub_cancel ..)

lemma Sec.const_mul (hf : T.Sec d z f) (c : ℂ) : T.Sec d z fun x ↦ c * f x :=
  ((T.sec_const c).mul hf).adjust (zero_add _) (zero_add _)

lemma Sec.mul_const (hf : T.Sec d z f) (c : ℂ) : T.Sec d z fun x ↦ f x * c :=
  (hf.mul (T.sec_const c)).adjust (add_zero _) (add_zero _)

lemma Sec.div_const (hf : T.Sec d z f) (c : ℂ) : T.Sec d z fun x ↦ f x / c := by
  simp only [div_eq_mul_inv]; exact hf.mul_const _

lemma Sec.neg (hf : T.Sec d z f) : T.Sec d z fun x ↦ - f x := by simpa using hf.const_mul (-1)

lemma Sec.sub (hf : T.Sec d z f) (hg : T.Sec d z g) : T.Sec d z fun x ↦ f x - g x := by
  simp only [sub_eq_add_neg]; exact hf.add hg.neg

lemma Sec.pow (hf : T.Sec d z f) (n : ℕ) : T.Sec (n*d) (n • z) fun x ↦ f x ^ n := by
  induction n with
  | zero => simpa using T.sec_const 1
  | succ n ih =>
    simpa only [Nat.cast_succ, add_mul, one_mul, succ_nsmul, pow_succ] using ih.mul hf

/-- Space of sections. -/
def space (T : Theta) (d : ℤ) (z : Z) : Submodule ℂ (Z → ℂ) where
  carrier := {f | T.Sec d z f}
  add_mem' := Sec.add
  zero_mem' := T.sec_zero d z
  smul_mem' _ _ hf := Sec.const_mul hf _

lemma mem_space : f ∈ T.space d z ↔ T.Sec d z f := .rfl

lemma space_sec (f : T.space d z) : T.Sec d z f.val := f.property

variable {ι : Type*}

lemma Sec.sum {s : Finset ι} {f : ι → Z → ℂ} (h : ∀ i ∈ s, T.Sec d z (f i)) :
    T.Sec d z fun x ↦ ∑ i ∈ s, f i x :=
  Sec.congr (mem_space.mp ((T.space d z).sum_mem h)) fun _ ↦ Finset.sum_apply ..

lemma Sec.prod {s : Finset ι} {f : ι → Z → ℂ} {d : ι → ℤ} {z : ι → Z}
    (h : ∀ i ∈ s, T.Sec (d i) (z i) (f i)) :
    T.Sec (∑ i ∈ s, d i) (∑ i ∈ s, z i) fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using T.sec_const 1
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih (fun j hj ↦ h j (by simp [hj])))

/-- Converse to pull, given a stronger period condition. -/
lemma sec_of_pull {n : ℕ} (hn : n ≠ 0) (hp : Period d f)
    (hf : T.Sec ((n:ℤ)^2*d) (n • z) (fun x ↦ f (n • x))) : T.Sec d z f := by
  refine ⟨hp, fun x ↦ ?_⟩
  let : NeZero n := ⟨hn⟩
  have h := (hf.hol (Z.frac n x)).ana.comp_of_eq (f := fun t ↦ t / (n:ℂ)) (x := (0:ℂ))
    analyticAt_id.div_const (zero_div _)
  refine h.congr <| .of_forall fun t ↦ ?_
  have e := T.trace_pull d z f n (Z.frac n x)
  simp only [natCast_zsmul, Z.nsmul_frac] at e
  rw [Function.comp_apply,e]
  dsimp only
  rw [nsmul_eq_mul, mul_div_cancel₀ t (Nat.cast_ne_zero.mpr hn)]

end Theta
end OAI.NumberTheory.RankCircuits.EC
