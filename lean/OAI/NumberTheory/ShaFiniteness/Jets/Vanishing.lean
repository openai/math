module

public import OAI.NumberTheory.ShaFiniteness.Jets.FunctionField

/-!
# Orders, valuation ring and evaluation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.FF

open OAI.NumberTheory.RankCircuits.EC Filter Topology

variable {E : Geo} {f g : FF E} {P : Pt} {c : ℂ} {m n : ℤ}

/-- Order of vanishing at a point. -/
def ord (f : FF E) (P : Pt) : WithTop ℤ :=
  meromorphicOrderAt (f.trace P) 0

open Classical in
lemma ord_constant (c : ℂ) (P) :
    (constant (E := E) c).ord P = if c = 0 then ⊤ else 0 := by
  rw [ord, meromorphicOrderAt_congr (trace_constant P c), meromorphicOrderAt_const]

@[simp] lemma ord_zero (P) : (0 : FF E).ord P = ⊤ := by
  simpa using ord_constant (E := E) 0 P

@[simp] lemma ord_one (P) : (1 : FF E).ord P = 0 := by
  simpa using ord_constant (E := E) 1 P

@[simp] lemma ord_top : f.ord P = ⊤ ↔ f = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ ord_zero _⟩
  by_contra ne
  obtain ⟨t,ht,ht'⟩ := ((meromorphicOrderAt_eq_top_iff.mp h).and (trace_ne ne P)).exists
  exact ht' ht

lemma ord_add (f g : FF E) (P) :
    min (f.ord P) (g.ord P) ≤ (f+g).ord P := by
  rw [ord, ord, ord, meromorphicOrderAt_congr (trace_add f g P)]
  exact meromorphicOrderAt_add (f.trace_mer P) (g.trace_mer P)

@[simp] lemma ord_neg (f : FF E) (P) :
    (-f).ord P = f.ord P := by
  rw [ord, ord, meromorphicOrderAt_congr (trace_neg f P), ← meromorphicOrderAt_neg]

lemma ord_mul (f g : FF E) (P) :
    (f*g).ord P = f.ord P + g.ord P := by
  rw [ord, ord, ord, meromorphicOrderAt_congr (trace_mul f g P)]
  exact meromorphicOrderAt_mul (f.trace_mer P) (g.trace_mer P)

/-- Order at least `m` (including the zero function). -/
def Van (f : FF E) (P : Pt) (m : ℤ) : Prop := (m : WithTop ℤ) ≤ f.ord P

/-- Exact order. -/
def Jump (f : FF E) (P : Pt) (m : ℤ) : Prop := f.ord P = (m : WithTop ℤ)

/-- Regular at a point. -/
abbrev Reg (f : FF E) (P : Pt) : Prop := f.Van P 0

lemma jump_exists (hf : f ≠ 0) (P) : ∃ n, f.Jump P n := by
  obtain ⟨n,hn⟩ := WithTop.ne_top_iff_exists.mp (mt (ord_top (P := P)).mp hf)
  exact ⟨n,hn.symm⟩

lemma Jump.ne (h : f.Jump P n) : f ≠ 0 := by
  rintro rfl; simp [Jump] at h

lemma Jump.van_iff (h : f.Jump P n) : f.Van P m ↔ m ≤ n := by
  rw [Van, h, WithTop.coe_le_coe]

lemma Jump.van (h : f.Jump P n) : f.Van P n := h.van_iff.mpr le_rfl

lemma Jump.unique (h : f.Jump P n) (h' : f.Jump P m) : n = m :=
  WithTop.coe_eq_coe.mp (h.symm.trans h')

lemma Jump.congr (h : f.Jump P n) (hn : n = m) : f.Jump P m := hn ▸ h

lemma Van.mono (h : f.Van P n) (hm : m ≤ n) : f.Van P m :=
  (WithTop.coe_le_coe.mpr hm).trans h

lemma Van.reg (h : f.Van P n) (hn : 0 ≤ n) : f.Reg P := h.mono hn

lemma Jump.reg (h : f.Jump P 0) : f.Reg P := h.van

lemma Jump.not_succ (h : f.Jump P n) : ¬ f.Van P (n+1) := by simp [h.van_iff]

@[simp] lemma van_zero (P n) : (0 : FF E).Van P n := by simp [Van]

lemma reg_zero (P) : (0 : FF E).Reg P := van_zero ..

lemma jump_constant (hc : c ≠ 0) (P) : (constant (E := E) c).Jump P 0 := by
  simp [Jump, ord_constant, hc]

lemma reg_constant (P c) : (constant (E := E) c).Reg P := by
  by_cases hc : c = 0
  · rw [hc, map_zero]; exact reg_zero _
  exact (jump_constant hc P).reg

lemma jump_one (P) : (1 : FF E).Jump P 0 := by simp [Jump]

lemma reg_one (P) : (1 : FF E).Reg P := (jump_one P).reg

lemma Van.jump_of_not (h : f.Van P n) (h' : ¬ f.Van P (n+1)) : f.Jump P n := by
  have hf : f ≠ 0 := by rintro rfl; simp at h'
  obtain ⟨m,hm⟩ := jump_exists hf P
  rw [hm.van_iff] at h h'
  exact hm.congr (by omega)

lemma Van.succ (h : f.Van P n) (h' : ¬ f.Jump P n) : f.Van P (n+1) :=
  not_not.mp (mt h.jump_of_not h')

lemma Van.add (hf : f.Van P n) (hg : g.Van P n) : (f+g).Van P n :=
  le_trans (le_min hf hg) (ord_add ..)

lemma Van.neg (hf : f.Van P n) : (-f).Van P n := by rwa [Van, ord_neg]

lemma Van.sub (hf : f.Van P n) (hg : g.Van P n) : (f-g).Van P n := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma Jump.neg (hf : f.Jump P n) : (-f).Jump P n := by rwa [Jump, ord_neg]

lemma Jump.add (hf : f.Jump P n) (hg : g.Van P (n+1)) : (f+g).Jump P n := by
  refine (hf.van.add (hg.mono (by omega))).jump_of_not (fun k => hf.not_succ ?_)
  simpa using k.sub hg

lemma Van.mul (hf : f.Van P m) (hg : g.Van P n) : (f*g).Van P (m+n) := by
  rw [Van, ord_mul, WithTop.coe_add]
  exact add_le_add hf hg

lemma Van.mul_left (hf : f.Van P m) (hg : g.Reg P) : (f*g).Van P m :=
  (hf.mul hg).mono (by omega)

lemma Van.mul_right (hf : f.Reg P) (hg : g.Van P m) : (f*g).Van P m :=
  (hf.mul hg).mono (by omega)

lemma Van.times (hf : f.Reg P) (hg : g.Reg P) : (f*g).Reg P :=
  hf.mul_left hg

lemma Jump.mul (hf : f.Jump P m) (hg : g.Jump P n) : (f*g).Jump P (m+n) := by
  rw [Jump, ord_mul, hf, hg, WithTop.coe_add]

lemma smul_def (c : ℂ) (f : FF E) : c • f = constant c * f := Algebra.smul_def c f

lemma Van.smul (hf : f.Van P m) (c : ℂ) : (c • f).Van P m := by
  rw [smul_def]; exact (reg_constant ..).mul_right hf

lemma Jump.smul (hf : f.Jump P m) (hc : c ≠ 0) : (c • f).Jump P m := by
  rw [smul_def]; exact ((jump_constant hc _).mul hf).congr (zero_add _)

lemma Jump.inv (hf : f.Jump P n) : f⁻¹.Jump P (-n) := by
  obtain ⟨m,hm⟩ := jump_exists (inv_ne_zero hf.ne) P
  have := hm.mul hf
  rw [inv_mul_cancel₀ hf.ne] at this
  exact hm.congr (eq_neg_of_add_eq_zero_left (this.unique (jump_one _)))

lemma Van.div (hf : f.Van P m) (hg : g.Jump P n) : (f/g).Van P (m-n) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]; exact hf.mul hg.inv.van

lemma Jump.div (hf : f.Jump P m) (hg : g.Jump P n) : (f/g).Jump P (m-n) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]; exact hf.mul hg.inv

lemma Van.over (hf : f.Reg P) (hg : g.Jump P 0) : (f/g).Reg P :=
  (hf.div hg).reg (by decide)

lemma Jump.van_mul_iff (hf : f.Jump P n) : (f*g).Van P m ↔ g.Van P (m-n) := by
  constructor
  · intro h
    simpa [hf.ne] using h.div hf
  · intro h; exact (hf.van.mul h).mono (by omega)

lemma Van.pow (hf : f.Van P m) (n : ℕ) : (f ^ n).Van P (n * m) := by
  induction n with
  | zero => simpa using (show (1 : FF E).Van P 0 from reg_one _)
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact ih.mul hf

lemma Van.power (hf : f.Reg P) (n : ℕ) : (f ^ n).Reg P :=
  (hf.pow n).reg (by simp)

lemma Jump.pow (hf : f.Jump P m) (n : ℕ) : (f ^ n).Jump P (n * m) := by
  induction n with
  | zero => simpa using (jump_one (E := E) P)
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact ih.mul hf

lemma Jump.zpow (hf : f.Jump P m) (n : ℤ) : (f ^ n).Jump P (n * m) := by
  cases n with
  | ofNat n => simpa using hf.pow n
  | negSucc n => rw [zpow_negSucc]; exact (hf.pow _).inv.congr (by rw [← neg_mul]; congr 1)

lemma van_sum {ι : Type*} {s : Finset ι} {u : ι → FF E}
    (h : ∀ i ∈ s, (u i).Van P n) : (∑ i ∈ s, u i).Van P n :=
  Finset.sum_induction _ (fun f => Van f P n) (fun _ _ => Van.add) (van_zero ..) h

section Evaluation

open Classical in
/-- Evaluation; zero by convention at poles. -/
def eval (f : FF E) (P : Pt) : ℂ :=
  if f.Reg P then limUnder (𝓝[≠] 0) (f.trace P) else 0


lemma Van.limit (hf : f.Reg P) : Tendsto (f.trace P) (𝓝[≠] 0) (𝓝 (f.eval P)) := by
  obtain ⟨c,hc⟩ := (tendsto_nhds_iff_meromorphicOrderAt_nonneg (f.trace_mer P)).mpr hf
  rw [eval, ite_eq_left hf, hc.limUnder_eq]
  exact hc

lemma of_limit (h : Tendsto (f.trace P) (𝓝[≠] 0) (𝓝 c)) : f.Reg P ∧ f.eval P = c := by
  have hf : f.Reg P := (tendsto_nhds_iff_meromorphicOrderAt_nonneg (f.trace_mer P)).mp ⟨c,h⟩
  exact ⟨hf, tendsto_nhds_unique hf.limit h⟩

lemma eval_pole (hf : ¬ f.Reg P) : f.eval P = 0 := ite_eq_right hf

lemma jump_zero_iff : f.Jump P 0 ↔ f.eval P ≠ 0 := by
  have h := tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (f.trace_mer P)
  constructor
  · intro hf
    obtain ⟨c,ne,hc⟩ := h.mpr hf
    rwa [(of_limit hc).2]
  · intro ne
    exact h.mp ⟨_,ne,Van.limit (not_not.mp (mt eval_pole ne))⟩

lemma Jump.eval_ne (hf : f.Jump P 0) : f.eval P ≠ 0 := jump_zero_iff.mp hf

lemma Van.one (hf : f.Reg P) (h : f.eval P = 0) : f.Van P 1 :=
  hf.succ (fun h' => h'.eval_ne h)

lemma Van.eval_eq (h : f.Van P 1) : f.eval P = 0 := by
  by_contra he
  exact (jump_zero_iff.mpr he).not_succ h

@[simp] lemma eval_constant (P c) : (constant (E := E) c).eval P = c :=
  (of_limit (tendsto_const_nhds.congr' (trace_constant P c).symm)).2

@[simp] lemma eval_zero (P) : (0 : FF E).eval P = 0 := by
  simpa using eval_constant (E := E) P 0

@[simp] lemma eval_one (P) : (1 : FF E).eval P = 1 := by
  simpa using eval_constant (E := E) P 1

lemma eval_add (hf : f.Reg P) (hg : g.Reg P) :
    (f + g).eval P = f.eval P + g.eval P :=
  (of_limit ((hf.limit.add hg.limit).congr' (trace_add ..).symm)).2

@[simp] lemma eval_neg (f : FF E) (P) : (-f).eval P = -f.eval P := by
  by_cases hf : f.Reg P
  · exact (of_limit (hf.limit.neg.congr' (trace_neg ..).symm)).2
  have : ¬ (-f).Reg P := fun h => hf (by simpa using h.neg)
  rw [eval_pole hf, eval_pole this, neg_zero]

lemma eval_sub (hf : f.Reg P) (hg : g.Reg P) :
    (f - g).eval P = f.eval P - g.eval P := by
  simp [sub_eq_add_neg, eval_add hf hg.neg]

lemma eval_mul (hf : f.Reg P) (hg : g.Reg P) :
    (f * g).eval P = f.eval P * g.eval P :=
  (of_limit ((hf.limit.mul hg.limit).congr' (trace_mul ..).symm)).2

@[simp] lemma eval_smul (f : FF E) (P) (c : ℂ) : (c • f).eval P = c * f.eval P := by
  by_cases hf : f.Reg P
  · rw [smul_def, eval_mul (reg_constant P c) hf, eval_constant]
  by_cases hc : c = 0
  · simp [hc]
  have : ¬ (c • f).Reg P := fun h => hf (by simpa [hc] using h.smul c⁻¹)
  rw [eval_pole hf, eval_pole this, mul_zero]

@[simp] lemma eval_inv (f : FF E) (P) : f⁻¹.eval P = (f.eval P)⁻¹ := by
  by_cases he : f.eval P = 0
  · rw [he, inv_zero]
    by_contra h
    exact (show f.Jump P 0 from by simpa using (jump_zero_iff.mpr h).inv).eval_ne he
  have hf := jump_zero_iff.mpr he
  apply eq_inv_of_mul_eq_one_left
  rw [← eval_mul (hf.inv.van.reg (by decide)) hf.reg, inv_mul_cancel₀ hf.ne, eval_one]

lemma eval_div (hf : f.Reg P) (hg : g.Jump P 0) :
    (f / g).eval P = f.eval P / g.eval P := by
  rw [div_eq_mul_inv, eval_mul hf (hg.inv.van.reg (by decide)), eval_inv, div_eq_mul_inv]

@[simp] lemma eval_pow (f : FF E) (P) (n : ℕ) :
    (f ^ n).eval P = f.eval P ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hf : f.Reg P
    · rw [pow_succ, eval_mul (hf.power _) hf, ih, pow_succ]
    obtain ⟨m,hm⟩ := jump_exists (f := f) (by rintro rfl; exact hf (reg_zero _)) P
    have h : m < 0 := not_le.mp (mt hm.van_iff.mpr hf)
    rw [eval_pole (mt (hm.pow _).van_iff.mp
      (not_le.mpr (mul_neg_of_pos_of_neg (by positivity) h)) : ¬ (f ^ (n+1)).Reg P),
      eval_pole hf, zero_pow (by omega)]

lemma eval_sum {ι : Type*} {s : Finset ι} {u : ι → FF E}
    (h : ∀ i ∈ s, (u i).Reg P) : (∑ i ∈ s, u i).eval P = ∑ i ∈ s, (u i).eval P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.sum_insert hi, eval_add h.1 (van_sum h.2), ih h.2]

lemma Van.peel (hf : f.Reg P) : (f - constant (f.eval P)).Van P 1 :=
  (hf.sub (reg_constant ..)).one (by rw [eval_sub hf (reg_constant ..), eval_constant, sub_self])

lemma eval_eq_iff (hf : f.Reg P) (hg : g.Reg P) :
    f.eval P = g.eval P ↔ (f - g).Van P 1 := by
  rw [← sub_eq_zero, ← eval_sub hf hg]
  exact ⟨(hf.sub hg).one, Van.eval_eq⟩

lemma Van.cancel_jump (hf : f.Van P n) (hg : g.Jump P n) :
    (f - (f/g).eval P • g).Van P (n+1) := by
  rw [smul_def, ← div_mul_cancel₀ f hg.ne]
  rw [mul_div_cancel_right₀ _ hg.ne, ← sub_mul]
  exact (((hf.div hg).reg (by omega)).peel.mul hg.van).mono (by omega)

lemma eval_ratio {u : Pt → ℂ} (h : germ f = (u : GermC)) {d z} {n m : Z → ℂ}
    (hn : E.T.Sec d z n) (hm : E.T.Sec d z m)
    (hv : ∀ᶠ x in generic, u (pr x) = n x / m x) {x} (hne : m x ≠ 0) :
    f.Reg (pr x) ∧ f.eval (pr x) = n x / m x := by
  refine of_limit (Tendsto.congr' (trace_ratio h hv d z x).symm ?_)
  simpa using! (((hn.hol x).ana.div (hm.hol x).ana (by simpa)).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ)))

lemma eval_ell {s : Set Pt} {u : Pt → ℂ}
    (hs : s ∈ cofinite) (hu : E.T.Ell s u) (h : germ f = (u : GermC)) (hP : P ∈ s) :
    f.Reg P ∧ f.eval P = u P := by
  obtain ⟨d,z,n,m,hn,hm,hv⟩ := hu.sections
  have e (x) (hx : pr x ∈ s) : u (pr x) = n x / m x :=
    (eq_div_iff (hv x hx).1).mpr (hv x hx).2.symm
  rw [← pr_up P, e P.up (by simpa)]
  refine eval_ratio h hn hm ?_ (hv P.up (by simpa)).1
  filter_upwards [show pr ⁻¹' s ∈ generic from preimage_mem_comap hs] using e

lemma generic_reg (f : FF E) : ∀ᶠ P in cofinite, f.Reg P := by
  obtain ⟨s,hs,u,hu,h⟩ := f.rep_exists
  filter_upwards [hs] with P hP using (eval_ell hs hu h hP).1

lemma germ_eval (f : FF E) : germ f = (f.eval : GermC) := by
  obtain ⟨s,hs,u,hu,h⟩ := f.rep_exists
  refine h.trans (Germ.coe_eq.mpr ?_)
  filter_upwards [hs] with P hP using (eval_ell hs hu h hP).2.symm

lemma generic_ne (hf : f ≠ 0) : ∀ᶠ P in cofinite, f.eval P ≠ 0 :=
  eventually_ne hf f.germ_eval

lemma ext (h : f.eval =ᶠ[cofinite] g.eval) : f = g := by
  apply germ_injective
  rw [germ_eval, germ_eval, Germ.coe_eq]
  exact h


lemma Van.analytic_inc (hf : f.Reg P) :
    AnalyticAt ℂ (fun t => f.eval (inc E P t)) 0 := by
  obtain ⟨g,hg,h⟩ := (f.trace_mer P).meromorphicOrderAt_nonneg_iff.mp hf
  apply hg.congr
  filter_upwards [eventuallyEq_nhdsWithin_iff.mp (h.symm.trans (trace_congr f.germ_eval P))] with t ht
  by_cases hz : t = 0
  · subst t
    rw [inc_zero]
    exact tendsto_nhds_unique_of_eventuallyEq
      (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hf.limit h.symm
  exact ht hz

lemma analytic {t} (hf : f.Reg (inc E P t)) :
    AnalyticAt ℂ (fun s => f.eval (inc E P s)) t := by
  have := hf.analytic_inc.comp_of_eq (f := fun s => s - t)
    (analyticAt_id.sub analyticAt_const) (sub_self t)
  simpa [Function.comp_def, inc, add_assoc] using this

end Evaluation

/-- Functions regular at `P`. -/
def localRing (E : Geo) (P : Pt) : Subalgebra ℂ (FF E) where
  carrier := {f | f.Reg P}
  mul_mem' := Van.times
  add_mem' := Van.add
  algebraMap_mem' := reg_constant P

def evalHom (E : Geo) (P : Pt) : (localRing E P) →ₐ[ℂ] ℂ where
  toFun f := f.val.eval P
  map_mul' f g := eval_mul f.property g.property
  map_add' f g := eval_add f.property g.property
  map_one' := eval_one _
  map_zero' := eval_zero _
  commutes' c := eval_constant P c

lemma evalHom_apply (f : localRing E P) : evalHom E P f = f.val.eval P := rfl

end OAI.NumberTheory.ShaFiniteness.Jets.FF
