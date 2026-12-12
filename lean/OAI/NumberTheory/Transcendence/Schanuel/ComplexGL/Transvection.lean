module

public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Basic

/-!
# Generation by transvections near the identity

Finite-dimensional, filters version. Straight row reduction. To set a
pivot to one, write the error as the square of a small number.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace ComplexGL

open Matrix Filter
open scoped Topology

variable {ι : Type*} {Q : Type} [Fintype Q] [DecidableEq Q]

structure TendsToId (l : Filter ι) (g : ι → ComplexGL Q) : Prop where
  entry (a b : Q) : Tendsto (fun i => (g i).val a b) l (𝓝 ((1 : Matrix Q Q ℂ) a b))
  det : ∀ᶠ i in l, (g i).val.det = 1

structure LocalGroup (l : Filter ι) (P : (ι → ComplexGL Q) → Prop) : Prop where
  one : P 1
  mul : ∀ {g h}, P g → P h → P (g * h)
  congr : ∀ {g h}, P g → g =ᶠ[l] h → P h
  add {a b : Q} (ne : a ≠ b) {f : ι → ℂ} (hf : Tendsto f l (𝓝 0)) :
    P (fun i => additive ne (f i))

variable {l : Filter ι} {P : (ι → ComplexGL Q) → Prop} {S : Finset Q}

private structure Fixed (l : Filter ι) (S : Finset Q) (g : ι → ComplexGL Q) : Prop extends TendsToId l g where
  eq : ∀ᶠ i in l, ∀ b ∉ S, ∀ a, (g i).val a b = (1 : Matrix Q Q ℂ) a b

private lemma Fixed.op {g : ι → ComplexGL Q} (hg : Fixed l S g) {a b : Q} (ne : a ≠ b)
    (hb : b ∈ S) {f : ι → ℂ} (hf : Tendsto f l (𝓝 0)) :
    Fixed l S (fun i => additive ne (f i) * g i) where
  entry c d := by
    by_cases e : c = a
    · subst c
      simpa [transvection_mul_apply_same] using (hg.entry a d).add (hf.mul (hg.entry b d))
    · simpa [transvection_mul_apply_of_ne _ _ _ _ e] using hg.entry c d
  det := by simpa [det_mul, det_transvection_of_ne _ _ ne] using hg.det
  eq := by
    filter_upwards [hg.eq] with i hi
    intro d hd c
    rw [Units.val_mul, additive_val]
    by_cases e : c = a
    · subst c
      rw [transvection_mul_apply_same, hi d hd, hi d hd,
        Matrix.one_apply_ne (show b ≠ d from ne_of_mem_of_not_mem hb hd), mul_zero, add_zero]
    · rw [transvection_mul_apply_of_ne _ _ _ _ e, hi d hd]

private lemma reduce (gp : LocalGroup l P) {g : ι → ComplexGL Q} {a b : Q} (ne : a ≠ b)
    {f : ι → ℂ} (hf : Tendsto f l (𝓝 0))
    (h : P (fun i => additive ne (f i) * g i)) : P g :=
  gp.congr (gp.mul (gp.add ne (f := fun i => -f i) (by simpa using hf.neg)) h)
    (.of_forall fun _ => by rw [Pi.mul_apply, additive_neg, inv_mul_cancel_left])

private lemma sweep (gp : LocalGroup l P) (b : Q)
    (ih : ∀ g, Fixed l S g → P g)
    (r : Finset Q) (hr : b ∉ r) {g : ι → ComplexGL Q} (hg : Fixed l (insert b S) g)
    (hs : ∀ᶠ i in l, ∀ a ∉ r, (g i).val a b = (1 : Matrix Q Q ℂ) a b) :
    P g := by
  induction r using Finset.induction_on generalizing g with
  | empty =>
    refine ih g ⟨hg.toTendsToId, ?_⟩
    filter_upwards [hg.eq, hs] with i h h'
    rintro c hc a
    by_cases e : c = b
    · subst c; exact h' a (by simp)
    · exact h c (by simp [e,hc]) a
  | @insert a r h ihr =>
    have ne : a ≠ b := ne_of_mem_of_not_mem (Finset.mem_insert_self ..) hr
    have hf : Tendsto (fun i => -(g i).val a b) l (𝓝 0) := by
      simpa [one_apply_ne ne] using (hg.entry a b).neg
    apply reduce gp ne hf
    apply ihr (fun h => hr (Finset.mem_insert_of_mem h))
      (hg.op ne (Finset.mem_insert_self ..) hf)
    filter_upwards [hs] with i hi
    intro c hc
    rw [Units.val_mul, additive_val]
    by_cases e : c = a
    · subst c; simp [transvection_mul_apply_same, hi b hr, one_apply_ne ne]
    · rw [transvection_mul_apply_of_ne _ _ _ _ e, hi c (by simp [e,hc])]

private lemma square {f : ι → ℂ} (hf : Tendsto f l (𝓝 0)) :
    ∃ g : ι → ℂ, Tendsto g l (𝓝 0) ∧ ∀ i, g i ^ 2 = f i := by
  let g i := f i ^ (1 / 2 : ℂ)
  have h i : g i ^ 2 = f i := by unfold g; rw [← Complex.cpow_mul_nat]; norm_num
  refine ⟨g, tendsto_zero_iff_norm_tendsto_zero.mpr ?_, h⟩
  simpa only [← h, norm_pow, Real.sqrt_sq (norm_nonneg _), norm_zero, Real.sqrt_zero] using hf.norm.sqrt

private lemma pivot (gp : LocalGroup l P) : ∀ g, Fixed l S g → P g := by
  induction S using Finset.induction_on with
  | empty =>
    intro g hg
    apply gp.congr gp.one
    filter_upwards [hg.eq] with i h
    exact (Units.ext (Matrix.ext fun a b => h b (by simp) a)).symm
  | @insert b S hb ih =>
    intro g hg
    have hs {G : ι → ComplexGL Q} (hG : Fixed l (insert b S) G)
        (h : ∀ᶠ i in l, (G i).val b b = 1) : P G := by
      apply sweep gp b ih (Finset.univ.erase b) (by simp) hG
      simpa
    rcases S.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · apply hs hg
      filter_upwards [hg.eq, hg.det] with i he hd
      have e := det_updateCol_sum (1 : Matrix Q Q ℂ) b (fun a => (g i).val a b)
      simp [Matrix.one_apply] at e
      rw [← e, ← hd]
      congr 1
      ext x y
      by_cases h : y = b
      · simp [h]
      · rw [he y (by simp [h])]
        simp [h]
    · have ne := ne_of_mem_of_not_mem ha hb
      have h : Tendsto (fun i => (g i).val b b) l (𝓝 1) := by simpa using hg.entry b b
      obtain ⟨r,hr,e⟩ := square (f := fun i => 1 - (g i).val b b) (by simpa using h.const_sub 1)
      have hscrew : Tendsto (fun i => (r i - (g i).val a b) / (g i).val b b) l (𝓝 0) := by
        simpa [one_apply_ne ne] using! (hr.sub (hg.entry a b)).div h one_ne_zero
      apply reduce gp ne hscrew
      apply reduce gp ne.symm hr
      apply hs ((hg.op ne (Finset.mem_insert_self ..) hscrew).op ne.symm
        (Finset.mem_insert_of_mem ha) hr)
      filter_upwards [h.eventually_ne one_ne_zero] with i hi
      rw [Units.val_mul, additive_val, transvection_mul_apply_same,
        Units.val_mul, additive_val, transvection_mul_apply_same,
        transvection_mul_apply_of_ne _ _ _ _ ne.symm, div_mul_cancel₀ _ hi,
        add_sub_cancel, ← sq, e]
      simp

lemma LocalGroup.of_tendsToId (gp : LocalGroup l P) {g} (hg : TendsToId l g) : P g :=
  pivot (S := Finset.univ) gp g ⟨hg, by simp⟩

variable {X : Type}

open scoped Classical in
def localize (x : X) : ComplexGL Q →* (X → ComplexGL Q) where
  toFun g a := if a = x then g else 1
  map_one' := by ext; simp
  map_mul' := by intro g h; funext a; by_cases h : a=x <;> simp [h]

@[simp] lemma localize_here (x : X) (g : ComplexGL Q) : localize x g x = g := ite_eq_left rfl

lemma localize_there {a x : X} (ne : a ≠ x) (g : ComplexGL Q) :
    localize x g a = 1 := ite_eq_right ne

lemma family_localGroup [Finite X] (P : (ι → X → ComplexGL Q) → Prop)
    (one : P 1)
    (mul : ∀ {g h}, P g → P h → P (g * h))
    (congr : ∀ {g h}, P g → g =ᶠ[l] h → P h)
    (add : ∀ (x : X) {a b : Q} (ne : a ≠ b) {f : ι → ℂ}, Tendsto f l (𝓝 0) →
      P (fun i => localize x (additive ne (f i))))
    {g : ι → X → ComplexGL Q} (hg : ∀ x, TendsToId l (fun i => g i x)) : P g := by
  classical
  have law (x : X) : LocalGroup l (fun h => P (localize x ∘ h)) := {
    one := by simpa [Function.comp_def] using! one
    mul h k := by simpa [Function.comp_def] using! mul h k
    congr h e := congr h (e.fun_comp _)
    add ne _ hf := add x ne hf }
  let := Fintype.ofFinite X
  have h (s : Finset X) : P (fun i a => if a ∈ s then g i a else 1) := by
    induction s using Finset.induction_on with
    | empty => simpa using! one
    | @insert x s hx ih =>
      convert mul ((law x).of_tendsToId (hg x)) ih using 1
      funext i a
      by_cases e : a = x
      · simp [e,hx]
      · simp [e,localize_there e]
  simpa using h Finset.univ

lemma gentle_of_tendsto {gg : ι → ComplexGL Q} {g : ComplexGL Q}
    (hg : g.val.det = 1) (hd : ∀ᶠ i in l, (gg i).val.det = 1)
    (h : ∀ a b, Tendsto (fun i => (gg i).val a b) l (𝓝 (g.val a b))) :
    TendsToId l (fun i => g⁻¹ * gg i) where
  entry a b := by
    have H : Tendsto (fun i => ((g⁻¹).val * (gg i).val) a b) l
        (𝓝 (((g⁻¹).val * g.val) a b)) := by
      simp only [mul_apply]
      exact tendsto_finsetSum _ fun x _ => tendsto_const_nhds.mul (h _ _)
    simpa only [← Units.val_mul, inv_mul_cancel] using! H
  det := by
    simpa [det_mul, hg] using hd

open scoped Classical in
lemma soft_test {b : (X → ComplexGL Q) → ℝ} (hb : MatrixAction.Soft b) (x : X)
    {a c : Q} (ne : a ≠ c) :
    Tendsto (fun z => b (localize x (additive ne z))) (𝓝 0) (𝓝 0) := by
  convert hb (fun y => if y=x then 1 else 0) a c ne using 2
  rename_i z
  congr 1
  funext y
  by_cases e : y=x
  · simp [e]
  · simp [localize_there e, e]

lemma soft_action [Finite X] {Y : Type*} [MetricSpace Y] (turn : (X → ComplexGL Q) → Y → Y)
    (one : ∀ y, turn 1 y = y) (mul : ∀ g h y, turn (g*h) y = turn g (turn h y))
    (iso : ∀ g, Isometry (turn g))
    (y : Y) (soft : MatrixAction.Soft (fun g => dist (turn g y) y))
    {gg : ι → X → ComplexGL Q} {g : X → ComplexGL Q}
    (hg : ∀ x, (g x).val.det = 1) (hd : ∀ x, ∀ᶠ i in l, (gg i x).val.det = 1)
    (h : ∀ x a b, Tendsto (fun i => (gg i x).val a b) l (𝓝 ((g x).val a b))) :
    Tendsto (fun i => turn (gg i) y) l (𝓝 (turn g y)) := by
  have h0 : Tendsto (fun i => dist (turn (g⁻¹ * gg i) y) y) l (𝓝 0) := by
    refine family_localGroup (fun f => Tendsto (fun i => dist (turn (f i) y) y) l (𝓝 0))
      ?_ ?_ ?_ ?_ (fun x => gentle_of_tendsto (hg x) (hd x) (h x))
    · simpa [one] using (tendsto_const_nhds (x := (0:ℝ)) (f := l))
    · intro u v hu hv
      have a := hv.add hu
      rw [add_zero] at a
      refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) a
      rw [Pi.mul_apply, mul]
      exact (dist_triangle _ (turn (u i) y) _).trans_eq
        (congrArg (· + _) ((iso _).dist_eq ..))
    · intro _ _ hu e
      exact hu.congr' (e.fun_comp (fun a => dist (turn a y) y))
    · exact fun x _ _ ne _ hf => (soft_test soft x ne).comp hf
  rw [← tendsto_iff_dist_tendsto_zero] at h0
  simpa only [Function.comp_def, ← mul, mul_inv_cancel_left] using
    (iso g).continuous.continuousAt.tendsto.comp h0

end ComplexGL

end OAI.NumberTheory.Transcendence.Schanuel
