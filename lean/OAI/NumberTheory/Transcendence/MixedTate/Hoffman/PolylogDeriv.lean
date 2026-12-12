module

public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Reduction

/-!
# Derivative of the auxiliary polylogarithms

For the confluence argument based on Minoru Hirose,
*Confluence relations, Hoffman basis over ℤ_(2), and the
Deligne–Drinfeld conjecture*, arXiv:2610.23719.

We prove the differential equation for G in terms of deletion
operators. To keep the analytic prerequisites light, we work
directly with the expansion f in the endpoint variable, say z:
it has a simple recursion under (z-p)∂_z, where p is the pole
associated to the leading letter.

With a correction for the moving endpoint pole (an arbitrary
left boundary label in the recursion), the error in the desired
equation satisfies the same recursion and zero initial data.
Then we take left boundary pole 1, sum the expansion at z=1,
and the correction vanishes in the sum.

We also identify this solution with the KZ path functions in
an appropriate special case.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

namespace Confluence

open Letter Filter Topology Finset
variable {a : Letter} {w : W} {t : ℝ} {P : Poly}

/-! ## Pole and velocity -/

def pole (t : ℝ) : Letter → ℝ
  | X => 0
  | Y => 1
  | Z _ => t⁻¹

def vel (t : ℝ) : Letter → ℝ
  | X => 0
  | Y => 0
  | Z _ => -(t^2)⁻¹

theorem pole_deriv (ht : t ≠ 0) (a : Letter) :
    HasDerivAt (fun s => pole s a) (vel t a) t := by
  cases a
  · exact hasDerivAt_const ..
  · exact hasDerivAt_const ..
  · simpa [pole,vel] using hasDerivAt_inv ht

theorem pole_r (ht : t ≠ 0) (ha : a ≠ X) :
    pole t a * r a t = 1 := by cases a <;> simp_all [pole,r]

abbrev wx := pair Y X

/-- Pair weight pairing Y with any Z. -/
def wy : Weight
  | Y, Z _ => 1
  | Z _, Y => 1
  | _, _ => 0

/-- Logarithmic derivative of pole difference (an arbitrary
extension on coincident poles). -/
def ld (t : ℝ) (a b : Letter) : ℝ :=
  t⁻¹ * wx a b + (t-1)⁻¹ * wy a b - t⁻¹

theorem ld_symm (t : ℝ) (a b : Letter) : ld t a b = ld t b a := by
  cases a <;> cases b <;> rfl

theorem ld_mul (ht : t ∈ Set.Ioo 0 1) (a b : Letter) :
    ld t a b * (pole t a - pole t b) = vel t a - vel t b := by
  have hn := ht.1.ne'
  have hn' := sub_ne_zero.mpr ht.2.ne
  cases a <;> cases b <;> simp [ld,wx,pair,wy,pole,vel] <;> field_simp <;> ring

theorem ld_continuous (a b : Letter) :
    ContinuousOn (fun t => ld t a b) (Set.Ioo 0 1) := by
  have hinv := continuousOn_id.inv₀ (fun (_ : ℝ) (ht : _ ∈ Set.Ioo 0 1) => ht.1.ne')
  exact ((hinv.mul continuousOn_const).add
    (((continuousOn_id.sub continuousOn_const).inv₀
      (fun _ ht => sub_ne_zero.mpr ht.2.ne)).mul continuousOn_const)).sub hinv

/-! ## Series recursion -/

def dz (g : ℕ → ℝ) (n : ℕ) : ℝ := (n+1) * g (n+1)

/-- (z-p) d/dz. -/
def step (p : ℝ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun g n := n * g n - p * dz g n
  map_add' := by intros; ext; simp [dz]; ring
  map_smul' := by intros; ext; simp [dz]; ring

theorem step_apply (p : ℝ) (g : ℕ → ℝ) (n : ℕ) :
    step p g n = n * g n - p * dz g n := rfl

theorem step_eq_zero {p : ℝ} {g : ℕ → ℝ} (hz : g 0 = 0) (h : step p g = 0) :
    g = 0 := by
  ext n
  change g n = 0
  induction n with
  | zero => exact hz
  | succ n ih =>
    by_cases hp : p = 0
    · simpa [hp,step_apply,show (n:ℝ)+1 ≠ 0 by positivity] using congrFun h (n+1)
    · simpa [step_apply,ih,hp,dz,show (n:ℝ)+1 ≠ 0 by positivity] using congrFun h n

theorem step_dz (p : ℝ) (g : ℕ → ℝ) :
    step p (dz g) = dz (step p g) - dz g := by
  ext; simp [step_apply,dz]; ring

theorem step_swap (p q : ℝ) (g : ℕ → ℝ) :
    step p g = step q g + (q-p) • dz g := by
  ext; simp [step_apply]; ring

theorem dz_nil (t : ℝ) : dz (f t []) = 0 := by ext; simp [dz]

theorem step_nil (p t : ℝ) : step p (f t []) = 0 := by
  ext n; cases n <;> simp [step_apply,dz_nil]

theorem f_mul (ha : a ≠ X) (t : ℝ) (w : W) (n : ℕ) :
    n * f t (a :: w) n = -(∑ m ∈ range n, r a t ^ (n-m) * f t w m) := by
  rcases n.eq_zero_or_pos with rfl|hn
  · simp
  rw [f_cons ha,mul_div_cancel₀ _ (by positivity)]

theorem step_f (ht : t ≠ 0) (hw : EndOK (a :: w)) :
    step (pole t a) (f t (a :: w)) = f t w := by
  ext n
  rw [step_apply]
  by_cases ha : a = X
  · subst a
    have hw' : w ≠ [] := fun e => (endOK_cons.mp hw).2 e rfl
    rw [pole,zero_mul,sub_zero,f_X]
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [hw']
    · rw [mul_div_cancel₀ _ (by positivity)]
  rw [f_mul ha, dz, ← Nat.cast_succ, f_mul ha, mul_neg, mul_sum, sum_range_succ,
    show n.succ-n = 1 by omega, pow_one, ← mul_assoc, pole_r ht ha, one_mul]
  have hm (m : ℕ) (hm : m ∈ range n) :
      pole t a * (r a t ^ (n.succ-m) * f t w m) = r a t ^ (n-m) * f t w m := by
    rw [Nat.succ_sub (mem_range.mp hm).le,pow_succ',mul_assoc,← mul_assoc (pole t a),
      pole_r ht ha, one_mul]
  rw [sum_congr rfl hm]
  abel

def ft (t : ℝ) (w : W) (n : ℕ) : ℝ := deriv (fun s => f s w n) t

theorem ft_has (t : ℝ) (w : W) (n : ℕ) :
    HasDerivAt (fun s => f s w n) (ft t w n) t :=
  ((differentiable_f w n) t).hasDerivAt

theorem ft_nil (t : ℝ) : ft t [] = 0 := by ext; simp [ft]

theorem ft_zero (t : ℝ) (w : W) : ft t w 0 = 0 := by simp [ft]

theorem step_ft (ht : t ≠ 0) (hw : EndOK (a :: w)) :
    step (pole t a) (ft t (a :: w)) =
      ft t w + vel t a • dz (f t (a :: w)) := by
  ext n
  have h := ((ft_has t (a :: w) n).const_mul (n : ℝ)).sub
    ((pole_deriv ht a).mul ((ft_has t (a :: w) (n+1)).const_mul (n+1 : ℝ)))
  have e := (ft_has t w n).unique (h.congr_of_eventuallyEq (by
    filter_upwards [eventually_ne_nhds ht] with s hs using congrFun (step_f hs hw).symm n))
  simp [step_apply,e,dz]
  ring

/-! ## Differential formula -/

theorem step_extended (ht : t ≠ 0) (h : On (fun v => EndOK (a :: v)) P) :
    step (pole t a) (extend (f t) (cons a P)) = extend (f t) P := by
  refine h.induct (by simp) ?_ ?_ ?_
  · intro w hw; rw [cons_word,extend_word,extend_word,step_f ht hw]
  · intro _ _ h g; simp only [map_add,h,g]
  · intro _ h; simp only [map_neg,h]

theorem step_del (ht : t ≠ 0) (hw : EndOK w) (a : Letter) (p : Weight) :
    step (pole t a) (extend (f t) (cons a (del p a (word w)))) =
      extend (f t) (del p a (word w)) :=
  step_extended ht ((on_del p a w).mono fun _ hc => hc.cons_end_ok hw)

theorem del_X_zero (p : Weight) (t : ℝ) (w : W) :
    extend (f t) (del p X (word w)) 0 = 0 := by
  refine (on_del p X w).induct (by simp) ?_ ?_ ?_
  · rintro _ ⟨u,a,v,-,rfl,h⟩
    rw [extend_word,f_zero,ite_eq_right]
    intro e; obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp e; exact h rfl
  · intro _ _ h g; simp [h,g]
  · intro _ h; simp [h]

def err (t : ℝ) (l : Letter) (w : W) :=
  ft t w + ld t l (head w) • step (pole t l) (f t w) + vel t l • dz (f t w)
    - t⁻¹ • extend (f t) (del wx l (word w))
    - (t-1)⁻¹ • extend (f t) (del wy l (word w))

theorem err_cons (ht : t ∈ Set.Ioo 0 1) (hw : EndOK (a :: w)) (l : Letter) :
    err t l (a :: w) =
      ft t (a :: w) + ld t a (head w) • f t w + vel t a • dz (f t (a :: w))
      - t⁻¹ • extend (f t) (cons a (del wx a (word w)))
      - (t-1)⁻¹ • extend (f t) (cons a (del wy a (word w))) := by
  rw [err,step_swap _ (pole t a),step_f ht.1.ne' hw,head_cons,ld_symm t l,
    smul_add,smul_smul,ld_mul ht,del_cons,del_cons]
  simp only [map_add,map_zsmul,extend_word]
  rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ]
  unfold ld
  simp only [Int.cast_sub]
  module

theorem err_zero (ht : t ∈ Set.Ioo 0 1) (hw : EndOK w) (l : Letter) :
    err t l w = 0 := by
  induction w generalizing l with
  | nil => simp [err,ft_nil,step_nil,dz_nil]
  | cons a w ih =>
    refine step_eq_zero (p := pole t a) ?_ ?_
    · rw [err_cons ht hw,← err_cons ht hw X]
      simp [err,vel,pole,step_apply,ft_zero,del_X_zero]
    · have hw' := (endOK_cons.mp hw).1
      have hn := ht.1.ne'
      rw [err_cons ht hw]
      simp only [map_add,map_sub,map_smul,step_ft hn hw,step_dz,step_f hn hw,
        step_del hn hw']
      rw [← ih hw' a,err,smul_sub]
      abel

/-! ## Sum the series -/

def ps (k : ℕ) : (ℕ → ℝ) →ₗ[ℝ] ℝ where
  toFun g := ∑ n ∈ range k, g n
  map_add' := fun _ _ => sum_add_distrib
  map_smul' := fun _ _ => by rw [smul_sum]; rfl

theorem ps_step (g : ℕ → ℝ) (k : ℕ) :
    ps k (step 1 g) = -(k * g k) := by
  change (∑ n ∈ range k, step 1 g n) = _
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,step_apply,dz,Nat.cast_succ]
    ring

theorem ps_has (hw : EndOK w) (ht : t ∈ Set.Ioo 0 1) (k : ℕ) :
    HasDerivAt (fun s => ps k (f s w))
      (t⁻¹ * ps k (extend (f t) (del wx Y (word w)))
       + (t-1)⁻¹ * ps k (extend (f t) (del wy Y (word w)))
       + ld t Y (head w) * (k * f t w k)) t := by
  have h : HasDerivAt (fun s => ps k (f s w)) (ps k (ft t w)) t :=
    HasDerivAt.fun_sum (fun n (_ : n ∈ range k) => ft_has t w n)
  have e := congrArg (ps k) (err_zero ht hw Y)
  simp [err,vel,pole,ps_step] at e
  convert h using 1
  linear_combination -e

private theorem joint {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {s : Set ℝ}
    (h : TendstoUniformlyOn F g atTop s)
    (hc : ContinuousOn g s) (hs : s ∈ 𝓝 t) :
    Tendsto (fun p : ℕ × ℝ => F p.1 p.2) (atTop ×ˢ 𝓝 t) (𝓝 (g t)) := by
  refine ((hc.continuousAt hs).tendsto.comp tendsto_snd).congr_uniformity ?_
  intro U hU
  exact prod_mono le_rfl (le_principal_iff.mpr hs) (h.tendstoUniformlyOnFilter U hU)

theorem On.ps_joint (h : On Legal P) (ht : t ∈ Set.Ioo 0 1) :
    Tendsto (fun p : ℕ × ℝ => ps p.1 (extend (f p.2) P))
      (atTop ×ˢ 𝓝 t) (𝓝 (extend G P t)) := by
  refine h.induct (by simp) ?_ ?_ ?_
  · intro w hw
    simp only [extend_word]
    obtain ⟨A,lt,hA⟩ := exists_between ht.2
    have hu : Usable w A := .inl ⟨(ht.1.trans lt).le,hA⟩
    exact joint (hw.uniform hu) (hw.continuousOn hu) (Icc_mem_nhds ht.1 lt)
  · intro _ _ h g; simp only [map_add,Pi.add_apply]; exact h.add g
  · intro _ h; simp only [map_neg,Pi.neg_apply]; exact h.neg

private theorem joint_deriv {F F' : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {d : ℝ}
    (h : ∀ᶠ s in 𝓝 t, ∀ k, HasDerivAt (F k) (F' k s) s)
    (hg : ∀ᶠ s in 𝓝 t, Tendsto (fun k => F k s) atTop (𝓝 (g s)))
    (hd : Tendsto (fun p : ℕ × ℝ => F' p.1 p.2) (atTop ×ˢ 𝓝 t) (𝓝 d)) :
    HasDerivAt g d t := by
  refine hasDerivAt_of_tendstoUniformlyOnFilter (f' := F') (g' := fun _ => d) ?_ ?_ hg
  · have hh : Tendsto (fun p : ℕ × ℝ => (d,F' p.1 p.2)) (atTop ×ˢ 𝓝 t)
        (uniformity ℝ) := tendsto_uniformity_iff_dist_tendsto_zero.mpr (by
          simpa using (tendsto_const_nhds (x := d)).dist hd)
    exact fun _ hU => hh hU
  · filter_upwards [tendsto_snd.eventually h] with p hp using hp p.1

theorem Legal.deriv (hw : Legal w) (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (G w)
      (t⁻¹ * extend G (del wx Y (word w)) t +
       (t-1)⁻¹ * extend G (del wy Y (word w)) t) t := by
  refine joint_deriv ((isOpen_Ioo.eventually_mem ht).mono (fun s hs => ps_has hw.ok hs)) ?_ ?_
  · filter_upwards [isOpen_Ioo.eventually_mem ht] with s hs using
      (hw.summable (.inl ⟨hs.1.le,hs.2⟩)).hasSum.tendsto_sum_nat
  · obtain ⟨A,lt,hA⟩ := exists_between ht.2
    have hu : Usable w A := .inl ⟨(ht.1.trans lt).le,hA⟩
    have hd := joint (hw.decay hu) continuousOn_const (Icc_mem_nhds ht.1 lt)
    have hc := (ld_continuous Y (head w)).continuousAt (isOpen_Ioo.mem_nhds ht)
    have sx := ((On.single hw).del_legal wx).ps_joint ht
    have sy := ((On.single hw).del_legal wy).ps_joint ht
    simpa only [Function.comp_apply,mul_zero,add_zero] using
      (((tendsto_snd.inv₀ ht.1.ne').mul sx).add
        (((tendsto_snd.sub_const 1).inv₀ (sub_ne_zero.mpr ht.2.ne)).mul sy)).add
        ((hc.tendsto.comp tendsto_snd).mul hd)

theorem On.deriv (h : On Legal P) (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (extend G P)
      (t⁻¹ * extend G (del wx Y P) t + (t-1)⁻¹ * extend G (del wy Y P) t) t := by
  refine h.induct ?_ ?_ ?_ ?_
  · simp
  · intro w hw; rw [extend_word]; exact hw.deriv ht
  · intro _ _ h g; simp only [map_add,Pi.add_apply,mul_add]
    rw [add_add_add_comm]; exact h.add g
  · intro _ h; simp only [map_neg,Pi.neg_apply,mul_neg,← neg_add]; exact h.neg

/-! ## Kernel -/

theorem del_sum {ι : Type*} (s : Finset ι) (p : ι → Weight) (l : Letter) (P : Poly) :
    del (∑ i ∈ s, p i) l P = ∑ i ∈ s, del (p i) l P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [del_zero]
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,del_add,ih]

private theorem wy_eq (s : Finset Letter) (a b : Letter) (ha : a ∈ s) (hb : b ∈ s) :
    wy a b = (∑ i ∈ (s.erase X).erase Y, pair Y i) a b := by
  simp only [Finset.sum_apply]
  cases a <;> cases b <;> simp [wy,pair,ha,hb]

theorem kernel_wx (h : P ∈ kernel Y) : del wx Y P ∈ kernel Y :=
  kernel_D h (by simp)

theorem kernel_wy (h : P ∈ kernel Y) : del wy Y P ∈ kernel Y := by
  obtain ⟨s,hx,hy,hs⟩ := finite_alphabet P
  rw [hs.del_congr_alphabet hx hy (wy_eq s),del_sum]
  exact (kernel Y).sum_mem fun _ hi => kernel_D h (mem_erase.mp hi).1

end Confluence

/-! ## Identification with KZ functions -/

open OAI.NumberTheory.Transcendence.Curves Filter Topology

namespace RegAt

open Polynomial
variable {f g : ℝ → ℂ} {x y : ℂ}

theorem add (h : RegAt f x) (h' : RegAt g y) :
    RegAt (f + g) (x + y) := by
  obtain ⟨p,hx,h⟩ := h
  obtain ⟨q,hy,h'⟩ := h'
  exact ⟨p+q,by simp [hx,hy],by simpa only [Pi.add_apply,eval_add,add_sub_add_comm,add_zero]
    using (h.add h')⟩

theorem const_mul (h : RegAt f x) (c : ℂ) :
    RegAt (fun t => c * f t) (c*x) := by
  obtain ⟨p,hx,h⟩ := h
  exact ⟨C c * p,by simp [hx], by simpa [mul_sub] using h.const_mul c⟩

theorem neg (h : RegAt f x) : RegAt (-f) (-x) := by
  simpa [Pi.neg_def] using h.const_mul (-1)

theorem of_tendsto (h : Tendsto f (𝓝[<] 1) (𝓝 x)) : RegAt f x :=
  ⟨C x,by simp,by simpa using h.sub_const x⟩

theorem add_error (h : RegAt f x) (he : Tendsto (g - f) (𝓝[<] 1) (𝓝 0)) :
    RegAt g x := by simpa using (of_tendsto he).add h

theorem congr (h : RegAt f x) (he : Set.EqOn f g (Set.Ioo 0 1)) : RegAt g x := by
  apply h.add_error
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  simp [he ht]

private theorem reg_zero_unique (h : RegAt 0 x) : x = 0 := by
  obtain ⟨p,hx,h⟩ := h
  let L (t : ℝ) : ℂ := Real.log (1-t)
  have hlim : Tendsto (fun t => p.eval (L t)) (𝓝[<] 1) (𝓝 0) := by simpa [L] using h.neg
  rcases le_or_gt p.degree 0 with hdeg|hdeg
  · rw [eq_C_of_degree_le_zero hdeg] at hx hlim
    simp at hx
    simp only [eval_C] at hlim
    exact hx.symm.trans (tendsto_nhds_unique tendsto_const_nhds hlim)
  · have sub : Tendsto (fun t : ℝ => 1-t) (𝓝[<] 1) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · rw [← sub_self (1:ℝ)]
        exact (tendsto_id'.mpr nhdsWithin_le_nhds).const_sub 1
      · filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.mpr (show t < 1 from ht)
    have norm_top : Tendsto (fun t => ‖L t‖) (𝓝[<] 1) atTop := by
      simp only [L,Complex.norm_real,Real.norm_eq_abs]
      exact tendsto_abs_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp sub)
    exact False.elim (hlim.norm.not_tendsto (disjoint_nhds_atTop _)
      (p.tendsto_norm_atTop hdeg norm_top))

theorem unique (h : RegAt f x) (h' : RegAt f y) : x = y :=
  sub_eq_zero.mp (reg_zero_unique (by simpa [sub_eq_add_neg] using h.add h'.neg))

end RegAt

theorem eq_path {f g : ℝ → ℂ} {x : ℂ}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 x)) (hg : Tendsto g (𝓝[>] 0) (𝓝 x))
    (h : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∃ d : ℂ, HasDerivAt f d t ∧ HasDerivAt g d t) :
    Set.EqOn f g (Set.Ioo 0 1) := by
  have hd (t) (ht : t ∈ Set.Ioo (0:ℝ) 1) : HasDerivAt (f-g) 0 t := by
    obtain ⟨d,hf,hg⟩ := h t ht
    simpa using hf.sub hg
  intro t ht
  suffices (f-g) t = x - x by simpa [sub_eq_zero] using this
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (hf.sub hg) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hd u hu).deriv) ht hs

open Confluence Letter

private theorem aux_deriv (b : Bool) (v : List Bool)
    (hv : (b :: v).getLast? ≠ some false) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (fun t => (G ((b :: v).map aux) t : ℂ))
      ((G (v.map aux) t : ℂ) / (t - if b then 1 else 0)) t := by
  have hm : Y ∉ aux b :: v.map aux := by
    change Y ∉ (b :: v).map aux
    intro h
    obtain ⟨a,_,e⟩ := List.mem_map.mp h
    cases a <;> cases e
  have hx : ∀ i j, i ≠ Y → j ≠ Y → wx i j = 0 :=
    fun i j hi hj => by simp [wx,pair,hi,hj]
  have hy : ∀ i j, i ≠ Y → j ≠ Y → wy i j = 0 := by
    intro i j hi hj
    cases i <;> cases j <;> first | rfl | contradiction
  have hd := (legal_aux hv).deriv ht
  rw [List.map_cons,del_missing hx (by simp) hm,del_missing hy (by simp) hm] at hd
  cases b <;> simpa [wx,pair,wy,aux,div_eq_mul_inv,mul_comm] using hd.ofReal_comp

variable {A : Words ℂ Bool} {F : List Bool → ℝ → ℂ} {v : List Bool}

theorem IsKZPath.aux_eq (h : IsKZPath A F) (hv : v.getLast? ≠ some false) :
    Set.EqOn (F v) (fun t => (G (v.map aux) t : ℂ)) (Set.Ioo 0 1) := by
  induction v with
  | nil => exact fun t ht => by simp [h.nil ht]
  | cons b v ih =>
    have he : (b :: v).getLast? = some true := by simpa [List.getLast?_cons] using hv
    have hp : ¬IsPure ((b :: v).map aux) :=
      fun hp => hp 0 (List.mem_map.mpr ⟨true,List.mem_of_getLast? he,rfl⟩)
    apply eq_path (h.at_zero _ he)
    · simpa only [Complex.ofReal_zero,G_at_zero hp] using (legal_aux hv).at_zero.ofReal
    intro t ht
    have hv' : v.getLast? ≠ some false :=
      fun e => hv (by simp [List.getLast?_cons,e])
    exact ⟨_,h.deriv _ _ ht,by rw [ih hv' ht]; exact aux_deriv b v hv ht⟩

theorem IsKZ.reg_aux (h : IsKZ A) (hv : v.getLast? ≠ some false) :
    RegAt (fun t => (G (v.map aux) t : ℂ)) (A v) := by
  obtain ⟨F,hF⟩ := h.path
  exact (hF.regularize v).congr (hF.aux_eq hv)

theorem IsKZ.reg_safe (h : IsKZ A) {w : W} (hw : Legal w) (hs : Safe w) :
    RegAt (fun t => (G w t : ℂ)) (A (w.map merge)) := by
  apply (h.reg_aux (endOK_merge.mpr hw.ok)).add_error
  simpa [Pi.sub_def,merged] using (hs.merger hw).ofReal

theorem IsKZ.aux_value (h : IsKZ A) (hv : v.getLast? ≠ some false)
    (hh : v.head? ≠ some true) :
    A v = (G (v.map aux) 1 : ℂ) := by
  apply (h.reg_aux hv).unique
  exact RegAt.of_tendsto ((legal_aux hv).at_one (by
    rw [List.head?_map]
    cases e : v.head? with
    | none => rfl
    | some b =>
      cases b
      · rfl
      · exact (hh e).elim)).ofReal

theorem IsKZ.pure_value (h : IsKZ A) {w : W} (hw : Legal w) (hp : IsPure w) :
    A (w.map merge) = (G w 0 : ℂ) := by
  have hs : Safe w := by
    cases w with
    | nil => trivial
    | cons a w =>
      rcases hp.base (List.mem_cons_self (a := a)) with rfl|rfl
      · trivial
      · exact (hw.first rfl).elim
  apply (h.reg_safe hw hs).unique
  have e (t : ℝ) : G w t = G w 0 := by
    exact tsum_congr fun n => (hp.f_invariant t n).trans (hp.f_invariant 0 n).symm
  exact RegAt.of_tendsto (tendsto_const_nhds.congr fun t => congrArg _ (e t).symm)

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
