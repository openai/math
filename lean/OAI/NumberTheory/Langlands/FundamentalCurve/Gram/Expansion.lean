module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gram.Calibrated

/-!
# Doubling the signed moment bound

Pure probability calculation, two independent copies. The budget expression
(after sign averaging) has an exact recursion. For streamlined expansion,
extend integration algebraically to any random variables; its iterated product
still agrees with integration whenever integrable.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Gram

open Filter Set MeasureTheory

namespace Expansion

variable {Ω : Type}

abbrev Mean (Ω : Type) := (Ω → ℝ) →ₗ[ℝ] ℝ

def sq (m : Mean Ω) : Mean (Ω × Ω) where
  toFun f := m (fun x => m (fun y => f (x,y)))
  map_add' f g := by
    rw [← map_add]
    congr 1; ext x
    exact m.map_add (fun y => f (x,y)) (fun y => g (x,y))
  map_smul' r f := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1; ext x
    exact m.map_smul r (fun y => f (x,y))

section Integral

variable [MeasurableSpace Ω] (μ : Measure Ω)

def ExtendsIntegral (m : Mean Ω) :=
  ∀ f, Integrable f μ → m f = ∫ x, f x ∂μ

theorem exists_mean : ∃ m, ExtendsIntegral μ m := by
  let V : Submodule ℝ (Ω → ℝ) := {
    carrier := {f | Integrable f μ}
    zero_mem' := integrable_zero _ _ _
    add_mem' := Integrable.add
    smul_mem' := fun r _ h => Integrable.smul r h }
  let L : V →ₗ[ℝ] ℝ := {
    toFun := fun f => ∫ x, f.val x ∂μ
    map_add' := fun f g => integral_add f.property g.property
    map_smul' := fun r f => integral_smul r f.val }
  obtain ⟨m,h⟩ := L.exists_extend
  exact ⟨m, fun f hf => DFunLike.congr_fun h ⟨f,hf⟩⟩

theorem extends_sq [SFinite μ] {m} (h : ExtendsIntegral μ m) :
    ExtendsIntegral (μ.prod μ) (sq m) := by
  intro f hf
  let g x := m (fun y => f (x,y))
  have ha : g =ᵐ[μ] (fun x => ∫ y, f (x,y) ∂μ) :=
    hf.prod_right_ae.mono fun _ hx => h _ hx
  change m g = _
  rw [integral_prod f hf, h g (hf.integral_prod_left.congr ha.symm)]
  exact integral_congr_ae ha

end Integral

def l (f : Ω → ℝ) : Ω × Ω → ℝ := f ∘ Prod.fst

def r (f : Ω → ℝ) : Ω × Ω → ℝ := f ∘ Prod.snd

def up (f : Ω → ℝ) := l f + r f

theorem split_sq (m : Mean Ω) (f g) :
    sq m (l f * r g) = m f * m g := by
  change m (fun x => m ((f x) • g)) = _
  simp_rw [map_smul]
  rw [mul_comm, ← smul_eq_mul, ← map_smul]
  exact congrArg m (funext fun _ => mul_comm _ _)

private theorem expand (m : Mean Ω) (x y p q) :
    sq m (up x * up y * (l p * r q)) =
      m (x * y * p) * m q + m p * m (x * y * q) +
        m (x * p) * m (y * q) + m (y * p) * m (x * q) := by
  rw [show up x * up y * (l p * r q) =
      l (x * y * p) * r q + l p * r (x * y * q) +
        l (x * p) * r (y * q) + l (y * p) * r (x * q) by
    ext
    simp only [up, l, r, Pi.mul_apply, Pi.add_apply, Function.comp_apply]
    ring]
  simp only [map_add, split_sq]

variable {m : Mean Ω}

private theorem cubic (h : m 1 = 1) (x y p) (hx : m x = 0) (hy : m y = 0) :
    sq m (up x * up y * up p) = 2 * m (x * y * p) + 2 * m (x * y) * m p := by
  rw [show up p = l p * r 1 + l 1 * r p by ext; simp [up,l,r],
    mul_add, map_add, expand, expand]
  simp only [mul_one, h, hx, hy]
  ring

private theorem quartic (h : m 1 = 1) (x y p q)
    (hx : m x = 0) (hy : m y = 0) (hp : m p = 0) (hq : m q = 0) :
    sq m (up x * up y * (up p * up q)) =
      2 * (m (x*y*(p*q)) + m (x*y)*m (p*q) + m (x*p)*m (y*q) + m (x*q)*m (y*p)) := by
  rw [show up p * up q = up (p*q) + (l p * r q + l q * r p) by
    ext
    simp only [up,l,r,Pi.mul_apply,Pi.add_apply,Function.comp_apply]
    ring]
  simp only [mul_add, map_add, cubic h x y _ hx hy, expand, hp, hq]
  ring

private def expn (β : ℝ) (x y : Fin 3 → Ω → ℝ) (u : Ω → ℝ) : Ω → ℝ :=
  (x 0*y 0 + x 1*y 1 + (2*β) • (x 2*y 2))*u -
    (x 0*x 1 - β • (x 2*x 2))*(y 0*y 1 - y 2*y 2)

private theorem sq_expn (β c : ℝ) (h : m 1 = 1)
    (x y : Fin 3 → Ω → ℝ) (u)
    (hx : ∀ i, m (x i) = 0) (hy : ∀ i, m (y i) = 0)
    (hu : m u = c)
    (hd : m (y 0*y 1) = m (y 2*y 2))
    (hc : ∀ i j, m (x i*y j) = if i ≠ j then 0 else if i = 2 then c/2 else c) :
    sq m (expn β (fun i => up (x i)) (fun i => up (y i)) (up u)) =
      2 * m (expn β x y u) + (2+β) * c^2 := by
  unfold expn
  simp only [add_mul, sub_mul, mul_sub, smul_mul_assoc, map_add, map_sub, map_smul,
    cubic h _ _ _ (hx _) (hy _), quartic h _ _ _ _ (hx _) (hx _) (hy _) (hy _),
    hu, hd, hc, smul_eq_mul]
  simp +decide only [↓reduceIte]
  ring

def pay (β : ℝ) (g T : Triple) (v : ℝ) : ℝ :=
  v * bracket β g T - form 1 T * form β g

private theorem expn_eq (β) (g T : Ω → Triple) (v : Ω → ℝ) :
    (fun w => pay β (g w) (T w) (v w)) =
      expn β (fun i w => g w i) (fun i w => T w i) v := by
  ext
  simp only [expn,pay,bracket,form,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    Pi.mul_apply,smul_eq_mul]
  ring

theorem doubling [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {c : ℝ} (β : ℝ) {g T : Ω → Triple} (h : Calibrated c μ g T)
    {v : Ω → ℝ} (iv : Integrable v μ) (hv : (∫ x, v x ∂μ) = c)
    (ia : Integrable (fun w => pay β (g w) (T w) (v w)) μ)
    (ib : Integrable (fun w : Ω × Ω =>
      pay β (g w.1 + g w.2) (T w.1 + T w.2) (v w.1 + v w.2)) (μ.prod μ)) :
    (∫ w, pay β (g w.1 + g w.2) (T w.1 + T w.2) (v w.1 + v w.2) ∂(μ.prod μ)) =
    2 * (∫ w, pay β (g w) (T w) (v w) ∂μ) + (2+β) * c^2 := by
  obtain ⟨m,hm⟩ := exists_mean μ
  rw [← hm _ ia, ← extends_sq μ hm _ ib, expn_eq β g T v,
    expn_eq β (fun w : Ω × Ω => g w.1 + g w.2) (fun w => T w.1 + T w.2)
      (fun w => v w.1 + v w.2)]
  refine sq_expn (m := m) β c ?_ (fun i w => g w i) (fun i w => T w i) v ?_ ?_ ?_ ?_ ?_
  · rw [hm 1 (integrable_const 1)]
    simp
  · exact fun i => (hm _ ((h.second_g i).integrable (by norm_num))).trans (h.mean_g i)
  · exact fun i => (hm _ ((h.memLp_T 2 i).integrable (by norm_num))).trans (h.mean_T i)
  · exact (hm _ iv).trans hv
  · have := h.det
    rw [integral_det (h.memLp_T 2)] at this
    rw [hm _ ((h.memLp_T 2 0).integrable_mul (h.memLp_T 2 1)),
      hm _ ((h.memLp_T 2 2).integrable_mul (h.memLp_T 2 2))]
    exact sub_eq_zero.mp this
  · exact fun i j =>
      (hm _ ((h.second_g i).integrable_mul (h.memLp_T 2 j))).trans (h.covar i j)


theorem pay_integrable [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {c : ℝ} (β : ℝ) {g T : Ω → Triple} (h : Calibrated c μ g T)
    {v : Ω → ℝ} (iv : MemLp v 2 μ) :
    Integrable (fun w => pay β (g w) (T w) (v w)) μ := by
  have X := h.second_g
  have Y := h.memLp_T ⊤
  have prod_g (i j) : MemLp (fun w => g w i * g w j) 1 μ := (X i).fun_mul (X j)
  have prod_T (i j) : MemLp (fun w => T w i * T w j) ⊤ μ := (Y i).fun_mul (Y j)
  have mix (i) : MemLp (fun w => g w i * T w i) 2 μ := (X i).fun_mul (Y i)
  have br : MemLp (fun w => bracket β (g w) (T w)) 2 μ := by
    simp only [bracket, mul_assoc]
    exact ((mix 0).add (mix 1)).add (((mix 2).const_mul β).const_mul 2)
  have fg : MemLp (fun w => form β (g w)) 1 μ := by
    simp only [form, pow_two]
    exact (prod_g 0 1).sub ((prod_g 2 2).const_mul β)
  have ft : MemLp (fun w => form 1 (T w)) ⊤ μ := by
    simp only [form, pow_two,one_mul]
    exact (prod_T 0 1).sub (prod_T 2 2)
  exact (iv.integrable_mul br).sub (ft.integrable_mul fg)

end Expansion

end OAI.NumberTheory.Langlands.FundamentalCurve.Gram
