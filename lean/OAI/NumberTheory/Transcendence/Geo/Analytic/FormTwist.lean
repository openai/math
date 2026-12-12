module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormChart
public import OAI.NumberTheory.Transcendence.Geo.Analytic.ExtType

/-! # Hodge bigrading of smooth forms

On complex manifolds, twisting and projection to holomorphic degree
are intrinsically defined by testing on holomorphic plots.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff
open Wirtinger
open Complex (I)
open scoped ComplexConjugate QuickTower

theorem RegAt.isPlus_fderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [FiniteDimensional ℝ E] [Plots E] [IsHolModel E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [Plots F] [IsHolModel F]
    {f : E → F} {x : E} (h : HolAt f x) : IsPlus (fderiv ℝ f x) :=
  letI : FiniteDimensional ℂ E := .of_restrictScalars_finite ℝ _ _
  Wirtinger.isPlus_fderiv h.analyticAt.differentiableAt

open OAI.NumberTheory.Transcendence.Analytic
namespace Form

variable {X : Type*} [TopologicalSpace X] [Plots X] [CManifold X]
  {Y : Type*} [TopologicalSpace Y] [Plots Y] [CManifold Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [FiniteDimensional ℝ E] [Plots E] [IsHolModel E]
  {U U' : Opens X} {V : Opens Y} {P : E → X} {t : E}

theorem ext_hol {α β : Form X U}
    (h : ∀ n (q : Cn n → X) s, HolAt q s → Tests U q s → α.eval q s = β.eval q s) :
    α = β :=
  ext_chart fun n e s hs => h n e.symm s (e.symm_regAt hs.1) (e.tests_imageOpen hs)

/-- A variant avoiding concrete spaces in elaboration. -/
theorem ext_hol' {α β : Form X U}
    (h : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [FiniteDimensional ℝ E] [Plots E] [IsHolModel E]
    {q : E → X} {s : E}, HolAt q s → Tests U q s → α.eval q s = β.eval q s) :
    α = β :=
  ext_hol fun _ _ _ => h

theorem eqAt_of_hol {α : Form X U} {β : Form X U'} {x : X}
    (h : ∀ n (q : Cn n → X) s, q s = x → HolAt q s → α.eval q s = β.eval q s) :
    α.EqAt β x := by
  obtain ⟨n,e,hx⟩ := CManifold.exists_dim x
  exact (eqAt_chart e hx).mpr (h n e.symm _ (e.left_inv hx) (e.symm_regAt (e.map_source hx)))

section
variable (T : ∀ n, Ext (Cn n) →L[ℝ] Ext (Cn n))
  (hT : ∀ m n (g : Cn m →L[ℝ] Cn n), IsPlus g →
    ∀ x, T m (Ext.pull g x) = Ext.pull g (T n x))

/-- Define an operation on forms pointwise by testing on holomorphic plots. -/
def holPointwise (α : Form X U) : Form X U :=
  ofChart (fun n e y => T n (α.eval e.symm y))
    { smooth := fun e _ hy => (smoothAt_clm _).comp (α.smoothOn_chart e hy)
      agree := by
        intro m n e e' x h h' hx
        have he := ((e'.regAt (by rwa [e.left_inv h])).comp (e.symm_regAt (e.map_source h)))
        rw [α.eval_chart_change e e' h h', hT _ _ _ he.isPlus_fderiv] }

theorem eval_holPointwise (α : Form X U) (S : Ext E → Ext E) (h0 : S 0 = 0)
    (hS : ∀ n (g : E →L[ℝ] Cn n), IsPlus g → ∀ x, S (Ext.pull g x) = Ext.pull g (T n x))
    (hp : HolAt P t) :
    (holPointwise T hT α).eval P t = S (α.eval P t) := by
  by_cases ht : Tests U P t
  · obtain ⟨n,e,he⟩ := CManifold.exists_dim (P t)
    rw [eval_of_chart _ e he ht.smoothAt, α.eval_of_chart e he ht.smoothAt,
      hS _ _ ((e.regAt he).comp hp).isPlus_fderiv, holPointwise,
      eval_ofChart e (e.mapsTo_imageOpen he ht.mem)]
  · rw [eval_invalid _ ht, eval_invalid _ ht, h0]

end

private def twist' (c d : ℂ) : Form X U → Form X U :=
  holPointwise (fun _ => asCLM (Ext.twist c d))
    (fun _ _ _ h x => by simp [Ext.twist_pull h])

private theorem eval_twist' (c d : ℂ) (α : Form X U) (hp : HolAt P t) :
    (twist' c d α).eval P t = Ext.twist c d (α.eval P t) :=
  eval_holPointwise (fun _ => asCLM (Ext.twist c d))
    (fun _ _ _ h x => by simp [Ext.twist_pull h]) α _ (map_zero _)
    (fun _ _ h x => by simp [Ext.twist_pull h]) hp

/-- Twisting on smooth forms. -/
def twist (c d : ℂ) : Form X U →ₐ[ℂ] Form X U where
  toFun := twist' c d
  map_add' _ _ := ext_hol' fun h _ => by simp [eval_twist' c d _ h]
  map_zero' := ext_hol' fun h _ => by simp [eval_twist' _ _ _ h]
  map_mul' _ _ := ext_hol' fun h _ => by simp [eval_twist' _ _ _ h]
  map_one' := ext_hol' fun h ht => by simp [eval_twist' _ _ _ h, ht]
  commutes' _ := ext_hol' fun h ht => by simp [eval_twist' _ _ _ h, ht]

theorem eval_twist (c d : ℂ) (α : Form X U) (hp : HolAt P t) :
    (twist c d α).eval P t = Ext.twist c d (α.eval P t) :=
  eval_twist' c d α hp

theorem EqAt.twist {α : Form X U} {β : Form X U'} {x : X} (h : α.EqAt β x) (c d : ℂ) :
    (twist c d α).EqAt (twist c d β) x := by
  refine eqAt_of_hol fun _ _ _ e hp => ?_
  rw [eval_twist c d _ hp, eval_twist c d _ hp, h e hp.smoothAt]

theorem twist_pull {f : X → Y} {hf : SmoothOn f U} {mf : MapsTo f U V}
    (h : HolOn f U) (c d : ℂ) (b : Form Y V) :
    twist c d (pull f hf mf b) = pull f hf mf (twist c d b) := by
  refine ext_hol' fun hp ht => ?_
  rw [eval_twist c d _ hp, eval_pull ht, eval_pull ht, eval_twist c d _ ((h ht.mem).comp hp)]

theorem twist_restr (c d : ℂ) (le : U ≤ U') (b : Form X U') :
    twist c d (restr le b) = restr le (twist c d b) := twist_pull regOn_id c d b

private def hproj' (p : ℤ) : Form X U → Form X U :=
  holPointwise (fun _ => asCLM (Ext.hproj p))
    (fun _ _ _ h x => by simp [Ext.hproj_pull h])

private theorem eval_hproj' (p : ℤ) (α : Form X U) (hp : HolAt P t) :
    (hproj' p α).eval P t = Ext.hproj p (α.eval P t) :=
  eval_holPointwise (fun _ => asCLM (Ext.hproj p))
    (fun _ _ _ h x => by simp [Ext.hproj_pull h]) α _ (map_zero _)
    (fun _ _ h x => by simp [Ext.hproj_pull h]) hp

/-- Projection onto holomorphic degree. -/
def hproj (p : ℤ) : Form X U →ₗ[ℂ] Form X U where
  toFun := hproj' p
  map_add' _ _ := ext_hol' fun h _ => by simp [eval_hproj' p _ h]
  map_smul' _ _ := ext_hol' fun h _ => by simp [eval_hproj' _ _ h]

theorem eval_hproj (p : ℤ) (α : Form X U) (hp : HolAt P t) :
    (hproj p α).eval P t = Ext.hproj p (α.eval P t) :=
  eval_hproj' p α hp

theorem EqAt.hproj {α : Form X U} {β : Form X U'} {x : X} (h : α.EqAt β x) (p : ℤ) :
    (hproj p α).EqAt (hproj p β) x := by
  refine eqAt_of_hol fun _ _ _ e hp => ?_
  rw [eval_hproj p _ hp, eval_hproj p _ hp, h e hp.smoothAt]

theorem hproj_pull {f : X → Y} {hf : SmoothOn f U} {mf : MapsTo f U V}
    (h : HolOn f U) (p : ℤ) (b : Form Y V) :
    hproj p (pull f hf mf b) = pull f hf mf (hproj p b) := by
  refine ext_hol' fun hp ht => ?_
  rw [eval_hproj p _ hp, eval_pull ht, eval_pull ht, eval_hproj p _ ((h ht.mem).comp hp)]

theorem hproj_restr (p : ℤ) (le : U ≤ U') (b : Form X U') :
    hproj p (restr le b) = restr le (hproj p b) := hproj_pull regOn_id p b

theorem twist_diag (c : ℂ) : twist (U := U) c c = scale c :=
  DFunLike.ext _ _ fun _ => ext_hol' fun h _ => by rw [eval_twist _ _ _ h, eval_scale, Ext.twist_diag]

@[simp] theorem twist_one_one (x : Form X U) : twist 1 1 x = x := by simp [twist_diag]

@[simp] theorem twist_twist (c d c' d' : ℂ) (x : Form X U) :
    twist c d (twist c' d' x) = twist (c * c') (d * d') x :=
  ext_hol' fun h _ => by
    simp only [eval_twist _ _ _ h]
    exact Ext.twist_twist ..

theorem twist_comm (c d c' d' : ℂ) (x : Form X U) :
    twist c d (twist c' d' x) = twist c' d' (twist c d x) :=
  ext_hol' fun h _ => by
    simp only [eval_twist _ _ _ h]
    exact Ext.twist_comm ..

theorem scale_twist (a c d : ℂ) (x : Form X U) :
    scale a (twist c d x) = twist c d (scale a x) :=
  ext_hol' fun h _ => by
    simp only [eval_twist _ _ _ h, eval_scale]
    exact Ext.scale_twist ..

theorem sign_twist (c d : ℂ) (x : Form X U) :
    sign (twist c d x) = twist c d (sign x) :=
  ext_hol' fun h _ => by
    simp only [eval_twist _ _ _ h, eval_sign]
    exact Ext.sign_twist ..

theorem proj_twist (n : ℤ) (c d : ℂ) (x : Form X U) :
    proj n (twist c d x) = twist c d (proj n x) :=
  ext_hol' fun h _ => by
    simp only [eval_twist _ _ _ h, eval_proj]
    exact Ext.proj_twist ..

theorem bar_twist (c d : ℂ) (x : Form X U) :
    bar (twist c d x) = twist (conj d) (conj c) (bar x) :=
  ext_hol' fun h _ => by
    simp only [eval_twist _ _ _ h, eval_bar]
    exact Ext.bar_twist ..

theorem hproj_twist (p : ℤ) (c d : ℂ) (x : Form X U) :
    hproj p (twist c d x) = twist c d (hproj p x) :=
  ext_hol' fun h _ => by
    simp only [eval_twist _ _ _ h, eval_hproj _ _ h]
    exact Ext.hproj_twist ..

theorem hproj_scale (p : ℤ) (c : ℂ) (x : Form X U) :
    hproj p (scale c x) = scale c (hproj p x) :=
  ext_hol' fun h _ => by
    simp only [eval_hproj _ _ h, eval_scale]
    exact Ext.hproj_scale ..

theorem hproj_sign (p : ℤ) (x : Form X U) : hproj p (sign x) = sign (hproj p x) :=
  ext_hol' fun h _ => by
    simp only [eval_hproj _ _ h, eval_sign]
    exact Ext.hproj_sign ..

theorem proj_hproj (n p : ℤ) (x : Form X U) :
    proj n (hproj p x) = hproj p (proj n x) :=
  ext_hol' fun h _ => by
    simp only [eval_hproj _ _ h, eval_proj]
    exact Ext.proj_hproj ..

theorem twist_bar (c d : ℂ) (x : Form X U) :
    twist c d (bar x) = bar (twist (conj d) (conj c) x) :=
  ext_hol' fun h _ => by
    simp only [eval_twist _ _ _ h, eval_bar]
    exact Ext.twist_bar ..

theorem twist_zero_one (x : Form X U) : twist 0 1 x = hproj 0 x :=
  ext_hol' fun h _ => by
    simp only [eval_twist _ _ _ h, eval_hproj _ _ h]
    exact Ext.twist_zero_one ..

/-- Weil operator, acting by i^(p-q). -/
@[expose] def weil : Form X U →ₐ[ℂ] Form X U := twist I (-I)

theorem eval_weil (x : Form X U) (hp : HolAt P t) : (weil x).eval P t = Ext.weil (x.eval P t) :=
  eval_twist _ _ _ hp

theorem bar_weil (x : Form X U) : bar (weil x) = weil (bar x) := by simp [weil, bar_twist]

@[simp] theorem weil_weil (x : Form X U) : weil (weil x) = sign x := by
  simp [weil, twist_diag, sign]

/-- Holomorphic degree. -/
@[expose] def HasHDeg (x : Form X U) (p : ℤ) : Prop :=
  twist 2 1 x = (2 : ℂ) ^ p • x

/-- Bidegree (holomorphic, antiholomorphic). -/
structure HasType (x : Form X U) (p q : ℤ) : Prop where
  deg : HasDeg x (p + q)
  hdeg : HasHDeg x p

variable {x y : Form X U} {m n p q r s : ℤ}

theorem hasHDeg_algebraMap (c : ℂ) : HasHDeg (algebraMap ℂ (Form X U) c) 0 := by simp [HasHDeg]

@[simp] theorem hasHDeg_zero (n : ℤ) : HasHDeg (0 : Form X U) n := by simp [HasHDeg]
theorem hasHDeg_one : HasHDeg (1 : Form X U) 0 := by simp [HasHDeg]

theorem HasHDeg.add (hx : HasHDeg x n) (hy : HasHDeg y n) : HasHDeg (x + y) n := by
  unfold HasHDeg at *
  rw [map_add, hx, hy, smul_add]

theorem HasHDeg.neg (hx : HasHDeg x n) : HasHDeg (-x) n := by
  unfold HasHDeg at *
  rw [map_neg, hx, smul_neg]

theorem HasHDeg.sub (hx : HasHDeg x n) (hy : HasHDeg y n) : HasHDeg (x - y) n :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

theorem HasHDeg.smul (hx : HasHDeg x n) (c : ℂ) : HasHDeg (c • x) n := by
  unfold HasHDeg at *
  rw [map_smul, hx, smul_comm]

theorem HasHDeg.mul (hx : HasHDeg x m) (hy : HasHDeg y n) : HasHDeg (x * y) (m+n) := by
  unfold HasHDeg at *
  rw [map_mul, hx, hy, smul_mul_smul_comm, zpow_add₀ (by norm_num)]

theorem HasHDeg.pow (hx : HasHDeg x n) (k : ℕ) : HasHDeg (x^k) (k * n) := by
  induction k with
  | zero => simpa using (hasHDeg_one (U := U))
  | succ k h =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact h.mul hx

theorem HasDeg.twist (hx : HasDeg x n) (c d : ℂ) : HasDeg (twist c d x) n := by
  unfold HasDeg at *
  rw [scale_twist, hx, map_smul]

theorem HasHDeg.twist (hx : HasHDeg x p) (c d : ℂ) : HasHDeg (twist c d x) p := by
  unfold HasHDeg at *
  rw [twist_comm, hx, map_smul]

theorem HasHDeg.scale (hx : HasHDeg x p) (c : ℂ) : HasHDeg (scale c x) p := by
  rw [← twist_diag]
  exact hx.twist _ _

theorem HasHDeg.sign (hx : HasHDeg x p) : HasHDeg (sign x) p := hx.scale _

@[expose] def hpiece (n : ℤ) : Submodule ℂ (Form X U) where
  carrier := {x | HasHDeg x n}
  add_mem' := HasHDeg.add
  smul_mem' c _ h := HasHDeg.smul h c
  zero_mem' := hasHDeg_zero _

@[simp] theorem mem_hpiece : x ∈ hpiece n ↔ HasHDeg x n := Iff.rfl

theorem hasHDeg_sum {I : Type*} {s : Finset I} {f : I → Form X U} (h : ∀ i ∈ s, HasHDeg (f i) n) :
    HasHDeg (∑ i ∈ s, f i) n := (hpiece n).sum_mem h

theorem hasType_iff : HasType x p q ↔ HasDeg x (p+q) ∧ HasHDeg x p :=
  ⟨fun h => ⟨h.deg,h.hdeg⟩, fun h => ⟨h.1,h.2⟩⟩

theorem HasDeg.type (hx : HasDeg x n) (hp : HasHDeg x p) : HasType x p (n-p) :=
  ⟨by rwa [add_sub_cancel],hp⟩

@[simp] theorem hasType_zero (p q : ℤ) : HasType (0 : Form X U) p q := ⟨hasDeg_zero _, hasHDeg_zero _⟩
theorem hasType_one : HasType (1 : Form X U) 0 0 := ⟨hasDeg_one, hasHDeg_one⟩
theorem hasType_algebraMap (c : ℂ) : HasType (algebraMap ℂ (Form X U) c) 0 0 :=
  ⟨hasDeg_algebraMap _, hasHDeg_algebraMap _⟩

theorem HasType.add (hx : HasType x p q) (hy : HasType y p q) : HasType (x + y) p q :=
  ⟨hx.deg.add hy.deg, hx.hdeg.add hy.hdeg⟩

theorem HasType.neg (hx : HasType x p q) : HasType (-x) p q :=
  ⟨hx.deg.neg, hx.hdeg.neg⟩

theorem HasType.sub (hx : HasType x p q) (hy : HasType y p q) : HasType (x - y) p q :=
  ⟨hx.deg.sub hy.deg, hx.hdeg.sub hy.hdeg⟩

theorem HasType.smul (hx : HasType x p q) (c : ℂ) : HasType (c • x) p q :=
  ⟨hx.deg.smul _, hx.hdeg.smul _⟩

theorem HasType.twist (hx : HasType x p q) (c d : ℂ) : HasType (twist c d x) p q :=
  ⟨hx.deg.twist _ _, hx.hdeg.twist _ _⟩

theorem HasType.scale (hx : HasType x p q) (c : ℂ) : HasType (scale c x) p q :=
  ⟨hx.deg.scale _, hx.hdeg.scale _⟩

theorem HasType.sign (hx : HasType x p q) : HasType (sign x) p q :=
  ⟨hx.deg.sign, hx.hdeg.sign⟩

theorem HasType.mul (hx : HasType x p q) (hy : HasType y r s) :
    HasType (x * y) (p+r) (q+s) :=
  ⟨by rw [add_add_add_comm]; exact hx.deg.mul hy.deg, hx.hdeg.mul hy.hdeg⟩

theorem HasType.pow (hx : HasType x p q) (k : ℕ) : HasType (x^k) (k * p) (k * q) :=
  ⟨by rw [← mul_add]; exact hx.deg.pow k, hx.hdeg.pow k⟩

@[expose] def bipiece (p q : ℤ) : Submodule ℂ (Form X U) where
  carrier := {x | HasType x p q}
  add_mem' := HasType.add
  smul_mem' c _ h := HasType.smul h c
  zero_mem' := hasType_zero _ _

@[simp] theorem mem_bipiece : x ∈ bipiece p q ↔ HasType x p q := Iff.rfl

theorem hasType_sum {J : Type*} {s : Finset J} {f : J → Form X U} (h : ∀ i ∈ s, HasType (f i) p q) :
    HasType (∑ i ∈ s, f i) p q := (bipiece p q).sum_mem h

theorem HasHDeg.eval (hx : HasHDeg x p) (hp : HolAt P t) :
    (x.eval P t).HasHDeg p := by
  unfold HasHDeg at hx
  rw [Ext.HasHDeg, ← eval_twist _ _ _ hp, hx, eval_smul]

theorem HasType.eval (hx : HasType x p q) (hp : HolAt P t) :
    (x.eval P t).HasType p q :=
  ⟨hx.deg.eval .., hx.hdeg.eval hp⟩

theorem hasHDeg_of_chart
    (h : ∀ n (e : Chart X (Cn n)) y, y ∈ e.imageOpen U → (x.eval e.symm y).HasHDeg p) :
    HasHDeg x p := by
  unfold HasHDeg
  refine ext_chart fun n e y hy => ?_
  rw [eval_twist _ _ _ (e.symm_regAt hy.1), eval_smul]
  exact h n e y hy

theorem hasType_of_chart
    (h : ∀ n (e : Chart X (Cn n)) y, y ∈ e.imageOpen U → (x.eval e.symm y).HasType p q) :
    HasType x p q :=
  ⟨hasDeg_of_chart (fun n e y hy => (h n e y hy).deg),
   hasHDeg_of_chart (fun n e y hy => (h n e y hy).hdeg)⟩

theorem HasDeg.type_zero (hx : HasDeg x 0) : HasType x 0 0 :=
  hasType_of_chart fun _ _ _ _ => (hx.eval _ _).type_zero

theorem HasHDeg.pull {f : X → Y} {b : Form Y V} (hx : HasHDeg b p)
    (hf : HolOn f U) (mf : MapsTo f U V) :
    HasHDeg (pull f hf.smoothOn mf b) p := by
  unfold HasHDeg at *
  rw [twist_pull hf, hx, map_smul]

theorem HasType.pull {f : X → Y} {b : Form Y V} (hx : HasType b p q)
    (hf : HolOn f U) (mf : MapsTo f U V) :
    HasType (pull f hf.smoothOn mf b) p q :=
  ⟨hx.deg.pull _ _, hx.hdeg.pull hf mf⟩

theorem HasHDeg.restr {b : Form X U'} (hx : HasHDeg b p) (le : U ≤ U') :
    HasHDeg (restr le b) p := hx.pull regOn_id _

theorem HasType.restr {b : Form X U'} (hx : HasType b p q) (le : U ≤ U') :
    HasType (restr le b) p q := hx.pull regOn_id _

theorem hasHDeg_hproj (p : ℤ) (x : Form X U) : HasHDeg (hproj p x) p := by
  unfold HasHDeg
  refine ext_hol' fun h _ => ?_
  simp only [eval_twist _ _ _ h, eval_hproj _ _ h, eval_smul]
  exact Ext.hasHDeg_hproj ..

theorem HasHDeg.hproj_eq (hx : HasHDeg x m) (n : ℤ) :
    hproj n x = if n = m then x else 0 := by
  refine ext_hol' fun h _ => ?_
  rw [eval_hproj _ _ h, (hx.eval h).hproj_eq]
  split
  · rfl
  · simp

theorem HasHDeg.hproj_self (hx : HasHDeg x n) : hproj n x = x := by rw [hx.hproj_eq, ite_eq_left rfl]

theorem hproj_eq_self_iff : hproj n x = x ↔ HasHDeg x n :=
  ⟨fun h => h ▸ hasHDeg_hproj n x, fun h => h.hproj_self⟩

theorem hproj_hproj (m n : ℤ) (x : Form X U) :
    hproj m (hproj n x) = if m = n then hproj n x else 0 :=
  (hasHDeg_hproj _ _).hproj_eq _

theorem HasHDeg.unique (hx : HasHDeg x m) (hy : HasHDeg x n) (h : x ≠ 0) : m = n := by
  by_contra ne
  exact h (hx.hproj_self.symm.trans <| (hy.hproj_eq m).trans (ite_eq_right ne))

theorem HasType.unique (hx : HasType x p q) (hy : HasType x r s) (h : x ≠ 0) :
    p = r ∧ q = s := by
  have := hx.hdeg.unique hy.hdeg h
  have := hx.deg.unique hy.deg h
  omega

theorem HasHDeg.hproj_mul_right (hx : HasHDeg x n) (m : ℤ) (y : Form X U) :
    hproj m (x * y) = x * hproj (m-n) y :=
  ext_hol' fun h _ => by simp [eval_hproj _ _ h, (hx.eval h).hproj_mul_right]

theorem HasHDeg.hproj_mul_left (hy : HasHDeg y n) (m : ℤ) (x : Form X U) :
    hproj m (x * y) = hproj (m-n) x * y :=
  ext_hol' fun h _ => by simp [eval_hproj _ _ h, (hy.eval h).hproj_mul_left]

theorem HasHDeg.proj (hx : HasHDeg x p) (n : ℤ) : HasHDeg (proj n x) p := by
  unfold HasHDeg at *
  rw [← proj_twist, hx, map_smul]

theorem HasDeg.hproj (hx : HasDeg x n) (p : ℤ) : HasDeg (hproj p x) n := by
  rw [← proj_eq_self_iff, proj_hproj, hx.proj_self]

theorem HasDeg.type_hproj (hx : HasDeg x n) (p : ℤ) : HasType (Form.hproj p x) p (n-p) :=
  (hx.hproj p).type (hasHDeg_hproj ..)

/-- Bidegree projection. -/
@[expose] def biproj (p q : ℤ) : Form X U →ₗ[ℂ] Form X U := (hproj p).comp (proj (p+q))

theorem biproj_apply (p q : ℤ) (x : Form X U) : biproj p q x = hproj p (proj (p+q) x) := by rfl

theorem hasType_biproj (p q : ℤ) (x : Form X U) : HasType (biproj p q x) p q :=
  ⟨(hasDeg_proj ..).hproj p, hasHDeg_hproj ..⟩

theorem HasType.biproj_eq (hx : HasType x p q) (r s : ℤ) :
    biproj r s x = if r = p ∧ s = q then x else 0 := by
  rw [biproj_apply, hx.deg.proj_eq]
  split
  · rw [hx.hdeg.hproj_eq]
    simp only [show (r=p ∧ s=q) ↔ r=p by omega]
  · rw [map_zero, ite_eq_right (by omega)]

theorem HasType.biproj_self (hx : HasType x p q) : biproj p q x = x := by
  rw [hx.biproj_eq, ite_eq_left ⟨rfl,rfl⟩]

theorem biproj_eq_self_iff : biproj p q x = x ↔ HasType x p q :=
  ⟨fun h => h ▸ hasType_biproj p q x, HasType.biproj_self⟩

theorem HasType.biproj_mul_right (hx : HasType x p q) (r s : ℤ) (y : Form X U) :
    biproj r s (x * y) = x * biproj (r-p) (s-q) y := by
  rw [biproj_apply, hx.deg.proj_mul_right, hx.hdeg.hproj_mul_right,
    add_sub_add_comm, biproj_apply]

theorem HasType.biproj_mul_left (hy : HasType y p q) (r s : ℤ) (x : Form X U) :
    biproj r s (x * y) = biproj (r-p) (s-q) x * y := by
  rw [biproj_apply, hy.deg.proj_mul_left, hy.hdeg.hproj_mul_left,
    add_sub_add_comm, biproj_apply]

theorem biproj_twist (p q : ℤ) (c d : ℂ) (x : Form X U) :
    biproj p q (twist c d x) = twist c d (biproj p q x) := by
  simp [biproj_apply, proj_twist, hproj_twist]

theorem eval_biproj (p q : ℤ) (x : Form X U) (hp : HolAt P t) :
    (biproj p q x).eval P t = Ext.biproj p q (x.eval P t) := by
  simp [biproj_apply, Ext.biproj_apply, eval_hproj _ _ hp]

theorem biproj_pull {f : X → Y} {hf : SmoothOn f U} {mf : MapsTo f U V}
    (h : HolOn f U) (p q : ℤ) (b : Form Y V) :
    biproj p q (pull f hf mf b) = pull f hf mf (biproj p q b) := by
  simp [biproj_apply, proj_pull, hproj_pull h]

theorem EqAt.biproj {α : Form X U} {β : Form X U'} {z : X} (h : α.EqAt β z) (p q : ℤ) :
    (biproj p q α).EqAt (biproj p q β) z :=
  (h.proj _).hproj _

theorem biproj_restr (p q : ℤ) (le : U ≤ U') (b : Form X U') :
    biproj p q (restr le b) = restr le (biproj p q b) :=
  biproj_pull regOn_id p q b

theorem HasType.twist_eq (hx : HasType x p q) (c d : ℂ) :
    Form.twist c d x = (c ^ p * d ^ q) • x :=
  ext_hol' fun h _ => by simp [eval_twist _ _ _ h, (hx.eval h).twist_eq]

theorem HasHDeg.twist_eq (hx : HasHDeg x p) (c : ℂ) :
    Form.twist c 1 x = c ^ p • x :=
  ext_hol' fun h _ => by simp [eval_twist _ _ _ h, (hx.eval h).twist_eq]

theorem HasType.weil_eq (hx : HasType x p q) :
    weil x = I ^ (p-q) • x := by
  rw [weil, hx.twist_eq, zpow_sub₀ Complex.I_ne_zero, div_eq_mul_inv, ← inv_zpow, Complex.inv_I]

theorem hasType_iff_twist :
    HasType x p q ↔ ∀ c d, twist c d x = (c ^ p * d ^ q) • x := by
  refine ⟨HasType.twist_eq, fun h => ⟨?_, ?_⟩⟩
  · rw [HasDeg, ← twist_diag, h, zpow_add₀ (by norm_num)]
  · simp [HasHDeg, h]

theorem HasType.bar (hx : HasType x p q) : HasType (bar x) q p := by
  rw [hasType_iff_twist]
  intro c d
  simp [twist_bar, hx.twist_eq, mul_comm]

theorem biproj_bar (p q : ℤ) (x : Form X U) : biproj p q (bar x) = bar (biproj q p x) :=
  ext_hol' fun h _ => by
    simp only [eval_biproj _ _ _ h, eval_bar]
    exact Ext.biproj_bar ..

theorem HasHDeg.eq_zero_of_neg (hx : HasHDeg x p) (hp : p < 0) : x = 0 :=
  ext_hol' fun h _ => by simp [(hx.eval h).eq_zero_of_neg hp]

theorem HasType.eq_zero_of_neg (hx : HasType x p q) (hn : p < 0 ∨ q < 0) : x = 0 :=
  ext_hol' fun h _ => by simp [(hx.eval h).eq_zero_of_neg hn]

theorem HasType.nonneg (hx : HasType x p q) (h : x ≠ 0) : 0 ≤ p ∧ 0 ≤ q := by
  by_contra hn
  exact h (hx.eq_zero_of_neg (by omega))

theorem ext_hproj (hxy : ∀ p, hproj p x = hproj p y) : x = y := by
  refine ext_hol' fun h _ => Ext.ext_hproj fun p => ?_
  rw [← eval_hproj _ _ h, hxy, eval_hproj _ _ h]

theorem ext_biproj (h : ∀ p q, biproj p q x = biproj p q y) : x = y := by
  refine ext_proj fun n => ext_hproj fun p => ?_
  simpa [biproj_apply] using h p (n-p)

theorem HasDeg.sum_hproj (hx : HasDeg x n) : ∑ p ∈ Finset.Icc 0 n, Form.hproj p x = x := by
  refine ext_hproj fun p => ?_
  by_cases hp : p ∈ Finset.Icc 0 n
  · simp [hproj_hproj, hp]
  · have hz := (hx.type_hproj p).eq_zero_of_neg (by simp only [Finset.mem_Icc] at hp; omega)
    simp [hproj_hproj, hp, hz]

@[elab_as_elim] theorem HasDeg.pure_induction {n : ℤ} {P : ∀ x : Form X U, HasDeg x n → Prop}
    (add : ∀ x y hx hy, P x hx → P y hy → P (x+y) (hx.add hy))
    (pure : ∀ p x hx, HasType x p (n-p) → P x hx)
    {x} (hx : HasDeg x n) : P x hx := by
  have h (s : Finset ℤ) : ∃ hs, P (∑ p ∈ s, Form.hproj p x) hs := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact ⟨_, pure 0 _ (hasDeg_zero _) (hasType_zero ..)⟩
    | @insert p s hp ih =>
      rw [Finset.sum_insert hp]
      obtain ⟨_,ih⟩ := ih
      exact ⟨_, add _ _ _ _ (pure p _ (hx.hproj p) (hx.type_hproj p)) ih⟩
  specialize h (Finset.Icc 0 n)
  rw [hx.sum_hproj] at h
  exact h.choose_spec

theorem HasDeg.twist_one_zero (hx : HasDeg x n) :
    Form.twist 1 0 x = Form.hproj n x := by
  induction hx using HasDeg.pure_induction with
  | add => simp_all
  | pure p x _ hp =>
    rw [hp.twist_eq, hp.hdeg.hproj_eq]
    split
    · subst p; simp
    · simp [zero_zpow _ (show n-p ≠ 0 by omega)]

theorem HasType.zeroAt_of_dim (hx : HasType x p q) {z : X}
    (hlt : cdim z < p ∨ cdim z < q) : x.ZeroAt z := by
  obtain ⟨e,he⟩ := hasDim_cdim z
  rw [zeroAt_chart e he]
  exact (hx.eval (e.symm_regAt (e.map_source he))).eq_zero_of_lt (by simpa [Cn] using hlt)

theorem HasType.eq_zero_of_dim (hx : HasType x p q)
    (hlt : ∀ z ∈ U, cdim z < p ∨ cdim z < q) : x = 0 :=
  ext_of_eqAt fun z hz => hx.zeroAt_of_dim (hlt z hz)

section
variable [CManifold E] {D : Opens E} {α : Form E D}

theorem holAt_id {Z : Type*} [TopologicalSpace Z] [Plots Z] {z : Z} : HolAt id z := regAt_id

theorem hasHDeg_of_model (h : ∀ y ∈ D, (α.eval id y).HasHDeg p) :
    HasHDeg α p := by
  unfold HasHDeg
  refine ext_model fun y hy => ?_
  rw [eval_twist _ _ _ holAt_id, eval_smul]
  exact h y hy

theorem hasType_of_model (h : ∀ y ∈ D, (α.eval id y).HasType p q) :
    HasType α p q :=
  ⟨hasDeg_of_model (fun y hy => (h y hy).deg), hasHDeg_of_model (fun y hy => (h y hy).hdeg)⟩

theorem hasType_constModel (D : Opens E) {a : Ext E} (ha : a.HasType p q) :
    HasType (constModel D a) p q :=
  hasType_of_model fun _ h => by rwa [eval_id_constModel a h]

end

end Form
end OAI.NumberTheory.Transcendence.Analytic
