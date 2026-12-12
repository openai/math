module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Shape
public import OAI.NumberTheory.Transcendence.CurvePeriods.Core.Pace
public import OAI.NumberTheory.Transcendence.Tensor.Robust.Spec

/-!
# The four sites and pricing language in P6

We use a bent triangle as in §i7. Here we take BC and WB a little
longer; this helps an optional move involving a catalyst, to get a
particularly simple equality-label target whose price is the full
gathering cost.

Also in this file: degeneration (ordinary closure of restrictions),
and size & price conditions used in the seed proofs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Shape

open OAI.NumberTheory.Transcendence.Tensor (bits Plane Layout TP IsTarget)

/-! ## The four sites -/

def angleBudget (L : ℕ) := min (Pace.bend L) 1

theorem angleBudget_nonneg (L : ℕ) : 0 ≤ angleBudget L := by
  unfold angleBudget Pace.bend
  positivity

theorem angleBudget_le (L : ℕ) : angleBudget L ≤ 1 :=
  min_le_right ..

def point (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

private theorem dist_sq_point (x y x' y' : ℝ) :
    dist (point x y) (point x' y') ^ 2 = (x - x') ^ 2 + (y - y') ^ 2 := by
  rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two]
  simp [point, Real.dist_eq]

def aX (L : ℕ) := (401 - (21 - angleBudget L)^2) / 40

def siteA (L : ℕ) : Plane :=
  point (aX L) (Real.sqrt (1 - aX L ^ 2))

def siteW : Plane := point (-20) 0
def siteB : Plane := point 0 0
def siteC : Plane := point 20 0

theorem dist_WB : dist siteW siteB = 20 := by
  apply (sq_eq_sq₀ dist_nonneg (by norm_num)).mp
  rw [siteW, siteB, dist_sq_point]
  norm_num

theorem dist_BC : dist siteB siteC = 20 := by
  apply (sq_eq_sq₀ dist_nonneg (by norm_num)).mp
  rw [siteB, siteC, dist_sq_point]
  norm_num

theorem dist_WC : dist siteW siteC = 40 := by
  apply (sq_eq_sq₀ dist_nonneg (by norm_num)).mp
  rw [siteW, siteC, dist_sq_point]
  norm_num

section
variable (L : ℕ)

private theorem aX_sq : 0 ≤ 1 - aX L ^ 2 := by
  have lo : -1 ≤ aX L := by
    unfold aX
    nlinarith [angleBudget_nonneg L, angleBudget_le L]
  have hi : aX L ≤ 1 := by
    unfold aX
    nlinarith [angleBudget_nonneg L, angleBudget_le L]
  nlinarith

private theorem dist_sq_A (x : ℝ) :
    dist (siteA L) (point x 0) ^ 2 = x^2 - 2*x*aX L + 1 := by
  rw [siteA, dist_sq_point, sub_zero, Real.sq_sqrt (aX_sq L)]
  ring

theorem dist_AB : dist (siteA L) siteB = 1 := by
  apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
  rw [siteB, dist_sq_A]
  ring

theorem dist_AC : dist (siteA L) siteC = 21 - angleBudget L := by
  apply (sq_eq_sq₀ dist_nonneg (by linarith [angleBudget_le L])).mp
  rw [siteC, dist_sq_A, aX]
  ring

theorem dist_WA_le : dist siteW (siteA L) ≤ 19 + 1.11 * Pace.bend L := by
  have hg := angleBudget_nonneg L
  calc dist siteW (siteA L)
    _ ≤ 19 + 1.11 * angleBudget L := by
      apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
      rw [dist_comm, siteW, dist_sq_A, aX]
      linarith [sq_nonneg (angleBudget L)]
    _ ≤ _ := by
      have gle : angleBudget L ≤ Pace.bend L := min_le_left ..
      linarith
end

/-! ## Degeneration -/

variable {X Y Z X' Y' : Shape} {I : Type}

def Deg (T : X.Idx → ℂ) (U : Y.Idx → ℂ) : Prop :=
  U ∈ closure {U' | Res T U'}

variable {T : X.Idx → ℂ} {U : Y.Idx → ℂ} {V : Z.Idx → ℂ}

theorem Res.deg (h : Res T U) : Deg T U :=
  subset_closure h

theorem deg_refl (T : X.Idx → ℂ) : Deg T T :=
  (res_refl T).deg

theorem continuous_act (p : X.Local Y ℂ) : Continuous (act p) := by
  unfold act
  fun_prop

theorem Deg.trans (h : Deg T U) (k : Deg U V) : Deg T V := by
  refine closure_minimal ?_ isClosed_closure k
  rintro _ ⟨q, rfl⟩
  exact map_mem_closure (continuous_act q) h (fun _ h' => Res.trans h' ⟨q, rfl⟩)

theorem Deg.prod {T' : X'.Idx → ℂ} {U' : Y'.Idx → ℂ}
    (h : Deg T T') (k : Deg U U') : Deg (tmul T U) (tmul T' U') := by
  have mem : (T', U') ∈ closure ({A | Res T A} ×ˢ {B | Res U B}) := by
    rw [closure_prod_eq]
    exact ⟨h, k⟩
  refine map_mem_closure (f := fun x => tmul x.1 x.2) ?_ mem ?_
  · unfold tmul
    fun_prop
  · intro p hp
    exact Res.prod (T' := p.1) (U' := p.2) hp.1 hp.2

variable [Fintype I] [DecidableEq I] {D D' : I → Shape}

theorem deg_pi {t : ∀ i, (D i).Idx → ℂ} {t' : ∀ i, (D' i).Idx → ℂ}
    (h : ∀ i, Deg (t i) (t' i)) : Deg (tpi t) (tpi t') := by
  have mem : t' ∈ closure (Set.univ.pi fun i => {x | Res (t i) x}) := by
    rw [closure_pi_set]
    exact fun i _ => h i
  refine map_mem_closure (f := tpi) ?_ mem (t := {x | Res (tpi t) x})
    (fun _ hw => res_pi fun i => hw i (Set.mem_univ i))
  unfold tpi
  fun_prop

/-! ## Price and resource conditions -/

def layout (L : ℕ) (X : Shape) : Layout Plane X.Idx :=
  (Layout.atom siteW X.W).prod <| (Layout.atom (siteA L) X.A).prod <|
    (Layout.atom siteB X.B).prod (Layout.atom siteC X.C)

/-- Price bound. -/
def Price (L : ℕ) (T : X.Idx → ℂ) (cost : ℝ) : Prop :=
  TP (layout L X) T cost

/-- Cost of transporting every leg to B. -/
def gather (X : Shape) : ℝ :=
  20 * bits X.W + bits X.A + 20 * bits X.C

/-- A resource with controlled size of the format and of the entries,
integral, and with an upper bound for its price. -/
structure Passive (L : ℕ) (T : X.Idx → ℂ) (size cost : ℝ) : Prop where
  card : (Fintype.card X.Idx : ℝ) ≤ Real.exp size
  norm (x) : ‖T x‖ ≤ Real.exp size
  integer (x) : T x ∈ (⊥ : Subring ℂ)
  price : Price L T cost

/-- With a budgeted catalyst, we can degenerate to an equality-label
target at nearly the source gathering cost plus the catalyst price.
The target should have price *exactly* the cost of gathering its legs. -/
def Starts (L : ℕ) (T : X.Idx → ℂ) (size loss : ℝ) : Prop :=
  ∃ (K : Shape) (cat : K.Idx → ℂ) (c : ℝ), Passive L cat size c ∧
  ∃ (Y : Shape) (U : Y.Idx → ℂ),
    (Fintype.card Y.Idx : ℝ) ≤ Real.exp size ∧
    IsTarget (layout L Y) U Y.gather ∧
    X.gather + c - loss ≤ Y.gather ∧
    Deg (tmul T cat) U

/-! ## Layout basics -/

theorem layout_rel (L : ℕ) (X : Shape) (s : Plane) (x y : X.Idx) :
    (layout L X).rel s x y ↔
      (s = siteW → x.1 = y.1) ∧
      (s = siteA L → x.2.1 = y.2.1) ∧
      (s = siteB → x.2.2.1 = y.2.2.1) ∧
      (s = siteC → x.2.2.2 = y.2.2.2) :=
  Iff.rfl

theorem supp_layout (L : ℕ) (X : Shape) :
    (layout L X).supp ⊆ {siteW, siteA L, siteB, siteC} := by
  rintro s ⟨x, y, h⟩
  by_contra hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hn
  exact h (by simp [layout_rel, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2])

theorem layout_split (L : ℕ) (X Y : Shape) (s : Plane) (x y : (X.prod Y).Idx) :
    (layout L (X.prod Y)).rel s x y ↔
      ((layout L X).prod (layout L Y)).rel s (split X Y x) (split X Y y) := by
  simp only [Layout.rel_prod, layout_rel, split, Equiv.coe_fn_mk]
  simp only [Prod.ext_iff, forall_and]
  apply iff_of_eq
  ac_rfl

theorem layout_splitPi (L : ℕ) (D : I → Shape) (s : Plane) (x y : (pi D).Idx) :
    (layout L (pi D)).rel s x y ↔
      (Layout.pi fun i => layout L (D i)).rel s (splitPi D x) (splitPi D y) := by
  simp only [Layout.rel_pi, layout_rel, splitPi, Equiv.coe_fn_mk, forall_and]
  simp only [funext_iff]
  exact and_congr forall_comm (and_congr forall_comm (and_congr forall_comm forall_comm))

/-! ## Four-wire mesh -/

section
variable (WA WB AB BC : Type) [Fintype WA] [Fintype WB] [Fintype AB] [Fintype BC]

abbrev mesh : Shape where
  W := WA × WB
  A := WA × AB
  B := AB × WB × BC
  C := BC

open Classical in
def meshTensorOver (R : Type) [Zero R] [One R] (x : (mesh WA WB AB BC).Idx) : R :=
  if x.1.1 = x.2.1.1 ∧ x.1.2 = x.2.2.1.2.1 ∧ x.2.1.2 = x.2.2.1.1 ∧ x.2.2.1.2.2 = x.2.2.2
    then 1 else 0

def meshTensor : (mesh WA WB AB BC).Idx → ℂ :=
  meshTensorOver WA WB AB BC ℂ

theorem map_meshTensorOver {R S : Type} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (x) :
    f (meshTensorOver WA WB AB BC R x) = meshTensorOver WA WB AB BC S x := by
  simp [meshTensorOver, apply_ite f]
end

end OAI.NumberTheory.Transcendence.CurvePeriods.Shape
