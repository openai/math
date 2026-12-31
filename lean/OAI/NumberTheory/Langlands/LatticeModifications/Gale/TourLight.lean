module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Sheet.TourGlow
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourBracket
public import OAI.NumberTheory.Langlands.Fr.FramedAPI
import OAI.NumberTheory.Langlands.Fr.RibbonSlice
import OAI.NumberTheory.Langlands.Fr.Clear

/-!
# Reading vectors in Frame

For analytic vectors:
* Eventually the coordinates in grid top lift uniformly to analytic Witt coefficients.
* Changes near a classical point land in any prescribed analytic frame through fixed depth.

We also give the shape formula used when columns generate with given nonnegative lags.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open Fr Digit Period Filter Matrix _root_.Topology
open scoped AlgebraicGeometry.Langlands.Berk

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "V" => ι → FrameC p

namespace Sheet

def Ray (X : Sheet p) (v : X.Pt → (V)) :=
  ∀ i, (fun z => v z i) ∈ X.lit

structure Bright (X : Sheet p) (x : X.Pt → Fr p ι) : Prop where
  entry (i j) : (fun z => (x z).val i j) ∈ X.lit
  inv (i j) : (fun z => ((x z)⁻¹).val i j) ∈ X.lit

variable {X : Sheet p} {x : X.Pt → Fr p.val ι} {v : X.Pt → ι → FrameC p.val}

lemma Bright.ray (hx : X.Bright x) (j) : X.Ray fun z => (x z).val.col j :=
  fun i => hx.entry i j

lemma bright_const (x : Fr p ι) : X.Bright (fun _ => x) where
  entry _ _ := X.lit_const _
  inv _ _ := X.lit_const _

omit [Fintype ι] [DecidableEq ι] in
lemma ray_const (v : V) : X.Ray (fun _ => v) :=
  fun _ => X.lit_const _

lemma Ray.near (hv : X.Ray v) (hx : X.Bright x) (z : X.Pt) (d : ℝ) :
    ∀ᶠ z' in 𝓝 z, v z' - v z ∈ span d (x z') := by
  simp_rw [mem_span]
  refine eventually_all.mpr fun i => ?_
  let f (z' : X.Pt) := (((x z')⁻¹).val *ᵥ (v z' - v z)) i
  refine near_zero (f := f) ?_ z (by simp [f]) d
  have e : f = ∑ j, (fun z' => ((x z')⁻¹).val i j) *
      ((fun z' => v z' j) - fun _ => v z j) := by
    funext
    rw [Finset.sum_apply]
    rfl
  rw [e]
  exact sum_mem fun j _ => mul_mem (hx.inv i j) (sub_mem (hv j) (X.lit_const _))

private lemma inv_grid (n : ℕ) (v : V) :
    ((rat (Grid.top p ι n))⁻¹).val *ᵥ v = ((p.val:R) ^ n) • v := by
  rw [Grid.top, Grid.bot, map_inv, inv_inv, map_pow, ← mul_one ((rat (uniform p ι)) ^ n),
    rat_uniform_mul_val]
  simp [smul_mulVec]

lemma Ray.clear (hv : X.Ray v) (d : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ w : ι → X.Ink, ∀ z,
      v z - cols (rat (Grid.top p ι n)).val (fun i => pen z (w i)) ∈ deep p ι d := by
  filter_upwards [eventually_all.mpr fun i => Sheet.clear (hv i) d] with n hn
  choose w hw using hn
  refine ⟨w, fun z => ?_⟩
  have h : ((rat (Grid.top p ι n))⁻¹).val *ᵥ v z -
      algebraMap A R ∘ (fun i => pen z (w i)) ∈ deep p ι d := by
    rw [inv_grid, mem_deep]
    exact fun i => hw i z
  have u := deep_mulVec (rat (Grid.top p ι n)).val h
  rw [cols_apply]
  rwa [mulVec_sub, mulVec_mulVec, Units.mul_inv, one_mulVec] at u

lemma Bright.edge (hx : X.Bright x) (d : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ z,
      SubAt d (x z) (rat (Grid.top p ι n)) ∧ SubAt d (rat (Grid.bot p ι n)) (x z) := by
  have one (f) (hf : f ∈ X.lit) : ∀ᶠ n : ℕ in atTop, ∀ z, IsInt d ((p.val:R) ^ n * f z) :=
    (clear hf d).mono fun _ h z => ⟨_, h.choose_spec z⟩
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j => one _ (hx.entry i j),
    eventually_all.mpr fun i => eventually_all.mpr fun j => one _ (hx.inv i j)]
    with n hn hn'
  intro z
  rw [Grid.top, Grid.bot, map_inv, map_pow, SubAt, SubAt, inv_inv,
      ← ((rat_uniform_commute ((x z)⁻¹)).pow_left n).eq, rat_uniform_mul_val, rat_uniform_mul_val]
  exact ⟨fun i j => hn i j z, fun i j => hn' i j z⟩

end Sheet

variable (g b : GL ι ℚ_[p.val])

omit [Fintype ι] [DecidableEq ι] in
lemma span_move {v v' : V} {M : Submodule A (V)} (h : v - v' ∈ M) :
    A ∙ v ⊔ M = A ∙ v' ⊔ M := by
  apply eq_of_forall_ge_iff
  intro N
  rw [sup_le_iff, sup_le_iff, Submodule.span_singleton_le_iff_mem,
    Submodule.span_singleton_le_iff_mem]
  refine and_congr_left fun g => ⟨fun a => ?_, fun a => ?_⟩
  · simpa using N.sub_mem a (g h)
  · simpa using N.add_mem (g h) a

local notation "st" => Digit.std p (DA p (Period.Rel g b))

variable [ShapeAPI p.val] {D : ℝ}

private lemma slice_single (hd : 0 ≤ D) {v w}
    (h : v - cols (rat g).val w ∈ deep p ι D) :
    slice g b D (A ∙ v) = A ∙ dp g b w ⊔ shift D st := by
  rw [slice, span_move h, ← shape_deep g b hd, shape, shape]
  have e : A ∙ cols (rat g).val w = (A ∙ w).map (cols (rat g).val) := by
    rw [Submodule.map_span, Set.image_singleton]
  rw [e, Fr.comap_sup, Submodule.map_sup, Submodule.map_span, Set.image_singleton]

lemma shape_lags (hd : 0 ≤ D) {α : Type} [Fintype α]
    (d : α → ℝ) (v : α → (V)) (w : α → ι → A)
    (hn : ∀ i, 0 ≤ d i) (h : ∀ i, v i - cols (rat g).val (w i) ∈ deep p ι D) :
    shape g b ((⨆ i, lag (d i) (A ∙ v i)) ⊔ deep p ι D) =
      shift D st ⊔ ⨆ i, shift (d i) (A ∙ dp g b (w i)) := by
  classical
  suffices ∀ s : Finset α,
      slice g b D (⨆ i ∈ s, lag (d i) (A ∙ v i)) =
      shift D st ⊔ ⨆ i ∈ s, shift (d i) (A ∙ dp g b (w i)) by
    simpa [slice] using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simp [slice, shape_deep g b hd]
  | @insert i s _ ih =>
    have hi : A ∙ v i ≤ span D (rat g) := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.mem_sup.mpr ⟨_, ⟨w i, rfl⟩, _, h i, by abel⟩
    rw [Finset.iSup_insert, Finset.iSup_insert, slice_sup _ _ (lag_le_self.trans hi), ih,
      slice_lag _ _ hd (hn i) hi, slice_single _ _ hd (h i), shift_sup]
    rw [sup_assoc _ (shift (d i) (shift D st)), sup_eq_right.mpr (shift_le (hn i)),
      sup_assoc, ← sup_assoc (shift D st), sup_idem, sup_left_comm]

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
