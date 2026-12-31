module

public import OAI.NumberTheory.Langlands.LatticeModifications.ContactDepth
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Depths
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Short contact collars

Common weights `b i : ℕ+` at speeds `b i / W`. A short collar has
radius `r = W * step * L`, where `L` is the valuation of the wall
parameter (unchanged as we vary readings). At a target depth `n * r`
for `n ≥ 2`, the panel readings at contact through `(n-1) * r` all
have useful precision `step * L` or better; for large enough `n`
they have precision right up to `L`.

This file gives the purely numerical normalizations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

variable {R : Roster} {S : Shape R}

/-- Integral weights for a link. -/
structure Fan (S : Shape R) where
  W : ℕ+
  vec (i : R.I) : (S.profile i).BoxIdx → ℕ+
  fast (i) : Profile.Fast R.p (fun v => (vec i v : ℝ))

namespace Fan

variable (f : Fan S)

def b (j : S.Panel) : ℕ+ := f.vec j.1 ((S.profile j.1).outIdx j.2)

def speed (j : S.Panel) : ℝ := (f.b j : ℝ) / f.W

def depths (s : ℝ) : S.Depths := fun i v => f.vec i v * (s / f.W)

/-- Through-contact on the central scene, already aligned. -/
def Link {F : FieldOver R.toGround} (C : Scene S F) (s : ℝ) (x y : C.Strings) : Prop :=
  C.Near (f.depths s) x y


def k : ℕ := 128 * max 1 (Finset.univ.sup (fun j => (f.b j : ℕ)))

def P : ℕ := R.p ^ f.k

def step : ℝ := (f.P : ℝ)⁻¹

def radius (L : ℝ) : ℝ := f.W * f.step * L

lemma W_pos : 0 < (f.W : ℝ) := by positivity

lemma P_pos : 0 < f.P := pow_pos (Fact.out : R.p.Prime).pos _

lemma step_pos : 0 < f.step := inv_pos.mpr (Nat.cast_pos.mpr f.P_pos)

lemma radius_pos {L : ℝ} (h : 0 < L) : 0 < f.radius L := mul_pos (mul_pos f.W_pos f.step_pos) h

lemma depths_fast {s} (hs : 0 < s) (i) : Profile.Fast R.p (f.depths s i) :=
  (f.fast i).scale (div_pos hs f.W_pos)

lemma depths_native {s} (hs : 0 < s) : (f.depths s).Native :=
  fun i => (f.depths_fast hs i).toNative

lemma depths_mono : Monotone f.depths :=
  fun _ _ h i v => mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right h f.W_pos.le) (by positivity)

lemma depths_radius_scale (L a : ℝ) (i) (v) :
    f.depths (a * f.radius L) i v = f.vec i v * (a * f.step * L) := by
  unfold depths radius
  congr 1
  field_simp [f.W_pos.ne']

lemma depths_out (s) (j : S.Panel) :
    f.depths s j.1 ((S.profile j.1).outIdx j.2) = f.speed j * s := by
  unfold depths speed b; ring

lemma k_lt : f.k < f.P := Nat.lt_pow_self (Fact.out : R.p.Prime).one_lt

lemma step_small : f.step < 1/128 := by
  rw [step, ← one_div]
  apply one_div_lt_one_div_of_lt (by norm_num)
  have := f.k_lt
  unfold k at this
  exact_mod_cast (show 128 < f.P by omega)

lemma b_mul_small (j) : f.b j * f.step < 1/128 := by
  rw [step, ← div_eq_mul_inv]
  have hz := Nat.cast_pos (α := ℝ) |>.mpr f.P_pos
  rw [div_lt_div_iff₀ hz (by norm_num), one_mul,mul_comm]
  exact_mod_cast lt_of_le_of_lt
    (Nat.mul_le_mul_left 128
      (le_max_of_le_right (Finset.le_sup (f := fun j => (f.b j : ℕ)) (Finset.mem_univ j))))
    f.k_lt

/-- Collar entrance threshold in units of the radius for uniform
frame count extraction. -/
lemma entrance {L a : ℝ} (ha : f.P ≤ a) (hL : 0 ≤ L) : L ≤ a * f.step * L := by
  apply le_mul_of_one_le_left hL
  rw [step, ← div_eq_mul_inv]
  exact (one_le_div (Nat.cast_pos.mpr f.P_pos)).mpr ha

lemma le_depths {L a : ℝ} (ha : f.P ≤ a) (hL : 0 ≤ L) :
    Shape.Depths.const L ≤ f.depths (a * f.radius L) := by
  intro i v
  rw [depths_radius_scale]
  have h := f.entrance ha hL
  exact h.trans (le_mul_of_one_le_left (hL.trans h) (by exact_mod_cast (f.vec i v).pos))

lemma prev_margin {L a : ℝ} (ha : f.P ≤ a) (hL : 0 ≤ L)
    (i) (j : (S.profile i).Leg) :
    f.depths (a * f.radius L) i (.inl j.succ) + L ≤
      f.depths (a * f.radius L) i (.inl j.castSucc) := by
  rw [depths_radius_scale, depths_radius_scale]
  have h := f.entrance ha hL
  refine (add_le_add le_rfl h).trans ?_
  rw [← add_one_mul]
  apply mul_le_mul_of_nonneg_right _ (hL.trans h)
  have : (f.vec i (.inl j.succ) : ℕ) < (f.vec i (.inl j.castSucc) : ℕ) := by
    exact_mod_cast (f.fast i).faster j
  exact_mod_cast Nat.succ_le_of_lt this

namespace Link
variable {f} {F : FieldOver R.toGround} {C : Scene S F} {s} {x y z : C.Strings}

@[refl] lemma refl (x : C.Strings) : f.Link C s x x := Scene.Near.refl x _

@[symm] lemma symm (h : f.Link C s x y) : f.Link C s y x := Scene.Near.symm h

@[trans] lemma trans (h : f.Link C s x y) (h' : f.Link C s y z) : f.Link C s x z :=
  Scene.Near.trans h h'

lemma down (h : f.Link C s x y) {s'} (le : s' ≤ s) : f.Link C s' x y :=
  Scene.Near.mono h (f.depths_mono le)

end Link
end Fan
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
