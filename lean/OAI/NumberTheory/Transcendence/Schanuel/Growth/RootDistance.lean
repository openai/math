module

public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Root
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.SquaredDistance

/-!
# Root rescaling on objects, and comparison

We pass the macroscopic distance to `LimitState`. Even for possibly unbounded quantities,
the root-scale (distance) evaluation is monotone in the original-scale square evaluation.
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter
open scoped Alphabet

variable {ι : Type*}

theorem _root_.OAI.Analysis.Scale.root_eval_le_of_sq_le (s : Scale ι) {f g : ι → ℝ} (hg : ∀ᶠ i in s.U, 0 ≤ g i)
    (h : s.eval (fun i => (f i)^2) ≤ s.eval (fun i => (g i)^2)) :
    s.root.eval f ≤ s.root.eval g := by
  contrapose! h
  obtain ⟨ε, hε, he⟩ := trim_lt_iff.mp h
  refine trim_lt_iff.mpr ⟨ε^2, by positivity, ?_⟩
  apply (he.and hg).mono
  rintro i ⟨he, hg⟩
  have hgi := mul_nonneg (s.root.nonneg i) hg
  have hle := pow_le_pow_left₀ (add_nonneg hgi hε.le) he 2
  calc
    s.weight i * (g i)^2 + ε^2 = (s.root.weight i * g i)^2 + ε^2 := by
      rw [mul_pow, show (s.root.weight i)^2 = s.weight i from Real.sq_sqrt (s.nonneg _)]
    _ ≤ (s.root.weight i * g i + ε)^2 := by
      linear_combination 2 * mul_nonneg hgi hε.le
    _ ≤ (s.root.weight i * f i)^2 := hle
    _ = _ := by
      rw [mul_pow, show (s.root.weight i)^2 = s.weight i from Real.sq_sqrt (s.nonneg _)]

variable {B : ScaledFamily ι} {X Y : ι → Type}

namespace StateFamily

variable {x y : StateFamily B X} {z w : StateFamily B Y}

lemma distRoot_le_of_sq_le (h : x.sq y ≤ z.sq w) :
    x.distRoot y ≤ z.distRoot w :=
  B.root_eval_le_of_sq_le (Eventually.of_forall fun _ => dist_nonneg) h

lemma distRoot_eq_of_sq_eq (h : x.sq y = z.sq w) :
    x.distRoot y = z.distRoot w :=
  le_antisymm (distRoot_le_of_sq_le h.le) (distRoot_le_of_sq_le h.ge)

lemma distRoot_real {r : ℝ} (h : x.distRoot y ≤ algebraMap ℝ _ r) :
    algebraMap ℝ _ (x.distRoot y).toReal = x.distRoot y :=
  (trim_bounded (a := 0) (by rw [map_zero]; exact x.distRoot_nonneg y) h).symm

lemma distRoot_real_of_sq {r : ℝ} (h : x.sq y ≤ algebraMap ℝ _ r) :
    algebraMap ℝ _ (x.distRoot y).toReal = x.distRoot y := by
  obtain ⟨t, ht, he⟩ := B.read_nonneg (x.sq_ge_zero y) h
  refine distRoot_real ((x.distRoot_eq_iff y (Real.sqrt_nonneg t)).mpr ?_).le
  rwa [Real.sq_sqrt ht.1]

end StateFamily

variable [StateSpace.Facts]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]

namespace LimitState

variable (x y z : LimitState B X)

/-- Macroscopic distance (at square root scale). -/
def distRoot : RealGerm B.U := x.rep.distRoot y.rep

lemma distRoot_rep : x.rep.distRoot y.rep = x.distRoot y := rfl

lemma distRoot_nonneg : 0 ≤ x.distRoot y := StateFamily.distRoot_nonneg ..

lemma distRoot_comm : x.distRoot y = y.distRoot x := StateFamily.distRoot_comm ..

@[simp]
lemma distRoot_self : x.distRoot x = 0 := StateFamily.distRoot_self ..

lemma distRoot_triangle : x.distRoot z ≤ x.distRoot y + y.distRoot z :=
  StateFamily.distRoot_triangle ..

lemma distRoot_eq_zero_iff : x.distRoot y = 0 ↔ x.sq y = 0 :=
  StateFamily.distRoot_eq_zero_iff ..

lemma distRoot_le_iff {r : ℝ} (hr : 0 ≤ r) :
    x.distRoot y ≤ algebraMap ℝ _ r ↔ x.sq y ≤ algebraMap ℝ _ (r^2) :=
  StateFamily.distRoot_le_iff _ _ hr

lemma distRoot_eq_iff {r : ℝ} (hr : 0 ≤ r) :
    x.distRoot y = algebraMap ℝ _ r ↔ x.sq y = algebraMap ℝ _ (r^2) :=
  StateFamily.distRoot_eq_iff _ _ hr

variable {x y} {x' y' : LimitState B Y}

lemma distRoot_le_of_sq_le (h : x.sq y ≤ x'.sq y') :
    x.distRoot y ≤ x'.distRoot y' :=
  StateFamily.distRoot_le_of_sq_le h

lemma distRoot_eq_of_sq_eq (h : x.sq y = x'.sq y') :
    x.distRoot y = x'.distRoot y' :=
  StateFamily.distRoot_eq_of_sq_eq h

lemma distRoot_real {r : ℝ} (h : x.distRoot y ≤ algebraMap ℝ _ r) :
    algebraMap ℝ _ (x.distRoot y).toReal = x.distRoot y :=
  StateFamily.distRoot_real h

lemma distRoot_real_of_sq {r : ℝ} (h : x.sq y ≤ algebraMap ℝ _ r) :
    algebraMap ℝ _ (x.distRoot y).toReal = x.distRoot y :=
  StateFamily.distRoot_real_of_sq h

end LimitState

lemma StateFamily.Represents.distRoot_eq {x y : StateFamily B X} {a b : LimitState B X}
    (hx : x.Represents a) (hy : y.Represents b) :
    x.distRoot y = a.distRoot b :=
  distRoot_eq_of_sq_eq (hx.sq_eq hy)

end OAI.NumberTheory.Transcendence.Schanuel.Growth
