module

public import OAI.NumberTheory.Transcendence.Schanuel.Register.RoundingLaws
public import OAI.NumberTheory.Transcendence.Schanuel.FullRegister.Pairing
import OAI.NumberTheory.Transcendence.Schanuel.Register.Padding
import OAI.NumberTheory.Transcendence.Schanuel.Growth.Contractions

/-!
# Passing macro arrows to micro pairing

The stretch lemma controls literally padding representatives and avoids any
per-index bound on the error.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth MovingFlags Filter
open scoped Alphabet Matrix

variable {ι α β γ : Type}

open Growth.LimitState

namespace Growth.StateFamily

open Circuit

variable {B : ScaledFamily ι}
variable {X Y : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]
variable [StateSpace.Facts]

/-- Metric proximity of a raw sequence to an object. Insensitive to representatives;
no order or length conclusions by this alone. -/
def Shines (x : StateFamily B X) (a : LimitState B X) : Prop :=
  B.Negligible fun i => dist (x i) (a.rep i)

variable {x x' : StateFamily B X} {y : StateFamily B Y} {a : LimitState B X} {b : LimitState B Y}

lemma Shines.negligible (hx : x.Shines a) : B.Negligible fun i => dist (x i) (a.rep i) := hx

lemma Shines.replace (hx : x.Shines a) (h : B.Negligible fun i => dist (x' i) (x i)) :
    x'.Shines a := h.trans hx.negligible

lemma Shines.close (hx : x.Shines a) (hx' : x'.Shines a) :
    B.Negligible fun i => dist (x i) (x' i) :=
  hx.negligible.trans hx'.negligible.symm

lemma Represents.shines (hx : x.Represents a) : x.Shines a :=
  (hx.sq_eq a.represents).trans (LimitState.sq_self _)

lemma Shines.pack (hx : x.Shines a) (hy : y.Shines b) :
    (x.pack y).Shines (a.pack b) :=
  (a.represents.pack b.represents).shines.replace
    ((hx.negligible.add hy.negligible).bound_dist (.of_forall fun _ => dist_pack_le ..))

lemma Shines.run (hx : x.Shines a) {e : ∀ i, X i ≃ Y i} (he : B.QuasiAdditiveEquiv e) :
    (x.run e).Shines (relabel e a) :=
  have r : (a.rep.run e).Shines (relabel e a) :=
    a.represents.close_run he (relabel e a).represents
  r.replace (hx.negligible.congr (.of_forall fun _ => (dist_run ..).symm))

lemma Shines.displacement {f : ∀ i, X i → Y i}
    (hx : x.Shines a) (hy : y.Shines b) (h : Map f a b) :
    B.Negligible fun i => StateSpace.displacement (f i) (x i) (y i) := by
  have hrun := (hx.pack hy).run h.quasi.shear
  rw [h.shear] at hrun
  exact hrun.close (hx.pack hy)

end Growth.StateFamily

namespace FullRegister

open Register

variable [StateSpace.Facts] [DigitScale.Facts]
variable {M : DigitScale ι}

private lemma shines_splice [Finite α] {n a b : ι → ℕ} (e : n = a+b)
    {x : StateFamily M.toScaledFamily (fun i => ComplexDigits (a i) α)} {x' : Register M.toScaledFamily a α}
    {y : StateFamily M.toScaledFamily (fun i => ComplexDigits (b i) α)} {y' : Register M.toScaledFamily b α}
    (hx : x.Shines x') (hy : y.Shines y') :
    StateFamily.Shines (fun i => (M.microstates i).splice (congrFun e i) (x i) (y i))
      (Register.splice e x' y') :=
  (hx.pack hy).run (qIso_bitsChart M α e).symm

private lemma shines_padBoth [Finite α] {n a b c : ι → ℕ} (e : n = a+b+c)
    {x : StateFamily M.toScaledFamily (fun i => ComplexDigits (b i) α)} {x' : Register M.toScaledFamily b α}
    (hx : x.Shines x') :
    StateFamily.Shines (fun i => (M.microstates i).extendDigits (a i) (c i) (congrFun e i) (x i))
      (Register.padBoth e x') :=
  shines_splice e (shines_splice rfl (StateFamily.represents_anchor .. |>.shines) hx)
    (StateFamily.represents_anchor .. |>.shines)

omit [StateSpace.Facts] [DigitScale.Facts] in
private lemma grow_size {n : ι → ℕ} (h : M.N ≤ n) :
    n+n = n-M.N + M.width + (n-M.N) := by
  ext i
  have hi : M.N i ≤ n i := h i
  simp only [Pi.add_apply, Pi.sub_apply, DigitScale.width]
  omega

private lemma shines_grow [Finite α] {n : ι → ℕ} (h : M.N ≤ n) (x : FullRegister M α) :
    StateFamily.Shines (fun i => (M.microstates i).grow (x.rep i) (n i)) (padBoth (grow_size h) x) := by
  rw [funext fun i => (M.microstates i).grow_eq (h i) (x.rep i)]
  exact shines_padBoth (grow_size h) x.represents.shines

variable [Finite α] [Fintype β]
variable {x : FullRegister M α} {y : FullRegister M β}

lemma stretch_small (hx : Band 0 1 x) (hy : Band 0 1 y)
    (g : ι → Matrix β α ℂ) (hg : M.Small (matrixGerm M.U g))
    (ha : Arrow (matrixGerm M.U g) x y)
    (n : ι → ℕ) (hn : M.N ≤ n) :
    M.toScale.Negligible fun i => StateSpace.displacement (ComplexDigits.round (g i)ᵀ)
      ((M.microstates i).grow (y.rep i) (n i)) ((M.microstates i).grow (x.rep i) (n i)) :=
  (shines_grow hn y).displacement (shines_grow hn x) ((arrow_flicker g _ _).mp
    ((arrow_padBoth_small (grow_size hn) hx hy hg).mpr ha))

lemma stretch_wide (hx : Padded x) (hy : Padded y)
    (g : ι → Matrix β α ℂ) (hg : M.Wide (matrixGerm M.U g))
    (ha : Arrow (matrixGerm M.U g) x y)
    (n : ι → ℕ) (hn : M.N ≤ n) :
    M.toScale.Negligible fun i => StateSpace.displacement (ComplexDigits.round (g i)ᵀ)
      ((M.microstates i).grow (y.rep i) (n i)) ((M.microstates i).grow (x.rep i) (n i)) :=
  (shines_grow hn y).displacement (shines_grow hn x) ((arrow_flicker g _ _).mp
    ((arrow_padBoth_wide (grow_size hn) hx hy hg).mpr ha))

end FullRegister

end OAI.NumberTheory.Transcendence.Schanuel
