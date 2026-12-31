module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Gauge.Mist
public import OAI.NumberTheory.Langlands.ULPlan.Sub
import OAI.NumberTheory.Langlands.Length.LengthPrecomp
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Cost calculus for families and their subobjects

Unlike the generic ultralimit, here every family is allowed.
No boundedness hypotheses are needed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Gauge

open Filter
open scoped Ac

variable {I : Type} (g : Gauge I) {E : I → Ac.{0}} [∀ i, Abel (E i)] [∀ i, Measured (E i)]
  [Serre.Available.{0}]
variable {x y z : ∀ i, E i}

def sub (s : ∀ i, Sb (x i)) : Sb (g.obj x) :=
  (g.mist E).sub (g.obj x) s

lemma arrow_seq (f : ∀ i, Mor (x i) (y i)) (h : ∀ i, Mor (y i) (z i)) :
    g.arrow (fun i => f i ≫ₐ h i) = g.arrow f ≫ₐ g.arrow h :=
  (g.mist E).map_seq (g.obj x) (g.obj y) (g.obj z) f h

@[simp]
lemma arrow_aid (x : ∀ i, E i) : g.arrow (fun i => aid (x i)) = aid _ :=
  (g.mist E).map_aid (g.obj x)

lemma arrow_add (f h : ∀ i, Mor (x i) (y i)) :
    g.arrow (fun i => f i + h i) = g.arrow f + g.arrow h :=
  (g.mist E).map_add (g.obj x) (g.obj y) f h

lemma arrow_sub (f h : ∀ i, Mor (x i) (y i)) :
    g.arrow (fun i => f i - h i) = g.arrow f - g.arrow h :=
  (g.mist E).map_sub (g.obj x) (g.obj y) f h


lemma sub_sup (s t : ∀ i, Sb (x i)) :
    g.sub (fun i => s i ⊔ t i) = g.sub s ⊔ g.sub t :=
  (g.mist E).sub_sup (g.obj x) s t

lemma sub_inf (s t : ∀ i, Sb (x i)) :
    g.sub (fun i => s i ⊓ t i) = g.sub s ⊓ g.sub t :=
  (g.mist E).sub_inf (g.obj x) s t

variable (f : ∀ i, Mor (x i) (y i))

lemma sub_range : g.sub (fun i => (f i).range) = (g.arrow f).range :=
  (g.mist E).sub_range (g.obj x) (g.obj y) f

lemma sub_ker : g.sub (fun i => (f i).ker) = (g.arrow f).ker :=
  (g.mist E).sub_ker (g.obj x) (g.obj y) f

lemma sub_push (s : ∀ i, Sb (x i)) :
    g.sub (fun i => (f i).push (s i)) = (g.arrow f).push (g.sub s) :=
  (g.mist E).sub_push (g.obj x) (g.obj y) f s

lemma sub_pull (t : ∀ i, Sb (y i)) :
    g.sub (fun i => (f i).pull (t i)) = (g.arrow f).pull (g.sub t) :=
  (g.mist E).sub_pull (g.obj x) (g.obj y) f t

def iso (e : ∀ i, IsoA (x i) (y i)) : IsoA (g.obj x) (g.obj y) :=
  (g.mist E).iso (g.obj x) (g.obj y) e

lemma cost_sub (s : ∀ i, Sb (x i)) :
    (g.cost E).sb (g.sub s) = g.bar (fun i => (len _).sb (s i)) := by
  let V := (g.mist E).rawSub (g.obj x) s
  have h : ((g.cost E).precomp (g.mist E).q_exact).sb V =
      g.bar (fun i => ((len _).precomp ((g.mist E).eval_exact i)).sb V) := rfl
  simp only [Length.precomp_sb, V, ULPlan.eval_rawSub] at h
  exact h

lemma cost_quot (s : ∀ i, Sb (x i)) :
    g.cost E (g.sub s).quot = g.bar (fun i => len _ (s i).quot) := by
  refine add_left_cancel (a := (g.cost E).sb (g.sub s)) ?_
  rw [(g.cost E).sb_add_quot, cost_obj, cost_sub, ← bar_add]
  exact congrArg g.bar (funext fun i => ((len _).sb_add_quot _).symm)

lemma rk_arrow :
    (g.cost E).rk (g.arrow f) = g.bar (fun i => (len _).rk (f i)) := by
  rw [Length.rk, ← sub_range, cost_sub]; rfl

lemma isZero_obj :
    IsZeroA (g.obj x) ↔ g.bar (fun i => len _ (x i)) = 0 :=
  (g.cost_faithful E).eq_zero.symm

lemma arrow_eq_zero : g.arrow f = 0 ↔ g.bar (fun i => (len _).rk (f i)) = 0 := by
  rw [← (g.cost_faithful E).rk_eq_zero, rk_arrow]

lemma arrow_monic :
    (g.arrow f).Monic ↔ g.bar (fun i => (len _).sb (f i).ker) = 0 := by
  rw [Mor.monic_iff_ker, ← (g.cost_faithful E).sb_eq_zero, ← sub_ker, cost_sub]


lemma arrow_epic :
    (g.arrow f).Epic ↔ g.bar (fun i => len _ (f i).range.quot) = 0 := by
  rw [(g.cost_faithful E).epic_iff, Length.rk, ← (g.cost E).sb_add_quot (g.arrow f).range,
    ← sub_range, cost_quot]
  simp

lemma sub_eq (s t : ∀ i, Sb (x i)) :
    g.sub s = g.sub t ↔ g.bar (fun i => (len _).sbDist (s i) (t i)) = 0 := by
  simp only [Length.sbDist, bar_sub, ← cost_sub, sub_inf, sub_sup, sub_eq_zero]
  constructor
  · intro h
    rw [h, inf_idem, sup_idem]
  · intro h
    have e := (g.cost_faithful E).sb_eq inf_le_sup h.symm
    exact le_antisymm (le_sup_left.trans (e.ge.trans inf_le_right))
      (le_sup_right.trans (e.ge.trans inf_le_left))

lemma arrow_congr {f h : ∀ i, Mor (x i) (y i)} (he : ∀ i, f i = h i) :
    g.arrow f = g.arrow h := congrArg g.arrow (funext he)

lemma arrow_congr_eventually {f h : ∀ i, Mor (x i) (y i)}
    (he : ∀ᶠ i in g.f, f i = h i) :
    g.arrow f = g.arrow h := by
  rw [← sub_eq_zero, ← arrow_sub, arrow_eq_zero, ← bar_zero (g := g)]
  exact g.congr (he.mono fun i hi => by simp [hi])

lemma arrow_exact_iff (h : ∀ i, Mor (y i) (z i)) :
    ExactA (g.arrow f) (g.arrow h) ↔
      g.bar (fun i => (len _).sbDist (f i).range (h i).ker) = 0 := by
  rw [ExactA.iff_range, ← sub_range, ← sub_ker, sub_eq]


lemma arrow_exact {f : ∀ i, Mor (x i) (y i)} {h : ∀ i, Mor (y i) (z i)}
    (he : ∀ i, ExactA (f i) (h i)) : ExactA (g.arrow f) (g.arrow h) := by
  rw [ExactA.iff_range, ← sub_range, ← sub_ker]
  exact congrArg g.sub (funext fun i => (he i).range)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Gauge
