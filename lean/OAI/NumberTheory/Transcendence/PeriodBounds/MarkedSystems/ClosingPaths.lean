module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ArithmeticSystem
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads

/-!
# Closing routes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

namespace Hall

variable (H : Hall)

/-- Route from/to anchor (specifically location of mark zero). -/
abbrev Anchor := H.Route (H.loc H.zero) (H.loc H.zero)

/-- Route from mark zero via any topological path to mark s. -/
def rope (s : H.Mark) : H.Route (H.loc H.zero) (H.loc s) :=
  H.sail ((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _)).map H.loc)

lemma rope_eq {s : H.Mark} (q : Path.Homotopic.Quotient H.zero s) :
    H.rope s = H.sail (q.map H.loc) :=
  congrArg (fun v : Path.Homotopic.Quotient _ _ => H.sail (v.map H.loc))
    (Subsingleton.elim _ _)

lemma rope_zero : H.rope H.zero = .refl _ := by
  rw [H.rope_eq (.refl _)]
  simp

lemma rope_sail {s t : H.Mark} (q : Path.Homotopic.Quotient s t) :
    (H.rope s).trans (H.sail (q.map H.loc)) = H.rope t := by
  let p := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath H.zero s)
  rw [H.rope_eq p, H.rope_eq (p.trans q), ← H.sail_trans]
  congr 1
  induction q using Path.Homotopic.Quotient.ind with | mk q =>
  exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans _ _ _).symm

/-- Make an anchor loop from a route, using source and target marking. -/
def moor (s t : H.Mark) (p : H.Route (H.loc s) (H.loc t)) : H.Anchor :=
  ((H.rope s).trans p).trans (H.rope t).symm

lemma moor_anchor (p : H.Anchor) : H.moor H.zero H.zero p = p := by
  unfold moor
  rw [rope_zero]
  rw [Site.FPath.refl_trans]; exact Site.FPath.trans_refl p

lemma moor_sail {s t : H.Mark} (q : Path.Homotopic.Quotient s t) :
    H.moor s t (H.sail (q.map H.loc)) = 1 := by
  rw [moor, rope_sail, Site.FPath.trans_symm]
  rfl

end Hall

namespace ArithmeticSystem

open Matrix

variable {p : ℕ} [Fact p.Prime] {H : Hall}
variable {I : Type} [DecidableEq I] [Fintype I]

variable (X : ArithmeticSystem p H I)

def onAnchor : H.Anchor →* GL I ℚ_[p] where
  toFun := X.tr H.zero H.zero
  map_one' := X.tr_refl _
  map_mul' a b := X.tr_trans _ _ _ b a

lemma tr_rope (s) : X.tr H.zero s (H.rope s) = 1 := X.tr_sail _ _ _

lemma onAnchor_moor (s t) (q : H.Route (H.loc s) (H.loc t)) :
    X.onAnchor (H.moor s t q) = X.tr s t q := by
  change X.tr _ _ _ = _
  rw [Hall.moor, tr_trans _ _ t, tr_trans _ _ s, tr_symm, tr_rope, tr_rope, inv_one,
    mul_one, one_mul]

namespace Integral
variable {X} (h : X.Integral)

lemma up_injective : Function.Injective
    (GeneralLinearGroup.map (n := I) (algebraMap ℤ_[p] ℚ_[p])) := by
  intro a b e
  ext i j : 2
  exact Subtype.ext (congrArg (fun g => g.val i j) e)

include h
def trZ (s t : H.Mark) (q : H.Route (H.loc s) (H.loc t)) : GL I ℤ_[p] :=
  (h s t q).choose

@[simp] lemma up_trZ (s t) (q : H.Route (H.loc s) (H.loc t)) :
    GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) (h.trZ s t q) = X.tr s t q :=
  (h s t q).choose_spec

def onAnchorZ : H.Anchor →* GL I ℤ_[p] where
  toFun := h.trZ _ _
  map_one' := by
    apply up_injective
    rw [up_trZ, map_one]
    exact X.tr_refl _
  map_mul' a b := by
    apply up_injective
    rw [up_trZ, map_mul, up_trZ, up_trZ]
    exact X.tr_trans _ _ _ b a

lemma up_onAnchorZ (p : H.Anchor) :
    GeneralLinearGroup.map (algebraMap _ _) (h.onAnchorZ p) = X.onAnchor p :=
  h.up_trZ _ _ _

lemma onAnchorZ_moor (s t) (q : H.Route (H.loc s) (H.loc t)) :
    h.onAnchorZ (H.moor s t q) = h.trZ s t q :=
  up_injective (by rw [up_onAnchorZ, onAnchor_moor, up_trZ])

-- cf the étale sign conventions for iterated periods
lemma continuous_trZ (s t) : Continuous (h.trZ s t) := by
  have hc : Continuous fun q =>
      GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) (h.trZ s t q) := by
    simp_rw [up_trZ]
    exact X.continuous_tr s t
  obtain ⟨hc,hc'⟩ := Units.continuous_iff.mp hc
  exact Units.continuous_iff.mpr
    ⟨continuous_matrix fun i j => continuous_induced_rng.mpr (hc.matrix_elem i j),
     continuous_matrix fun i j => continuous_induced_rng.mpr (hc'.matrix_elem i j)⟩

lemma continuous_onAnchorZ : Continuous h.onAnchorZ :=
  h.continuous_trZ _ _

end Integral
end ArithmeticSystem
end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
