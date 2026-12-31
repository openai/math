module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Rig.Follow

/-!
# Labels using one diagonal only
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Rig

open ArithmeticIntersections FundamentalCurve Vertical Tower _root_.MeasureTheory
variable {B : Base} (T : Tower B) {I J : Type} {x : I} {y : J}

/-- The fresh diagonal. -/
abbrev freshDiag (x : I) : {i // i ≠ some x} := ⟨none, by simp⟩

open Classical in
def solo (x : I) (p : Profile T.K) : Label (some x) (Level.full (T := T)) .loss :=
  .loss {
    val i := if i = freshDiag x then -p.toFun else 0
    good i := by
      split <;> [exact p.isSignal.neg; exact .zero]
  } Pattern.at_full (by
    intro i z
    change (if i = freshDiag x then -p.toFun else 0) z ≤ 0
    split <;> simp)

variable (p q : Profile T.K)

@[simp] theorem solo_here (z) :
    (solo T x p).pat.val (freshDiag x) z = -p z := by simp [solo, Label.loss]

theorem solo_else {i} (h : i ≠ freshDiag x) (z) :
    (solo T x p).pat.val i z = 0 := by simp [solo, Label.loss, h]

theorem solo_weight :
    (solo T x p).pat.weight = -p.mass := by
  unfold Pattern.weight
  rw [finsum_eq_single _ (freshDiag x)]
  · simp [Profile.mass, integral_neg]
  · intro i h
    simp [solo_else T p h]

/-- Translate p to be disjoint from itself. -/
theorem translate : ∃ z, p ⊓ p.right z = 0 := by
  have c := p.hasCompactSupport
  have h : (fun w : T.Z × T.Z => w.2⁻¹ * w.1) '' (tsupport p ×ˢ tsupport p) ≠ Set.univ :=
    ((c.prod c).image (by fun_prop)).ne_univ
  obtain ⟨z,hz⟩ := Set.nonempty_compl.mpr h
  refine ⟨z,?_⟩
  ext a
  by_cases h₁ : p a = 0
  · simp [h₁]
  by_cases h₂ : p (a * z⁻¹) = 0
  · simp [h₂]
  exact (hz ⟨⟨a,a * z⁻¹⟩, ⟨subset_closure h₁, subset_closure h₂⟩, by simp⟩).elim

theorem solo_disjoint (h : p ⊓ q = 0) : solo T x p ⊔ solo T x q = 0 := by
  ext i z
  by_cases e : i = freshDiag x
  · have hh := congrArg (fun f : Profile T.K => f z) h
    simp only [Profile.inf_apply, Profile.zero_apply] at hh
    simp [e, ← neg_inf, hh]
  simp [solo_else T _ e]

theorem solo_pair : solo T x (p ⊔ q) = solo T x p ⊓ solo T x q := by
  ext i z
  by_cases e : i = freshDiag x
  · simp [e, neg_sup]
  simp [solo_else T _ e]

abbrev sway (x : I) (z : T.Z) : Move T (some x) (some x) := .motion (T.here none z)

theorem sway_factor (z) : (sway T x z).factor = 1 := by
  simp [Move.factor, sway, Move.motion, T.here_ne]

theorem sway_after (z) :
    (incl (add I) rfl).seq (sway T x z) = incl (add I) rfl := by
  refine Move.ext rfl ?_
  funext i
  simp [Move.seq, sway, Move.motion, add, T.here_ne]

theorem sway_solo (z) :
    (sway T x z).label le_rfl le_rfl (solo T x p) = solo T x (p.right z) := by
  ext i a
  change ((sway T x z).pat (solo _ _ _).pat).val ((sway T x z).diag i) a = _
  rw [Move.pat_diag, sway_factor]
  by_cases e : i = freshDiag x
  · simp [e, sway, Move.motion, T.here_ne, T.here_self]
  simp [solo_else T _ e]

theorem extra_solo {e : I ↪ J} (he : e x = y) :
    (incl (T := T) _ (extra_maps he)).label le_rfl le_rfl (solo T x p) = solo T y p := by
  let m := incl (T := T) _ (extra_maps he)
  ext j z
  change (m.pat (solo T x p).pat).val j z = _
  have h : m.diag (freshDiag x) = freshDiag y := rfl
  by_cases r : j ∈ Set.range m.diag
  · obtain ⟨i,rfl⟩ := r
    rw [Move.pat_diag]
    by_cases a : i = freshDiag x
    · rw [a, h]
      simp [m, Move.factor]
    have b : m.diag i ≠ freshDiag y := h ▸ m.diag.injective.ne a
    simp [solo_else T _ a, solo_else T _ b]
  rw [Move.pat_off _ _ r, solo_else T _ (fun e => r ⟨_, h.trans e.symm⟩)]
  rfl

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Rig
