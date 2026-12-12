module

public import OAI.NumberTheory.Transcendence.Geo.SA.BettiRel
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkShellClass

/-!
# Effective shell classes

Semidecision by recursion on degree, using semialgebraic presentation
of shell faces. This will allow us to search for marked classes in
measurement.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective.ShellEff
open MumfordTate.M Betti Geo
open scoped BettiEff BettiRel

instance {r : ℕ} {X : Type} [TopologicalSpace X] [SACode X] : ERep (Shell r X) where
  task S := INPUT i, esa (fun x => x ∈ S.face i)

local macro "SH " X:ident ppSpace r:ident ppSpace S:ident ", " t:term : term =>
  `(BSpace $X, INPUT ($r:ident : ℕ) ($S:ident : Shell $r $X), $t)

@[scoped effect] lemma face :
    Can (SH X r S, INPUT i, esa (fun x => x ∈ S.face i)) := by
  eff_intro' X r (S,h)
  eff_apply h

variable [ESABase]

@[scoped effect] lemma front :
    Can (SH X r S, esa (fun x => x ∈ S.front)) := by
  simp only [Shell.front, Set.mem_iUnion]
  esa_eff

@[scoped effect] lemma seam :
    Can (SH X r S, esa (fun x => x ∈ S.seam)) := by
  simp only [Shell.seam, Set.mem_inter_iff]
  esa_eff

@[scoped effect] lemma smaller :
    Can (BSpace X, INPUT (r : ℕ) (S : Shell (r+1) X), getE S.smaller) := by
  eff_intro' X r S i
  simp only [Shell.smaller_face, Set.mem_preimage]
  eff_apply esa.comp _ _ _ (fun x => x ∈ S.face i.castSucc) Subtype.val
  all_goals esa_eff

@[scoped effect] lemma arrows :
    Can (SH X r S,
      getE S.incFront ∧ₑ getE S.incLast ∧ₑ getE S.toFront ∧ₑ getE S.toLast) := by
  unfold Shell.incFront Shell.incLast Shell.toFront Shell.toLast
  esa_eff

local notation "B" => cochains ℤ

@[scoped effect] lemma ops :
    Can (BSpace X, cxOps (Shell.value B X)) := by
  eff_intro' X
  eff_change cxOps (cochain ℤ X)
  eff

@[scoped effect] lemma exc :
    Can (SH X r S, getE (S.exc B)) := by
  unfold Shell.exc
  eff

@[scoped effect] lemma edge :
    Can (SH X r S, getE (S.edge B)) := by
  unfold Shell.edge
  eff

@[scoped effect] lemma seamBoundary :
    Can (BSpace X, INPUT (r : ℕ) (S : Shell (r+1) X), getE (S.seamBoundary B)) := by
  unfold Shell.seamBoundary
  eff

omit [ESABase]
variable [BettiCompute] [FreeAbAPI]

lemma isClass [ESATheory] :
    Can (INPUT (a : Shell.Seed B) (r : ℕ),
      ESPACE X, INPUT (S : Shell r X) (x : S.Group B), semi (S.IsClass B a x)) := by
  eff_intro a
  eff_rec ih on r => r
  eff_destruct! r with [] [r]
  · eff_intro' X S x
    rw [Shell.isClass_zero]
    unfold Shell.stop
    eff
  · eff_have := ih r (Nat.lt_succ_self r)
    · eff
    eff_intro' X S x
    rw [Shell.isClass_succ]
    eff

end OAI.NumberTheory.Transcendence.Effective.ShellEff
