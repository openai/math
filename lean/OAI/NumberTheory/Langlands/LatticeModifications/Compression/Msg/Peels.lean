module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Limit
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# A width criterion on a message

`w.Peels R δ h`: can approximately peel off any independent shift
supported in the cube of radius R (any tags). Mean residual error in blur
units ≤ δ; log cost of extra padding letters ≤ h plus log shift alphabet size.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open Real (log)
open scoped BigOperators

variable {ι B : Type} [Fintype ι] [AddCommGroup B] {M : Lab finiteKit}

namespace Msg

/-- Specification for a single peeling: a shift `g` on Z, extra padding
P, remaining letters Q. Mean error in blur units ≤ δ, tag-preserving.
The inverse relabeling `e` expresses the message in new coordinates. -/
structure Peel (w : Msg ι B M) {Z P Q : Type}
    [Fintype Z] [Fintype Q]
    (g : Z → G ι B) (e : (Z × Q) ≃ (M × P)) (r : Q → G ι B)
    (δ h : ℝ) : Prop where
  bit (s : Smooth ι M) (hs : w.smooth = some s) (z z' : Z) (q : Q) :
    s.bit (e (z, q)).1 = s.bit (e (z', q)).1
  tag (z : Z) (q : Q) : (w.m (e (z, q)).1).2 = (g z).2 + (r q).2
  err : 𝔼 i, ‖scaled w.σ ((w.m (e i).1).1 - ((g i.1).1 + (r i.2).1))‖ ≤ δ
  pad : log (Nat.card P) ≤ h + log (Nat.card Z)

/-- Width criterion on any set of real shifts. -/
def PeelsSet (w : Msg ι B M) (S : Set (V ι)) (δ h : ℝ) : Prop :=
  ∀ {Z : Type} [Fintype Z] [Nonempty Z] (g : Z → G ι B),
    (∀ z, (g z).1 ∈ S) →
    ∃ (P Q : Lab finiteKit) (_ : Fintype Q) (e : (Z × Q) ≃ (M × P)) (r : Q → G ι B),
      w.Peel g e r δ h

/-- Width criterion. -/
def Peels (w : Msg ι B M) (R δ h : ℝ) : Prop :=
  w.PeelsSet {x | ‖x‖ ≤ R} δ h

lemma Peel.mono {w : Msg ι B M} {Z P Q : Type} [Fintype Z] [Fintype Q]
    {g : Z → G ι B} {e : (Z × Q) ≃ (M × P)} {r : Q → G ι B}
    {δ h δ' h' : ℝ} (p : w.Peel g e r δ h) (hδ : δ ≤ δ') (hh : h ≤ h') :
    w.Peel g e r δ' h' :=
  ⟨p.bit, p.tag, p.err.trans hδ, p.pad.trans (by gcongr)⟩

lemma PeelsSet.mono {w : Msg ι B M} {S S' : Set (V ι)} {δ h δ' h' : ℝ}
    (p : w.PeelsSet S δ h) (hS : S' ⊆ S) (hδ : δ ≤ δ') (hh : h ≤ h') :
    w.PeelsSet S' δ' h' := by
  intro Z _ _ g hg
  obtain ⟨P, Q, _, e, r, he⟩ := p g fun z => hS (hg z)
  exact ⟨P, Q, inferInstance, e, r, he.mono hδ hh⟩

lemma Peels.mono {w : Msg ι B M} {R δ h R' δ' h' : ℝ} (p : w.Peels R δ h)
    (hR : R' ≤ R) (hδ : δ ≤ δ') (hh : h ≤ h') : w.Peels R' δ' h' :=
  PeelsSet.mono p (fun _ hx => le_trans hx hR) hδ hh

end Msg

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
