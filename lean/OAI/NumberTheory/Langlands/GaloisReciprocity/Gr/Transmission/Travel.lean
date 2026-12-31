module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Access

/-!
# Travel of read inequalities
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open ArithmeticIntersections Mixed
open scoped Ac

open Filter

namespace Transmission

variable {I : Type} {A : I → Base} {V : ∀ i, View (A i)} {B : Base}
  {U : UFrame I} {S : Source V} {Y : Target V B}
  (h : Transmission U S Y) {w u : ℝ}

include h

section Dry

variable [∀ i, (A i).R.Coherent] [B.R.Coherent]
  {x : ∀ i, (V i).Cut w} {y : ∀ i, (V i).Cut u}
  {X : Y.Cut w} {Z : Y.Cut u}

theorem dryLift {f} (hf : S.Admits U w u f)
    (hx : Y.DryRead w x X) (hy : Y.DryRead u y Z)
    (hg : ∀ᶠ i in U.f, (((V i).T w).map ((V i).T u) (f i)).push (x i) ≤ y i) :
    (Y.liftG w u f).push X ≤ Z := by
  rw [← hx.send, ← hy.send, ← h.send_push hf hx.visible,
    (h.push_visible hf hx.visible).le_iff hy.visible]
  exact (h.push_gut hf _).trans ((h.dryAccess hf.dst).mono hg)

theorem dryRad (p) (hu : 0 ≤ u) (hw : u ≤ w)
    (hx : Y.DryRead w x X) (hy : Y.DryRead u y Z)
    (hg : ∀ᶠ i in U.f, ((V i).radG p u w).push (x i) ≤ y i) :
    (Y.t.radTG p u w).push X ≤ Z := by
  rw [ETape.radTG, ← h.lift_rad p hu hw]
  exact h.dryLift (h.balanced.hop p hu hw) hx hy hg

end Dry

variable [∀ i, (A i).R.Complete] [B.R.Complete]
  {p : Nat.Primes} {a b : ℝ}
  {x : ∀ i, (V i).Win w p a b} {y : ∀ i, (V i).Win u p a b}
  {X : Y.Win w p a b} {Z : Y.Win u p a b}

theorem wetLift {f} (hf : S.Admits U w u f)
    (hx : Y.WetRead w p a b x X) (hy : Y.WetRead u p a b y Z)
    (hg : ∀ᶠ i in U.f, (((A i).P.reduce p a b).map (f i)).push (x i) ≤ y i) :
    ((B.P.reduce p a b).map (Y.lift w u f)).push X ≤ Z := by
  obtain ⟨_, hv, _⟩ := h.wetAccess hf.dst p a b
  subst X; subst Z
  exact (h.lift_wet hf p a b _).trans (hv.mono hg)

theorem wetRad (q) (hu : 0 ≤ u) (hw : u ≤ w)
    (hx : Y.WetRead w p a b x X) (hy : Y.WetRead u p a b y Z)
    (hg : ∀ᶠ i in U.f, (((A i).P.reduce p a b).map ((V i).rad q u w)).push (x i) ≤ y i) :
    ((B.P.reduce p a b).map (Y.t.radT q u w)).push X ≤ Z := by
  rw [← h.lift_rad q hu hw]
  exact h.wetLift (h.balanced.hop q hu hw) hx hy hg

theorem wetSlide {a' b' : ℝ}
    {z : ∀ i, (V i).Win w p a' b'} {X' : Y.Win w p a' b'}
    (hw : 0 ≤ w) (ha : a ≤ a') (hb : b ≤ b')
    (hx : Y.WetRead w p a b x X) (hz : Y.WetRead w p a' b' z X')
    (hg : ∀ᶠ i in U.f, (((A i).prime p).slide a b a' b' _).push (x i) ≤ z i) :
    ((B.prime p).slide a b a' b' _).push X ≤ X' := by
  obtain ⟨_, hv, _⟩ := h.wetAccess hw p a' b'
  subst X; subst X'
  exact (h.slide_wet hw p ha hb _).trans (hv.mono hg)

end Transmission

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
