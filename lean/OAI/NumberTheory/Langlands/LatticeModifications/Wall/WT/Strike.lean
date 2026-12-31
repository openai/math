module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Translate
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canvas

/-!
# Strike

Lift the measurement to marked homology, allowing the full space of
weights.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall


namespace WT
open AG AG.Space Ordnance Plaques

variable {R : Roster} {S : Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ] {d : Dial S σ} {i : R.I}
    [ChowBM R.k] [Biv (Space R.k)] {a : ℕ}
    {p : Prescription A σ i} {j : ℕ} {e : (S.profile i).Aux → ℕ}
    {μ : (A.alcove d).Stamp}

def wide (p : Prescription A σ i) (μ : (A.alcove d).Stamp) (C : Canvas A.D)
    (x : Input S i a) := C.wider (amount p μ x)

lemma wide_inc (C : Canvas A.D) (x : Input S i a) (z) :
    wide p μ C x (C.inc z) = amount p μ x z := C.wider_inc _ _

variable (C : Canvas A.D) [MarkProper R.p R.k R.n R.E] [Good (pt R.k)]

def strike (p : Prescription A σ i) (μ : (A.alcove d).Stamp) :
    MarkCH C.rep (S.profile i).word →ₗ[ℂ] ℂ :=
  Classical.epsilon fun f =>
    ∀ a (x : Input S i a) z, f (MarkCH.inject C.rep x z) = wide p μ C x z

namespace Chamber

variable [R.Valid] (H : Chamber A d i j e p) (t : (A.alcove d).Trusted μ)
include H t

omit [MarkProper R.p R.k R.n R.E] [Good (pt R.k)] in
lemma wide_translate (x : Input S i a) (g : R.J) {b} (h : g.Allows a b) (z) :
    wide p μ C (x.post (bounded.translate _ h) rfl) (C.rep g z) =
      wide p μ C x z := by
  have e : (wide p μ C (x.post (bounded.translate _ h) rfl)).comp (C.use g) =
      wide p μ C x := by
    apply C.ext; intro z
    change wide p μ C _ (C.rep g (C.inc z)) = _
    rw [Canvas.rep_inc, wide_inc, wide_inc]
    exact H.amount_translate t x g h z
  exact DFunLike.congr_fun e z

def family : MarkCH.Family C.rep (S.profile i).word ℂ where
  app a :=
    { toFun := fun x => (wide p μ C x).toLinearMap
      map_zero' := by unfold wide; rw [H.amount_zero t, map_zero]; rfl
      map_add' := fun x y => by unfold wide; rw [H.amount_add t, map_add]; rfl }
  translate h x z := H.wide_translate C t x _ h z
  expand := by
    intro a b h x
    refine LinearMap.ext fun z => ?_
    have r := H.wide_translate C t x 1 (J.allows_one h) z
    rw [bounded.translate_one, map_one, Module.End.one_apply] at r
    exact r

variable [ChowPointAPI R.k] [ProperCancel (Space R.k)]

lemma strike_inject (x : Input S i a) (z) :
    strike C p μ (MarkCH.inject C.rep x z) = wide p μ C x z := by
  have e : ∃ f : MarkCH C.rep (S.profile i).word →ₗ[ℂ] ℂ,
      ∀ a (x : Input S i a) z, f (MarkCH.inject C.rep x z) = wide p μ C x z :=
    ⟨(H.family C t).lift, fun _ => (H.family C t).lift_inject⟩
  exact Classical.epsilon_spec e a x z

lemma strike_zero (x : Input S i a) (h : Negligible j e x) (z) :
    strike C p μ (MarkCH.inject C.rep x z) = 0 := by
  rw [H.strike_inject C t, wide, H.amount_vanish t h, map_zero]
  rfl

lemma grade {n : ℤ} (hne : n ≠ (wordDim (S.profile i).word : ℤ) + (∑ u, e u : ℕ) - j)
    {z} (hz : z ∈ MarkCH.grade C.rep (S.profile i).word n) :
    strike C p μ z = 0 := by
  have h : MarkCH.grade C.rep (S.profile i).word n ≤ LinearMap.ker (strike C p μ) :=
    MarkCH.grade_le_inject _ fun _ x z hx =>
      H.strike_zero C t x (.inr (.inl ⟨-n, by omega, hx⟩)) z
  exact h hz

lemma high (u) (h : (S.profile i).dim u < e u) : strike C p μ = 0 :=
  MarkCH.inject_ext _ fun _ x z => H.strike_zero C t x (.inr (.inr ⟨u,h⟩)) z

end Chamber

end WT
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
