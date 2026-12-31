module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Register
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Descent

/-!
# Effective Cartier equations

Paper 3 Proposition cart:equations. Equations, i.e. brackets x (of positive
or signed profile), transform as a torsor under the regular units. They are
meromorphic units (in fact fractions even in the usual total quotient
ring, taking regular non-zero-divisors as denominators). Thus one can take
the torsor of inverse equations as the frame torsor for the line bundle.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

open CategoryTheory FundamentalCurve Sites Forms Filter Topology

variable {k : Type} [Field k] {D : Display k} {P : Type}
  (U : Setup D P) [AddCommGroup P] [Module ℝ P] [Lattice P] [U.Good]


variable {U} {b : Bool} {X : D.Test} {p : P} {x y : (U.N X)ˣ} {s : U.ord.S}

lemma nib_ordinary {x} (hb : (U.dec X).pb = ⊤)
    (ok : (U.dec X).DOk (U.nib s X x))
    (h : ∀ i, ∃ t, U.ord.inc s X t = x i) :
    U.PaidNib b s X x := by
  refine ⟨ok, fun _ => U.family.circle_star X (U.family.pbVal.le_close X ?_)⟩
  refine ⟨_,ok,?_,rfl⟩
  refine ⟨0,le_rfl,0,le_rfl,by simp,fun i => ?_⟩
  obtain ⟨t,e⟩ := h i
  let z : (U.dec X).Pb := ⟨t,by rw [hb];trivial⟩
  refine ⟨Trop.pair k z, ?_⟩
  rw [smul_zero, add_zero, add_zero, Trop.map_pair, abs_of_nonneg (nib_nonneg _ _ _ _ i),
    nib, ← e, ← ConcreteCategory.comp_apply, U.inc_toMer]
  exact le_rfl


variable [Points k]

/-- Existence on every test; in particular the Cartier equations cover. -/
def Written (U : Setup D P) [U.Good] : Prop :=
  ∀ (p : P), 0 ≤ p → ∀ X b, ∃ x, U.Bracket b X p x ∧ U.Letter b X x.val

variable [HaveOmega k] [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]

lemma written (hc : U.RedChart X) (ha : U.Abundant X)
    (hb : (U.dec X).pb = ⊤) : U.Written := by
  intro p hp Y b
  obtain ⟨s,u,e,ord⟩ := ha p hp
  have r : U.Bracket b X p (U.crest X s u) := by
    have l : U.Seal X p (U.crest X s u) (U.watermark X s u) := ⟨s,u,e,rfl,rfl⟩
    exact ⟨_,l.stamp fun _ => (hc.presented.mpr l.presented).lifted⟩
  have q : U.Quill b s X (body u) :=
    ⟨e.forward.mono .zero hp, nib_ordinary hb
      ((paidNib_body (b:=false) (u:=u) ⟨e.ok,by simp⟩).ok) ord⟩
  obtain ⟨f⟩ := hc.reaches Y
  exact ⟨_,r.pull f, q.stroked.letter.pull f⟩

variable [IsSite D]

/-- Change-of-frame criterion. -/
lemma Bracket.translate (h : U.Bracket b X p x) :
    U.Bracket b X p (x*y) ↔ U.Letter b X y ∧ U.Letter b X (y⁻¹).val := by
  rw [← bracket_zero]
  exact ⟨fun j => by simpa using h.inv.mul j, fun j => by simpa using h.mul j⟩


namespace Written

variable (w : U.Written)
include w

omit [HaveOmega k] [IsSite D] in
/-- Signed profile. -/
theorem exists_bracket : ∃ x, U.Bracket b X p x :=
  let ⟨_,h,_⟩ := w p⁺ (posPart_nonneg _) X b
  let ⟨_,j,_⟩ := w p⁻ (negPart_nonneg _) X b
  ⟨_, by rw [← posPart_sub_negPart p, sub_eq_add_neg]; exact h.mul j.inv⟩

/-- Effectivity: the equation is regular (and certainly not a zero divisor,
since invertible in N). -/
theorem effective (h : U.Bracket b X p x) (hp : 0 ≤ p) : U.Letter b X x := by
  obtain ⟨y,g,l⟩ := w p hp X b
  have a := (g.translate (y:=y⁻¹*x)).mp (by simpa)
  rw [← mul_inv_cancel_left y x]
  exact l.mul a.1

/-- The equation becomes regular on multiplication by a regular equation. -/
theorem fraction (h : U.Bracket b X p x) :
    ∃ y : (U.N X)ˣ, U.Letter b X y ∧ U.Letter b X (x*y).val := by
  obtain ⟨y,g,l⟩ := w p⁻ (negPart_nonneg _) X b
  refine ⟨y,l,w.effective (h.mul g) ?_⟩
  exact neg_le_iff_add_nonneg'.mp le_sup_left

end Written
end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
