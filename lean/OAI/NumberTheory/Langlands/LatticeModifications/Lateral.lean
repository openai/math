module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Landing
public import OAI.NumberTheory.Langlands.LatticeModifications.Viewlet
public import OAI.NumberTheory.Langlands.LatticeModifications.Remark
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.CrossNear
public import OAI.NumberTheory.Langlands.LatticeModifications.Strings

/-! # Remarking along a landing group -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall Scene Filter Set _root_.Topology MulOpposite

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {B : Type} [Fintype B] [DecidableEq B]
  {Q : Shape (l.roster B)} {C : Scene Q l.field}

namespace Campaign

variable {D : Type}

structure Lateral (L : Landing l B D) (J : Type) [Group J] [TopologicalSpace J]
    [MulAction Jᵐᵒᵖ D] (C : Scene Q l.field) [SMul J C.Strings] where
  turn : J → (B → l.J)
  cont : Continuous turn
  shift (g : J) (x) : C.shift (turn g) x = g • x
  stable (g : J) : MapsTo (op g • ·) L.support L.support
  label (g : J) (z) (hz : z ∈ L.support) (i) : letI := l.action
    L.label (op g • z) i = op (turn g i) • L.label z i

end Campaign

namespace Viewlet

variable {w : Viewlet l y B} {Z : Finset ℕ} (hv : w.Views Z)
  {v : Venue l y}

def Views.undo (g : B → l.J) : Z → l.J :=
  fun k => (g (hv.index.symm k))⁻¹

lemma Views.label_undo (g : B → l.J) (x : v.Pose Z) (i) :
    letI := l.action
    hv.label (x.remark (hv.undo g)) i = op (g i) • hv.label x i := by
  let := l.action
  change op ((g (hv.index.symm (hv.index i)))⁻¹⁻¹) • hv.label x i = _
  rw [inv_inv, Equiv.symm_apply_apply]

lemma Sees.strings_undo (h : w.Sees v C) (g : B → l.J) (x : v.Pose Z) :
    h.strings hv.mem (x.remark (hv.undo g)) =
      C.shift g⁻¹ (h.strings hv.mem x) := by
  cases h; funext i
  change l.field.shift _ (g (hv.index.symm (hv.index i)))⁻¹ _ = _
  rw [Equiv.symm_apply_apply]; rfl

end Viewlet

namespace Wall.Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C C' : Scene S F}

/-- Open stabilizers to every depth. -/
def Soft (C : Scene S F) :=
  ∀ d x g, ∀ᶠ h in 𝓝 g, C.Near (.const d) (C.shift g x) (C.shift h x)

lemma CrossNear.shifted {x : C.Strings} {y : C'.Strings} {d} (h : CrossNear d x y)
    (g : R.JAll) : CrossNear d (C.shift g x) (C'.shift g y) where
  lat i j := (h.lat i j).smul (.refl ..)
  aux := h.aux

lemma Near.shifted {x y : C.Strings} {d} (h : C.Near d x y) (g : R.JAll) :
    C.Near d (C.shift g x) (C.shift g y) :=
  (h.crossNear.shifted g).near

lemma Near.shift_back {x y : C.Strings} {d} {g : R.JAll} (h : C.Near d (C.shift g x) y) :
    C.Near d x (C.shift g⁻¹ y) := by
  simpa [← shift_mul] using h.shifted g⁻¹

end Wall.Scene

namespace Campaign
open MGL


variable {D J : Type} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D] [SMul J C.Strings]
  {L : Landing l B D}

lemma Lateral.following (t : Lateral L J C)
    {I : Type*} {U : Ultrafilter I} (z : I → D) (P : Plaques J D)
    (n : ℕ)
    (h : ∀ᶠ i in (U : Filter I), z i ∈ L.support ∧ ∀ b, L.label (z i) b ∈ S.levels n) :
    ∃ a : P.Stone, Following L.Bounded U z a := by
  obtain ⟨a,-,ha⟩ := isCompact_iff_ultrafilter_le_nhds.mp isCompact_univ
    (f := U.map (P.diagram ∘ z)) (by simp)
  refine ⟨a, ?_, ha⟩
  intro g
  let K : Set (B → AutoSpace S.n F) :=
    univ.pi fun b => ((insertPrime (l.localize (t.turn g b)))⁻¹ • ·) '' (S.levels n)
  have hK : IsCompact K := isCompact_univ_pi fun b =>
    (S.levels.isCompact _).image (continuous_const_smul _)
  refine ⟨L.support ∩ L.label ⁻¹' K, ⟨inter_subset_left,K,hK,fun _ h => h.2⟩, ?_⟩
  filter_upwards [h] with i hi
  refine ⟨t.stable g hi.1, ?_⟩
  change L.label (op g • z i) ∈ K
  exact fun b _ => ⟨_,hi.2 b,(t.label g _ hi.1 b).symm⟩
