module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Hinge

/-!
# Boxes on a face
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory Supply PIT Filter
open scoped Ac

variable {I : Type} {M : Machine I}

def faceAt (H : Hedge M) (A : Face) : Hedge M :=
  { H with st.F := A }

lemma faceAt_le (H : Hedge M) {A : Face} (sub : A ⊆ H.st.F) :
    (faceAt H A).Grown ≤ H.Grown := by
  intro a ha
  have ss : A.slots ⊆ H.st.F.slots := Finset.image_subset_image sub
  have up : ∀ x : Col → ℚ, A.supports x → H.st.F.supports x :=
    fun _ hx c hc => hx c (fun h => hc (sub h))
  refine ⟨{ ha.usage with fits := ha.usage.fits.mono ?_ },
    { ha.width with supports := up _ ha.width.supports,
                    current := ha.width.current.mono fun _ => up _ }, ha.bound⟩
  exact fun _ h => ⟨fun t ht => ss (h.1 t ht),
    fun t ht k l hk => sub (h.2 t ht k l hk)⟩

@[ext] structure Crate (A : Face) where
  lower : Col → ℚ
  upper : Col → ℚ
  lt : ∀ t ∈ A, lower t < upper t

namespace Crate
variable {A : Face} (B : Crate A)

def inside (w : Col → ℚ) : Prop :=
  ∀ t ∈ A, B.lower t < w t ∧ w t < B.upper t

def cell (H : Hedge M) (a : Grain M.N) : Prop :=
  (faceAt H A).Grown a ∧ B.inside a.width

lemma relax (H : Hedge M) (sub : A ⊆ H.st.F) : B.cell H ≤ H.Grown :=
  fun a h => faceAt_le H sub a h.1

abbrev cells (H : Hedge M) (v : Viewer M) : Type :=
  Yard H.st.U v H.region (B.cell H)

def pour (H : Hedge M) (v : Viewer M) (sub : A ⊆ H.st.F) :
    B.cells H v ⥤ Raw H v :=
  Yard.lift _ _ _ (B.relax H sub)

instance (H : Hedge M) (v : Viewer M) (sub : A ⊆ H.st.F) :
    (B.pour H v sub).Additive := by unfold pour cells Raw; infer_instance

instance (H : Hedge M) (v : Viewer M) (sub : A ⊆ H.st.F) :
    (B.pour H v sub).Full := by unfold pour cells Raw; infer_instance

instance (H : Hedge M) (v : Viewer M) (sub : A ⊆ H.st.F) :
    (B.pour H v sub).Faithful := by unfold pour cells Raw; infer_instance

/-- Strict interior on the face, zero outside. -/
def Core (w : Col → ℚ) : Prop := A.supports w ∧ B.inside w

lemma core_exists : ∃ w, B.Core w := by
  refine ⟨fun t => if t ∈ A then (B.lower t+B.upper t)/2 else 0,
    fun _ h => ite_eq_right h, fun t h => ?_⟩
  dsimp
  rw [ite_eq_left h]
  constructor <;> linarith [B.lt t h]

variable {B} {r s : Col → ℚ}

lemma Core.min (h : B.Core r) (k : B.Core s) : B.Core (r ⊓ s) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rw [Pi.inf_apply, h.1 t ht, k.1 t ht, inf_idem]
  · exact ⟨lt_min (h.2 t ht).1 (k.2 t ht).1,
      lt_of_le_of_lt inf_le_left (h.2 t ht).2⟩

lemma core_width {H : Hedge M} {v : Viewer M} (a : B.cells H v) :
    B.Core a.grain.width :=
  ⟨a.grown.1.width.supports, a.grown.2⟩

lemma Core.smaller (h : B.Core r) :
    ∃ s, B.Core s ∧ ∀ t ∈ A, s t < r t := by
  let B' : Crate A := ⟨B.lower, r, fun t ht => (h.2 t ht).1⟩
  obtain ⟨s, k⟩ := B'.core_exists
  exact ⟨s, ⟨k.1, fun t ht => ⟨(k.2 t ht).1,
    (k.2 t ht).2.trans (h.2 t ht).2⟩⟩, fun t ht => (k.2 t ht).2⟩

end Crate
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
