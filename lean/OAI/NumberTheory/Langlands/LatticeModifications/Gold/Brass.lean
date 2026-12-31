module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.GoldMint

/-! # Stone extension of solid plates -/

@[expose] public section

noncomputable section
open Set Filter Topology

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

open MGL FieldSetup Wall Plaque
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l}

open MulOpposite

structure Brass (l : S.Scope p) : Prop where
  large (A) : letI := (l.setting Unit).action; unitPlaque l A ∈ (l.setting Unit).plaques.large ↔
    letI := l.action; l.geometry.Large A

variable {A B C : Set (Label S)}
  {U : Set (l.setting Unit).Stone}
  (b : Brass l)

def bezel (l : S.Scope p) (A : Set (Label S)) : Set (l.setting Unit).Stone :=
  letI := (l.setting Unit).action
  (l.setting Unit).plaques.extend (unitPlaque l A)

def under (l : S.Scope p) (U : Set (l.setting Unit).Stone) : Set (Label S) :=
  letI := (l.setting Unit).action
  {x | (l.setting Unit).plaques.diagram (fun _ ↦ x) ∈ U}

lemma unit_under (l : S.Scope p) (U : Set (l.setting Unit).Stone) :
    letI := (l.setting Unit).action
    unitPlaque l (under l U) = (l.setting Unit).plaques.diagram ⁻¹' U := rfl

lemma unit_fixed (h : Solid l A) :
    letI := (l.setting Unit).action
    Plaques.Fixed (l.roster Unit).JBox (unitPlaque l A) := by
  let := (l.setting Unit).action
  let := l.action
  intro j hj
  ext x
  change x () ∈ (op (j ()) • ·) ⁻¹' A ↔ x () ∈ A
  rw [h.2 _ ((l.roster Unit).mem_JBox.mp hj ())]

lemma bezel_under (h : IsClopen U) : bezel l (under l U) = U := by
  let := (l.setting Unit).action
  exact (l.setting Unit).plaques.extend_preimage_diagram h

lemma bezel_mono (sub : B ⊆ A) : bezel l B ⊆ bezel l A :=
  letI := (l.setting Unit).action
  closure_mono (image_mono (show unitPlaque l B ⊆ unitPlaque l A from fun _ h ↦ sub h))

namespace Brass
include b

lemma unit_large (h : Solid l A) :
    letI := (l.setting Unit).action
    unitPlaque l A ∈ (l.setting Unit).plaques.large :=
  letI := l.action
  (b.large _).mpr h.1.toLarge

lemma preimage_bezel (h : Solid l A) :
    letI := (l.setting Unit).action
    (l.setting Unit).plaques.diagram ⁻¹' bezel l A = unitPlaque l A := by
  let := (l.setting Unit).action
  exact (l.setting Unit).plaques.diagram_preimage_extend (b.unit_large h)

lemma clopen_bezel (h : Solid l A) : IsClopen (bezel l A) := by
  let := (l.setting Unit).action
  exact (l.setting Unit).plaques.clopen_extend (b.unit_large h)

lemma solid_under (o : IsClopen U) (f : Plaques.Fixed (l.roster Unit).JBox U)
    (c : IsCompact (closure (under l U))) : Solid l (under l U) := by
  let := (l.setting Unit).action
  let := l.action
  refine ⟨⟨(b.large _).mp ((l.setting Unit).plaques.diagram_preimage_mem o),c⟩,?_⟩
  intro j hj
  ext x
  let i : (l.roster Unit).JAll := fun _ ↦ j
  let y : (l.setting Unit).D := fun _ ↦ x
  let D := (l.setting Unit).plaques
  change D.diagram (op i • y) ∈ U ↔ D.diagram y ∈ U
  rw [D.diagram_smul]
  change D.diagram y ∈ (op i • ·) ⁻¹' U ↔ _
  rw [f i ((l.roster Unit).mem_JBox.mpr (fun _ ↦ hj))]

lemma bezel_diff (ha : Solid l A) (hb : Solid l B) :
    bezel l (A \ B) = bezel l A \ bezel l B := by
  let := (l.setting Unit).action
  have e := (l.setting Unit).plaques.extend_preimage_diagram
    ((b.clopen_bezel ha).inter (b.clopen_bezel hb).compl)
  rw [← sdiff_eq, preimage_sdiff, b.preimage_bezel ha,b.preimage_bezel hb] at e
  exact e

end Brass

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
