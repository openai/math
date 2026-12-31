module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pack
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Pair packs
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open CategoryTheory.Langlands

open scoped Ac

section
variable {N : Ac.{0}} [Abel N] [Tensor N]
variable {X Y Z E F : N}

/-- Interleave outputs. -/
def weave (e : IsoA (X ⊗ₒ Y) Z) (E F) :
    IsoA ((X ⊗ₒ E) ⊗ₒ Y ⊗ₒ F) (Z ⊗ₒ E ⊗ₒ F) :=
  (tInterchange ..).trans (e.tensor (.refl _))

variable [TensorExact N]

lemma weave_wing (e : IsoA (X ⊗ₒ Y) Z) (U : Sb (X ⊗ₒ E)) (V : Sb Y) (W : Sb F) :
    (weave e E F).hom.push (U.tensor (V.tensor W)) = wing (tote e V U) W := by
  rw [wing, tote, Rule.tensor_push_r, ← Sb.assoc_push_tensor, ← Mor.seq_push, ← Mor.seq_push]
  apply congrArg (fun f => Mor.push f _)
  unfold leanRight weave
  unfold tInterchange
  strings

lemma weave_tensor (e : IsoA (X ⊗ₒ Y) Z) (U : Sb X) (P : Sb E) (V : Sb Y) (W : Sb F) :
    (weave e E F).hom.push ((U.tensor P).tensor (V.tensor W)) =
    (e.hom.push (U.tensor V)).tensor (P.tensor W) := by
  rw [weave_wing, tote.tensor_eq, wing, Sb.assoc_push_tensor]

end

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d l : Machine D.P} {E F : N} {A B : Shape} {ι κ τ : Type}
variable {X Y Z G : N} {g : Gallery D} {s : Session g ι} {t : Session g κ}

namespace Pack

variable (P : Pack s E X) (V : Pack t F Y)

@[instance_reducible]
def one (g : Gallery D) (ι : Type) : Pack (Session.one g ι) (tUnit N) (tUnit N) where
  load := (tLUnit _).inv ≫ₐ ((tRUnit _).inv ▷ₐ _)
  monic := (tLUnit _).inv_monic.seq ((tRUnit _).inv_monic.tensor (IsoA.refl _).hom_monic)
  range := by
    erw [D.scene.empty, Sb.top_tensor_top]
    exact ((tLUnit _).inv_epic.seq ((tRUnit _).inv_epic.tensor (IsoA.refl _).hom_epic)).range

@[instance_reducible]
def pair : Pack (s.pair t) (E ⊗ₒ F) (X ⊗ₒ Y) where
  load := (P.load ⊗ₐ V.load) ≫ₐ (weave (s.scene.onPair t.scene) E F).hom
  monic := (P.monic.tensor V.monic).seq (weave ..).hom_monic
  range := by
    rw [Mor.range_seq, Mor.range_tensor, P.range, V.range, weave_tensor,
      Sb.top_tensor_top, D.scene.pair]

/-- Two amplifications combine as one. -/
lemma amp_pair (G H : N) :
    ((P.amp G).pair (V.amp H)).Slides ((P.pair V).amp _)
      (tInterchange ..).hom (tInterchange ..).hom := by
  simp only [Slides, pair, amp, weave]
  unfold tInterchange
  strings

lemma read_left {b : Book g ι m} (h : s.Sees b)
    {T : Rule m E} (ht : D.Formula T) :
    (P.pair V).read (b.reindex .inl) (Rule.amplify T ⊤) =
    (P.read b T).tensor ⊤ := by
  apply (P.pair V).monic.push_injective
  rw [(P.pair V).loading (h.left t) (.amplify ht ⊤)]
  dsimp only [pair]
  rw [Mor.seq_push, Sb.push_tensor, P.loading h ht, Mor.push_top, V.range,
    weave_wing, Rule.amplify, h.showing_left,
    (Rule.Template.structural D.scene D.badge ht).pair]

end Pack
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
