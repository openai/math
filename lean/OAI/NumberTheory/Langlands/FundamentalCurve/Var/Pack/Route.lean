module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pack.Through
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Structural relabellings
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d l : Machine D.P} {E F : N} {A B : Shape} {ι κ τ : Type}
variable {X Y Z G : N} {g : Gallery D} {s : Session g ι} {t : Session g κ}

namespace Pack
namespace Through
variable (P : Pack s E X) (V : Pack t F Y)

lemma braid :
    (P.pair V).Through (V.pair P) (Equiv.sumComm ..) (tBraid ..) (tBraid ..) := by
  refine ⟨Machine.braid .., Machine.braid .., ?_, ?_, ?_⟩
  · rintro (i|i) <;> rfl
  · apply Machine.Emb.ext <;> rintro (i|i) <;> rfl
  · simp only [Pack.pair]
    refine Eq.trans (b :=
      (P.load ⊗ₐ V.load) ≫ₐ (tInterchange ..).hom ≫ₐ
        (((s.scene.onPair t.scene).hom ≫ₐ (s.scene.braid t.scene).coh.hom)
          ⊗ₐ (tBraid E F).hom)) ?_ ?_
    · unfold weave
      strings
    · rw [Machine.braid_coh]
      unfold weave tInterchange
      strings

lemma assoc {r : Session g τ} (W : Pack r G Z) :
    ((P.pair V).pair W).Through (P.pair (V.pair W))
      (Equiv.sumAssoc ..) (tAssoc ..) (tAssoc ..) := by
  refine ⟨.assoc .., .assoc .., ?_, ?_, ?_⟩
  · rintro ((i|i)|i) <;> rfl
  · apply Machine.Emb.ext <;> rintro ((i|i)|i) <;> rfl
  · rw [Machine.Iso.assoc_coh]
    simp only [Pack.pair]
    unfold weave Machine.onPair tInterchange
    strings

lemma lunit :
    ((Pack.one g Empty).pair P).Through P
      (Equiv.emptySum ..) (tLUnit ..) (tLUnit ..) := by
  refine ⟨.lunit .., .lunit .., ?_, ?_, ?_⟩
  · rintro (i|i); exact Empty.elim i; rfl
  · apply Machine.Emb.ext <;> rintro (i|i) <;> first | exact Empty.elim i | rfl
  · rw [Machine.Iso.lunit_coh]
    simp only [Pack.pair, Pack.one]
    unfold weave Machine.onPair tInterchange
    strings

lemma runit :
    (P.pair (Pack.one g Empty)).Through P
      (Equiv.sumEmpty ..) (tRUnit ..) (tRUnit ..) := by
  refine ⟨.runit .., .runit .., ?_, ?_, ?_⟩
  · rintro (i|i); rfl; exact Empty.elim i
  · apply Machine.Emb.ext <;> rintro (i|i) <;> first | exact Empty.elim i | rfl
  · rw [Machine.Iso.runit_coh]
    simp only [Pack.pair, Pack.one]
    unfold weave Machine.onPair tInterchange
    strings

end Through

lemma read_right (P : Pack s E X) (V : Pack t F Y)
    {b : Book g κ m} (h : t.Sees b)
    {T : Rule m F} (ht : D.Formula T) :
    (P.pair V).read (b.reindex .inr)
      (Rule.push (tBraid F E).hom (Rule.amplify T ⊤)) =
    (⊤ : Sb X).tensor (V.read b T) := by
  have e := (Through.braid V P).read (h.left s)
    (.amplify ht (⊤ : Sb E))
  rw [read_left V P h ht, Sb.braid_push_tensor] at e
  exact e

end Pack
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
