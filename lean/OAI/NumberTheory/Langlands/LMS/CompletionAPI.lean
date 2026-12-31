module

public import OAI.NumberTheory.Langlands.LMS.Family

/-!
# Completion of local metric systems
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS

universe u

structure Completion {C : Ac} [Tensor C] [Rows C] {t : Bool} (S : LMS C t) where
  space : LMS C
  emb : S.Embedding space
  dense (A) : DenseRange (emb.toFun (A := A))

class CompletionTheory : Prop where
  exists_completion {C : Ac.{u}} [Tensor C] [Rows C] {t : Bool} (S : LMS C t) :
    Nonempty S.Completion

end OAI.NumberTheory.Langlands.LMS
