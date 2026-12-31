module

public import OAI.NumberTheory.Langlands.UFrame.RankedSquare
public import OAI.NumberTheory.Langlands.WireSys.Model

/-! Squares between model diagonals. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.Model

universe u
variable {I J : Type u} {N : Ac.{u}} [Tensor N] [Serre.Available.{u}]
  {S T : WireSys N} (m : S.Model) (k : T.Model) (U : UFrame I)

theorem pointwise [HasWireExtensions.{u}] (e : I → S.Emb T) :
    ∃ s : WireSquare (m.diagonal U) (k.diagonal U), ∀ {X} (p : I → S.pred X),
      s.cut ((m.diagonalUL U).cls p) = (k.diagonalUL U).cls (fun i => e i (p i)) := by
  choose r hr using fun i => m.liftModel k (e i)
  refine ⟨U.rankedSquare r, fun {X} p => ?_⟩
  refine (U.rankedSquare_cut r (fun i => m.cut (p i))).trans ?_
  exact congrArg (U.rankedDiagWireUL k.wire).cls (funext fun i =>
    congrArg (fun f => f (p i)) (hr i))

variable {U} {V : UFrame J} (r : V.Reindex U)

@[instance_reducible]
def reindexSquare : WireSquare (m.diagonal U) (m.diagonal V) where
  emb := r.rankedT (fun _ => m.cat)
  iso := (TI.refl (m.diagonal V)).copyEnds (by
    unfold diagonal
    rw [TFun.seq_assoc,r.rankedDiagT_seq]) rfl
  scales := r.ranked_scales (fun _ => m.cat)

theorem reindexSquare_cut {X} (p : I → S.pred X) :
    (m.reindexSquare r).cut ((m.diagonalUL U).cls p) =
      (m.diagonalUL V).cls (fun i => p (r i)) := by
  rw [WireSquare.cut_apply]
  exact (Mor.aid_push _).trans (r.ranked_sub (fun _ => m.cat)
    (m.diagonal U X) (fun i => m.cut (p i)))

end OAI.NumberTheory.Langlands.WireSys.Model
