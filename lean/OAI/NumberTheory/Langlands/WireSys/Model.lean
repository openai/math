module
public import OAI.NumberTheory.Langlands.WireModel
public import OAI.NumberTheory.Langlands.UFrame.Wire

/-! # Ranked diagonal UL on models -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

section
variable {I : Type*} {U : UFrame I} {N : Ac} [Tensor N]
  {S T : I → WireSys N} {L : WireSys N}

def UL.preIso (q : UL U T L) (e : ∀ i, (S i).Emb (T i)) (h : ∀ i, (e i).Surjective) :
    UL U S L where
  cls p := q.cls (fun i => e i (p i))
  surj {X} y := by
    rcases q.surj y with ⟨p,rfl⟩
    choose s hs using fun i => h i (p i)
    exact ⟨s, congrArg q.cls (funext hs)⟩
  tendsto_len p := (q.tendsto_rk (fun i => e i (p i))).congr
    (fun i => (e i).rk_app (p i))
  cls_top := by simp
  cls_bot := by simp
  cls_sup := by intros; simp
  cls_inf := by intros; simp
  cls_map := by intros; simp
  cls_pre := by intros; simp
  cls_cyl := by intros; simp

end

namespace Model

universe u
variable {I : Type u} {N : Ac.{u}} [Tensor N] [Serre.Available.{u}]
  {S : WireSys N} (m : S.Model) (U : UFrame I)

abbrev diagonal := m.wire.seq (U.rankedDiagT m.cat)

def diagonalUL : UL U (fun _ => S) (m.diagonal U).wireSys :=
  (U.rankedDiagWireUL m.wire).preIso (fun _ => m.cut) (fun _ => m.surjective)

theorem diagonalUL_cls {X} (p : I → S.pred X) :
    (m.diagonalUL U).cls p =
      (U.ranked (fun _ => m.cat)).sub (m.diagonal U X) (fun i => m.cut (p i)) := rfl

@[instance_reducible]
def diagonalSquare : WireSquare m.wire (m.diagonal U) :=
  .post _ _ (U.rankedDiag_scales m.cat)

theorem diagonalSquare_cut {X} (p : S.pred X) :
    (m.diagonalSquare U).cut (m.cut p) = (m.diagonalUL U).cls (fun _ => p) := by
  rw [diagonalSquare, WireSquare.post_cut_apply]
  exact U.rankedDiag_sub _ (m.cut p)

end Model
end OAI.NumberTheory.Langlands.WireSys
