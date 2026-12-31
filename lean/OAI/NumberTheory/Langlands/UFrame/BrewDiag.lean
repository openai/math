module

public import OAI.NumberTheory.Langlands.Brew
public import OAI.NumberTheory.Langlands.Cloud.Emb

/-!
# Diagonal embedding of clouds

Constant sequences.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

open scoped Ac
open Filter

variable [Serre.Available.{0}] [Brew]
variable {I : Type} (U : UFrame I) (B : Cloud)

/-- Diagonal into a brew. -/
@[instance_reducible]
def bdiag : B.Emb (U.brew fun _ => B) where
  F := U.bconst B
  mat {X Y} f := U.bmat _ (U.bconst B X) (U.bconst B Y) fun _ => f
  mat_wire f := U.bmat_wire _ _ _ ((U.bconst B).map f)
  mat_seq {X Y Z} f g :=
    U.bmat_seq _ (U.bconst B X) (U.bconst B Y) (U.bconst B Z) (fun _ => f) (fun _ => g)
  mat_add {X Y} f g :=
    U.bmat_add _ (U.bconst B X) (U.bconst B Y) (fun _ => f) (fun _ => g)
  wr_square {X Y} f Z := by
    change _ ≫ₐ (U.brew fun _ => B).W.wire.map (aid _) =
      (U.brew fun _ => B).W.wire.map (aid _) ≫ₐ _
    rw [AF.map_aid, AF.map_aid, Mor.aid_seq, Mor.seq_aid]
    exact (U.bmat_wr _ (U.bconst B X) (U.bconst B Y) (U.bconst B Z) (fun _ => f)).symm
  mat_rk {X Y} f d :=
    tendsto_nhds_unique (U.tendsto_crk_bmat _ (U.bconst B X) (U.bconst B Y)
      (fun _ => f) d) tendsto_const_nhds

theorem bdiag_mat {X Y : B.N} (f : B.W.Mat X Y) :
    (U.bdiag B).mat f = U.bmat _ (U.bconst B X) (U.bconst B Y) fun _ => f := rfl

theorem bdiag_central [B.Central] : (U.bdiag B).Central :=
  fun s X => U.bmat_scalar _ s (U.bconst B X)

theorem bdiag_move (m : B.S.Move) : (U.bdiag B).Move m (U.cls fun _ => m) :=
  fun X Y f => U.bmat_move _ (U.bconst B X) (U.bconst B Y) (fun _ => f) (fun _ => m)

theorem bdiag_carries (r : B.S.Region) :
    (U.bdiag B).Carries r (U.cls fun _ => r) := by
  obtain ⟨m,n,h⟩ := B.S.exists_twins r
  refine ⟨m,n,_,_,h.agree, ?_, U.bdiag_move B m, U.bdiag_move B n⟩
  change (U.store (fun _ => B.S)).Twins (U.cls _) (U.cls _) (U.cls _)
  constructor
  · ultra with i; exact h.agree
  · ultra with i; exact h.inf

end OAI.NumberTheory.Langlands.UFrame
