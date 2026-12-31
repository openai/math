module

public import OAI.NumberTheory.Langlands.IsoA.MapFlag
public import OAI.NumberTheory.Langlands.RankHom.NormalizedMap

/-!
# Normalized invariants under isomorphisms
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace IsoA

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {A B : C}
  (e : IsoA A B) (F G : Score (Sb A))

@[simp] theorem nlaw_score :
    (e.score F).nlaw = F.nlaw :=
  e.rankHom.nlaw_mapScore zero_lt_one F

@[simp] theorem npairLaw_score :
    (e.score F).npairLaw (e.score G) = F.npairLaw G :=
  e.rankHom.npairLaw_mapScore zero_lt_one F G

@[simp] theorem nmean_score :
    (e.score F).nmean = F.nmean :=
  e.rankHom.nmean_mapScore zero_lt_one F

@[simp] theorem npair_score :
    (e.score F).npair (e.score G) = F.npair G :=
  e.rankHom.npair_mapScore zero_lt_one F G

@[simp] theorem nd1_score :
    (e.score F).nd1 (e.score G) = F.nd1 G :=
  e.rankHom.nd1_mapScore zero_lt_one F G

@[simp] theorem nd2_score :
    (e.score F).nd2 (e.score G) = F.nd2 G :=
  e.rankHom.nd2_mapScore zero_lt_one F G

@[simp] theorem l2_score_iff : (e.score F).L2 ↔ F.L2 :=
  e.rankHom.l2_mapScore_iff zero_lt_one _

end OAI.NumberTheory.Langlands.IsoA
