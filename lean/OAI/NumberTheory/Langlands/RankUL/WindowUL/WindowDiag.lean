module

public import OAI.NumberTheory.Langlands.RankUL.WindowUL
public import OAI.NumberTheory.Langlands.RankPP.Window.Compat
public import OAI.NumberTheory.Langlands.RankUL.ULHom

@[expose] public section

namespace OAI.NumberTheory.Langlands.RankUL.WindowUL

open Filter

variable {C : Ac} {I : Type} {U : UFrame I} {S T : RankPP C ℝ}
  {Q : RankPP.UL U (fun _ => S) T} {W : S.Window} {V : T.Window}
  (h : Q.WindowUL (fun _ => W) V)

theorem diag_sp {X} (p : S.pred X) : h.diag (W.sp p) = V.sp (Q.diag p) :=
  h.cls_sp (fun _ => p)

include h

theorem compat_diag : W.Compat V Q.diag :=
  ⟨h.diag, fun _ => h.len_diag _, h.diag_sp⟩

theorem gap_diag {X} (p q : S.pred X) :
    V.gap (Q.diag p) (Q.diag q) = W.gap p q :=
  tendsto_nhds_unique (h.tendsto_wgap (fun _ => p) (fun _ => q)) tendsto_const_nhds

theorem bonus_diag {X} (p q : S.pred X) :
    V.bonus (Q.diag p) (Q.diag q) = W.bonus p q :=
  tendsto_nhds_unique (h.tendsto_bonus (fun _ => p) (fun _ => q)) tendsto_const_nhds

end OAI.NumberTheory.Langlands.RankUL.WindowUL
