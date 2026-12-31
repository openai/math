module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Terrace.Wall
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Vault.Residence

/-!
# Manor is built
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
open ArithmeticIntersections Arith Spindle Tender Filter _root_.Topology Glaze
open Matrix

variable {I J : Type} {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
  {R : Arith} [R.Ambient]
  {G : Type} [Group G] [TopologicalSpace G]
  {D : R.wires.SubRightAct (TimeGroup G)}
  {M : ModeAlg} {L : Arc M (Clear U R)}
  {Q : Vault D L} {g : Gallery L}

namespace Terrace
variable (P : Terrace Q g V)
variable {m n : Machine L.P} {w v : Ctx Noise} {E F : Clear U R}

variable [U.CI] [SurfaceTheorem]
variable [T2Space G] [CompactSpace G] [PriceTheorem] [OnClock D] [NozzleAPI] [ChargeTensorAPI]

lemma manor_left (w v : Ctx Noise) (E F) :
    (P.manor.hall w E).Tube (P.manor.hall (w.pair v) (E ⊗ₒ F))
      .inl (House.leftIso L w v E F) (fun x => P.manor.bare.rect x ⊤) where
  scale := House.width (H := P.manor) (w := w) (w' := v) (E := E) (F := F)
  view B _ ht := (P.see_left B ht v F).trans (P.manor_rect _ _).symm

lemma manor_right (w v : Ctx Noise) (E F) :
    (P.manor.hall v F).Tube (P.manor.hall (w.pair v) (E ⊗ₒ F))
      .inr (House.rightIso L w v E F) (fun x => P.manor.bare.rect ⊤ x) where
  scale := House.height (H := P.manor) (w := w) (w' := v) (E := E) (F := F)
  view B _ ht := (P.see_right B ht w E).trans (P.manor_rect _ _).symm

lemma manor_sorts (w : Ctx Noise) (f : Mor E F) :
    (P.manor.hall w E).Sorts (P.manor.hall w F) (_ ◁ₐ f)
      (low (P.manor.bare.move w f)) (high (P.manor.bare.move w f)) where
  contLo := lipschitz_rk_inf.continuous.comp (continuous_fst.prodMk
    ((P.pass w f).continuous_pull.comp continuous_snd))
  contHi := lipschitz_rk_sup.continuous.comp
    (((P.pass w f).continuous_push.comp continuous_fst).prodMk continuous_snd)
  view B _ _ t u := ⟨P.see_sortLo B f t u, P.see_sortHi B f t u⟩

lemma built : P.manor.Built where
  resident := Q.residence
  scales := ((V.rankedDiag_scales _).seq_one (UFrame.rankedFlat_scales ..)).seq_one
    (AF.scales_one_iff.mpr ⟨amber_exact .., amber_len _ _⟩)
  paint B _ s := P.see_amp B s
  wall_left := P.portrait_left
  wall_right := P.portrait_right
  wall_turn := P.portrait_turn
  sorts := P.manor_sorts
  turns e E := ⟨(P.rotate e E).hom.continuous_push, fun B => P.see_rotate e B⟩
  left := P.manor_left
  right := P.manor_right
  rectangles w v E F x := by
    obtain ⟨_,h⟩ := P.exists_fired (w.pair v) (E ⊗ₒ F) x
    obtain ⟨_,_,a,b,k⟩ := P.fired_box h
    refine ⟨_,_,_,P.licensed a,P.licensed b,P.licensed h,fun α β r t f g =>
      (congrArg _ (P.manor_rect α β)).trans (k _ _ _ _ f g)⟩

end Terrace
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
