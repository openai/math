module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Terrace.Paths
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Cylinders
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.House.Block

/-!
# Building the house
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
@[instance_reducible]
def portrait (w : Ctx Noise) :
    WindowPane g w.pos (coins L w) (Sb (w.eval P.rack.rawSlot)) where
  view := P.seeSlots w
  extend {_ _ _ b' _} h T :=
    Tray.congr _ ((P.sees b').mono fun _ hj => Pack.read_extend _ hj h T)
  rk_view b _ h := tendsto_nhds_unique (Tray.tendsto_paint _ _)
    (tendsto_const_nhds.congr' ((P.sees b).mono fun _ hj => (Pack.rk_read _ hj h).symm))
  full b :=
    (Tray.congr _ ((P.sees b).mono fun _ hj => Pack.read_full _ hj)).trans (Tray.top _)
  bot b :=
    (Tray.congr _ ((P.sees b).mono fun _ hj => Pack.read_bot _ hj)).trans (Tray.bot _)
  inf b T U :=
    (Tray.congr _ ((P.sees b).mono fun _ hj => Pack.read_inf _ hj T U)).trans (Tray.inf ..)
  sup b _ _ h k :=
    (Tray.congr _ ((P.sees b).mono fun _ hj => Pack.read_sup _ hj h k)).trans (Tray.sup ..)

variable [T2Space G] [CompactSpace G] [PriceTheorem] [OnClock D] [NozzleAPI] [ChargeTensorAPI]

@[instance_reducible]
def manor : House g Q.voice (Raw (last V U) R) :=
  ⟨P.rack.rawAmp,P.rack.rawSlot,P.portrait,P.room⟩

lemma portrait_left (B : Book g w.pos m) {T} (ht : L.Formula T) (v : Ctx Noise) :
    (P.manor.wall (w.pair v)).view (B.reindex .inl) (T.amplify ⊤) =
      ((P.manor.wall w).view B T).tensor ⊤ := by
  change P.seeSlots (w.pair v) _ _ = (P.seeSlots _ _ _).tensor ⊤
  rw [seeSlots,seeSlots,← (P.clay v).top, ← Tray.paint_tensor]
  apply Tray.congr
  filter_upwards [P.sees B] with j hj
  exact Pack.read_left ((P.S j).slotPack w) ((P.S j).slotPack v) hj ht

lemma portrait_right (B : Book g v.pos m) {T} (ht : L.Formula T) (w : Ctx Noise) :
    (P.manor.wall (w.pair v)).view (B.reindex .inr)
        (Rule.push (tBraid ..).hom (T.amplify ⊤)) =
      Sb.tensor ⊤ ((P.manor.wall v).view B T) := by
  change P.seeSlots (w.pair v) _ _ = Sb.tensor ⊤ (P.seeSlots _ _ _)
  rw [seeSlots,seeSlots,← (P.clay w).top, ← Tray.paint_tensor]
  apply Tray.congr
  filter_upwards [P.sees B] with j hj
  exact Pack.read_right ((P.S j).slotPack w) ((P.S j).slotPack v) hj ht

lemma portrait_turn (B : Book g w.pos m) (e : w.Iso v) {T} (ht : L.Formula T) :
    (P.manor.wall v).view (B.reindex e.equiv.toEmbedding) (Rule.push (House.shuffle L e).hom T) =
      (e.coh P.manor.slot).hom.push ((P.manor.wall w).view B T) := by
  change P.seeSlots _ _ _ = (e.coh P.rack.rawSlot).hom.push (P.seeSlots _ _ _)
  rw [seeSlots,seeSlots, ← P.thread_coh, ← Tray.push]
  apply Tray.congr
  filter_upwards [P.sees B] with j hj
  exact (Pack.route (fun _ => Q.chairPack (P.S j).single) e).read hj ht

lemma manor_join (w v : Ctx Noise) (E F) :
    P.manor.bare.join w v E F = tInterchange .. := by
  change ((tInterchange ..).trans ((IsoA.refl _).tensor (P.rack.rawAmp.mul E F))) = _
  rw [P.amp_mul]
  have aux {A B X : Raw (last V U) R} (e : IsoA X (A ⊗ₒ B)) :
      e.trans ((IsoA.refl _).tensor (IsoA.refl _)) = e := by
    apply IsoA.ext
    simp [IsoA.tensor]
  exact aux _

lemma manor_rect (a : P.cuts w E) (b : P.cuts v F) :
    P.manor.bare.rect a b = P.box a b := by
  rw [Stage.rect,P.manor_join]
  rfl

end Terrace
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
