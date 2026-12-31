module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Vault.Launch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Vault.Motion
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Seat switch

Single session and twin: an actual slot, seat nozzles. Exact costs
c * gain + d. Motion of these seats and the idle setting.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
open ArithmeticIntersections Arith Spindle Tender Filter Topology
open Matrix

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {R : Arith} [R.Ambient]
  {G : Type} [Group G] [TopologicalSpace G]
  {D : R.wires.SubRightAct (TimeGroup G)}
  {M : ModeAlg} {L : Arc M (Clear U R)}
  {g : Gallery L} {A B : Shape}
  {X Y Z C E F : Clear U R}
  {s : Session g A.pos} {t : Session g B.pos}
  {a : Nozzle D X} {b : Nozzle D Y}

namespace Vault

variable (Q : Vault D L)

/-- Room housing one badge. -/
abbrev seatSlot (s : Session g Unit) := Q.hold s.scene L.B.coin

def chairPack (s : Session g Unit) : Pack s L.B.coin (Q.seatSlot s) where
  load := Q.board ..
  monic := Q.board_monic ..
  range := Q.board_range ..

/-- Commands for seats. -/
structure Switch {s : Session g Unit} (T : s.Twin) where
  seat (p : Bool) (x : M.Mat) (c d : ℝ) : Nozzle D (Q.seatSlot s)
  cost (p x c d i) : (seat p x c d).c i = c * Q.H.gain i + d
  finite (p x c d i) : FiniteAt (seat p x c d) i
  test (p x c d) : 0 < c → ∃ r : Q.H.Pulse .leaf,
    Q.H.live r = true ∧ Q.H.column r = M.twin x ∧
    Q.Launch (Q.chairPack s) T (fun _ => p) r (seat p x c d)

/- Varying passive length is available from probe payouts. -/
include Q in
lemma variation (r : ℝ) (hr : 0 < r) :
    ∃ E : Clear U R, len _ E = r := by
  obtain ⟨p,hp,_⟩ := Q.sound.single 0 1 0 one_pos
  obtain ⟨x,h⟩ := Q.sound.prices p r r hp le_rfl hr
  exact ⟨x.cash,h.payout⟩

lemma idle_chair {s : Session g Unit} (T : s.Twin) (p : Unit → Bool) :
    ∃ r : Q.H.Pulse .leaf,
      Q.H.live r = false ∧ Q.Launch (Q.chairPack s) T p r (.idle ..) := by
  obtain ⟨r,h⟩ := Q.sound.idle .leaf
  have g := (Q.off r (T.play p) h).symm.tensor (Fold.refl (.idle D L.B.coin))
  rw [idle_tensor, show (IsoA.refl (Q.H.ship s.scene)).symm = .refl _ from rfl, IsoA.tensor_refl] at g
  exact ⟨r,h,.idle .., .refl _, Mor.aid_seq _, g, (hard_idle _).settles⟩

lemma idle_one (T : (Session.one g Empty).Twin) (p : Empty → Bool) :
    ∃ r : Q.H.Pulse .one,
      Q.H.live r = false ∧ Q.Launch (Pack.one g Empty) T p r (.idle ..) := by
  obtain ⟨r,h⟩ := Q.sound.idle .one
  have hu : Fold (.idle D _) (.idle D _) Q.H.unitIso := by
    refine ⟨by simp [Nozzle.idle], Q.H.unit, rfl, .of_forall fun i => ?_⟩
    rw [cut_idle, cut_idle, Mor.push_top]
    exact (R.exact_nGen.map_epic (Q.H.unit i).hom_epic).range
  have hv := hu.trans (Q.off r (T.play p) h).symm
  refine ⟨r,h,.idle .., _, ?_, hv.trans (Fold.runit _).symm, (hard_idle _).settles⟩
  refine Eq.trans (b := (Q.H.unitIso.hom ≫ₐ Q.H.dock _) ≫ₐ (tRUnit _).inv) ?_ ?_
  · unfold board; strings
  · rw [Q.sound.unit]
    simp only [Pack.one]; strings

variable [OnClock D]

variable {Q} in
lemma Launch.move {P : Pack s E X} {T : s.Twin} {p}
    {r r' : Q.H.Pulse A} (h : Q.Launch P T p r a)
    {z : I → TimeGroup G} {w} (hz : Tendsto z U.f (𝓝 w)) (hr : Q.Spin r r' z w) :
    Q.Launch P T p r' (a.move z) := by
  obtain ⟨a',e,hf,hk,hl⟩ := h
  have hu := hk.move hz
  rw [broadcast, tensor_move, idle_move] at hu
  refine ⟨a'.move z, _, ?_, hu.trans ((hr.fold ..).tensor (.refl _)), hl.move hz⟩
  rw [← hf]; strings

lemma exists_switch [U.CI] [NozzleAPI] {s : Session g Unit} (T : s.Twin) :
    Nonempty (Q.Switch T) := by
  suffices h : ∀ (p : Bool) (x : M.Mat) (c d : ℝ),
    ∃ n : Nozzle D (Q.seatSlot s), (∀ i, n.c i = c * Q.H.gain i + d) ∧ (∀ i, FiniteAt n i) ∧
      (0 < c → ∃ r : Q.H.Pulse .leaf,
        Q.H.live r = true ∧ Q.H.column r = M.twin x ∧
        Q.Launch (Q.chairPack s) T (fun _ => p) r n) by
    choose seat cost fin test using h
    exact ⟨seat,cost,fin,test⟩
  intro p x c d
  let v i := c * Q.H.gain i + d
  by_cases hc : 0 < c
  swap
  · let n := Nozzle.idle D (Q.seatSlot s)
    exact ⟨⟨v,n.k⟩, fun _ => rfl, (hard_idle (D := D) _).finite, fun h => (hc h).elim⟩
  let f : Shape.leaf.pos ↪ s.scene.A.pos := T.play (fun _ => p)
  obtain ⟨r,hr,_,hx,hcost⟩ := Q.sound.single (M.twin x) c
    (d - L.cost (A := Shape.leaf) s.scene (M.twin x) f) hc
  let u := Q.broadcast s.scene L.B.coin r f
  let u' : Nozzle D (Q.seatSlot s) := ⟨v,u.k⟩
  have k : Fold u' u (.refl _) := by
    refine .congr (tendsto_const_nhds.congr' ?_) (.of_forall fun _ => rfl)
    filter_upwards [hcost] with i hi
    simp only [u', v, u, broadcast, radiate, Nozzle.tensor, Nozzle.idle, hi, hx]
    ring
  obtain ⟨n,h,he⟩ := (k.symm.soft (Q.broadcast_soft _ _ s.here.green _)).exact
  exact ⟨n,congrFun he,h.hard.finite,fun _ => ⟨r,hr,hx,u',.refl _,Mor.aid_seq _,k,h⟩⟩

end Vault
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
