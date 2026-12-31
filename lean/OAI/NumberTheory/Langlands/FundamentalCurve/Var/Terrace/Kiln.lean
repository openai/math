module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Glaze.Powder
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Station

/-!
# The outer limit of stations

A cofinal outer limit realizes every book simultaneously.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
open ArithmeticIntersections Arith Spindle Tender Filter Topology Glaze
open Matrix

variable {I J : Type} {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
  {R : Arith} [R.Ambient]
  {G : Type} [Group G] [TopologicalSpace G]
  {D : R.wires.SubRightAct (TimeGroup G)}
  {M : ModeAlg} {L : Arc M (Clear U R)}
  {Q : Vault D L} {g : Gallery L}

/-- Outer cofinal limit. -/
structure Terrace (Q : Vault D L) (g : Gallery L) (V : UFrame J) where
  S : J → Station Q g
  large (x : g.Addr) : ∀ᶠ j in V.f, x ∈ (S j).range

namespace Terrace
variable (P : Terrace Q g V)
variable {m n : Machine L.P} {w v : Ctx Noise} {E F : Clear U R}

lemma obtain_terrace [SurfaceTheorem] [U.CI] [NozzleAPI] [OnClock D]
    (Q : Vault D L) (g : Gallery L) :
    ∃ (J : Type) (V : UFrame J), Nonempty (Terrace Q g V) := by
  classical
  choose S h using fun i : Finset g.Addr => Station.cofinal Q i.finite_toSet
  refine ⟨_,⟨Ultrafilter.of atTop⟩,⟨S,fun x => Ultrafilter.of_le atTop ?_⟩⟩
  exact (eventually_ge_atTop ({x} : Finset g.Addr)).mono fun i hi =>
    h i (hi (Finset.mem_singleton_self _))

lemma air (b : Book g w.pos m) :
    ∀ᶠ j in V.f, b.support ⊆ ((P.S j).twin w).openAir := by
  filter_upwards [eventually_all.mpr (fun i => P.large (b.adr i))] with j h
  exact (P.S j).cover w b h

lemma sees (b : Book g w.pos m) : ∀ᶠ j in V.f, ((P.S j).session w).Sees b := by
  filter_upwards [P.air b] with j h
  exact ((P.S j).twin w).sees (fun _ => false) (h.trans (Session.Twin.open_subset ..))

@[instance_reducible]
def tile (w : Ctx Noise) : double V U R :=
  (board V U R).obj (fun j => w.eval (P.S j).rack.slot)
    ⟨len _ (coins L w), .of_forall fun j => ((P.S j).slotPack w).len_eq.le⟩

@[instance_reducible]
def rack : Rack (Clear U R) (last V U) R where
  slot x := press V U R (P.tile (.leaf x))
  amp := (V.rankedDiagT _).seq (press V U R)

lemma amp_eq : P.rack.amp = (V.bindSndConst U).rankedT _ :=
  V.rankedDiagT_seq_flat ..

lemma amp_mul (E F) : P.rack.rawAmp.mul E F = IsoA.refl _ := by
  apply IsoA.IsRefl.unique _ (IsoA.isRefl_refl _)
  have ha : (amber (last V U) R).Strict :=
    ⟨fun _ _ => by rw [amber_mul]; exact IsoA.isRefl_refl _,
      by rw [amber_unit]; exact IsoA.isRefl_refl _⟩
  exact (((V.rankedDiagT_strict _).seq (V.rankedFlatT_strict ..)).seq ha).mul _ _

abbrev tileAmp (w : Ctx Noise) (E : Clear U R) : double V U R :=
  P.tile w ⊗ₒ V.rankedDiag _ E

lemma press_tile (w : Ctx Noise) : press V U R (P.tile w) = w.eval P.rack.slot := by
  induction w using Ctx.induction with
  | one => rfl
  | leaf => rfl
  | pair w v l r => exact congr( $l ⊗ₒ $r )

lemma press_room (w : Ctx Noise) (E) :
    press V U R (P.tileAmp w E) = P.rack.room w E :=
  congrArg (· ⊗ₒ P.rack.amp E) (P.press_tile w)

lemma clay (w : Ctx Noise) : Tray (P.tile w) (w.eval P.rack.rawSlot) := by
  induction w using Ctx.induction with
  | one => rfl
  | leaf => rfl
  | pair _ _ l r =>
    have k := l.tensor r
    exact k

lemma enamel (E) : Tray (V.rankedDiag _ E) (P.rack.rawAmp E) := rfl

lemma emblazon (w : Ctx Noise) (E) : Tray (P.tileAmp w E) (P.rack.rawRoom w E) :=
  (P.clay w).tensor (P.enamel E)

lemma thread_amp (f : Mor E F) :
    (P.enamel E).thread (P.enamel F) (fun _ => f) = P.rack.rawAmp.map f := rfl

omit [R.Ambient] in
private lemma lift_tensor {X Y Z W : Raw (last V U) R} {e : IsoA X Z} {f : IsoA Y W}
    (h : e.IsRefl) (k : f.IsRefl) : (e.tensor f).IsRefl := by
  obtain ⟨rfl,rfl⟩ := h
  obtain ⟨rfl,rfl⟩ := k
  exact ⟨rfl,IsoA.ext (tMap_aid ..)⟩

lemma lift_refl (w) : (P.rack.liftIso w).IsRefl := by
  induction w using Ctx.induction with
  | one => exact IsoA.isRefl_refl _
  | leaf => exact IsoA.isRefl_refl _
  | pair _ _ l r => exact lift_tensor l r

lemma room_refl (w E) : (P.rack.roomIso w E).IsRefl :=
  lift_tensor (P.lift_refl w) (IsoA.isRefl_refl _)

lemma clear_iff (k : Sb (P.rack.rawRoom w E)) :
    P.rack.IsClear k ↔ ∃ s, (P.emblazon w E).paint s = k :=
  clear_paint _ (P.press_room w E) _ (P.room_refl w E) k

lemma thread_coh (e : w.Iso v) :
    (P.clay w).thread (P.clay v) (fun j => (e.coh (P.S j).rack.slot).hom) =
      (e.coh P.rack.rawSlot).hom := by
  induction e using Ctx.Iso.induction with
  | refl =>
    simp only [Ctx.Iso.coh_refl, IsoA.refl_hom]
    exact Tray.aid_eq _
  | @trans w v u _ _ h k =>
    simp only [Ctx.Iso.coh_trans, IsoA.trans_hom]
    rw [Tray.seq _ (P.clay v), h, k]
  | symm _ h =>
    simp only [Ctx.Iso.coh_symm, IsoA.symm_hom]
    exact Tray.map_inv _ _ _ _ h
  | @pair a b c d _ _ h k =>
    simp only [Ctx.Iso.coh_pair]
    exact (Tray.map_tensor (P.clay a) (P.clay b) (P.clay c) (P.clay d) _ _).trans
      (congr( $h ⊗ₐ $k ))
  | assoc a b c =>
    simp only [Ctx.Iso.coh_assoc]
    exact Tray.map_assoc (P.clay a) (P.clay b) (P.clay c)
  | braid a b =>
    simp only [Ctx.Iso.coh_braid]
    exact Tray.map_braid (P.clay a) (P.clay b)
  | lunit a =>
    simp only [Ctx.Iso.coh_lunit]
    exact Tray.map_lunit (P.clay a)
  | runit a =>
    simp only [Ctx.Iso.coh_runit]
    exact Tray.map_runit (P.clay a)

end Terrace
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
