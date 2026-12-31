module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mission.Stationary
public import OAI.NumberTheory.Langlands.LatticeModifications.Quote

/-!
# Horizontal appointments: the primitive unary saturation hypothesis

For a joint seat with turns to the actual donors, presume in arithmetic
rank simultaneous satisfaction of the ordinary saturation tests (literal
positive sector agenda on each unary word), not paid horizontal cuts or
contact recipes. As for absolute visits in P5, except any roster of static
terrains, including marks and auxiliary.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Legation

open Supply Tender Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} [GenericKit.{0}] [VelocityKit.{0}] {W : WireSys B.N} {D I : Type}

structure Row (S : FieldSetup F) (W : WireSys B.N) where
  o : Outpost B
  l : S.Scope o.p
  y : ℕ → S.QuakeShape
  turn : W.Emb o.sys
  t : Terrain l y

abbrev Row.toll (x : Row S W) : Quote S W :=
  fun a n m => Terrain.tender x.o x.t a n (x.turn m)

abbrev Row.Wins (x : Row S W) (U : UFrame I) (A : Badges) (z)
    (m : Bid S (fun _ : I => W) (lot A z)) : Prop :=
  Pass (fun _ => x.toll) U A z m

def Hydra (x : D → Row S W) (f : Face) : Prop :=
  ∀ {I : Type} (U : UFrame I) A z, Rate U f A z → ∃ m, ∀ d, (x d).Wins U A z m

abbrev tariff (x : D → Row S W) : Quote S W :=
  fun a n m => ∀ d, (x d).toll a n m

abbrev wallet (x : D → Row S W) : Purse S (fun _ : I => W) :=
  fun _ => tariff x

variable {x : D → Row S W} {U : UFrame I} {f : Face} {A : Badges} {z : I → Badge → ℕ}

theorem Hydra.restrict (h : Hydra x f) {E : Type} (j : E → D) : Hydra (x ∘ j) f := by
  intro I U A z ha
  obtain ⟨m, hm⟩ := h U A z ha
  exact ⟨m, fun e => hm (j e)⟩

theorem pass_wallet {m : Bid S (fun _ : I => W) (lot A z)} [Finite D] :
    Pass (wallet x) U A z m ↔ ∀ d, (x d).Wins U A z m := by
  exact ⟨fun h d n => (h n).mono fun _ a => a d,
    fun h n => eventually_all.mpr fun d => h d n⟩

theorem Hydra.rich [Finite D] (h : Hydra x f) : Rich (wallet x) U f := by
  intro A z ha
  obtain ⟨m, hm⟩ := h U A z ha
  exact ⟨m, pass_wallet.mpr hm⟩

theorem Hydra.ripe [Finite D] (h : Hydra x f)
    (hs : ∀ d, Supple (fun _ => (x d).toll) U f) : Ripe (wallet x) U f :=
  ⟨h.rich, Supple.of_forall hs fun _ _ _ _ => pass_wallet⟩

abbrev Row.run (x : Row S W) : Mission.Run (fun _ : I => W) x.o x.l x.y :=
  fun _ => .stationary x.turn x.t

theorem Row.wins_iff {x : Row S W} {m : Bid S (fun _ : I => W) (lot A z)} :
    x.Wins U A z m ↔ Pass (hike x.run) U A z m := by
  exact forall_congr' fun _ => eventually_congr (.of_forall fun _ =>
    (Mission.tender_stationary x.turn x.t _ _ _).symm)

end OAI.NumberTheory.Langlands.LatticeModifications.Legation
