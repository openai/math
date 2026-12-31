module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Screen
public import OAI.NumberTheory.Langlands.WireSys.Pull
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Dock
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.Pier
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Bazaar

/-!
# Comparing a tour to a screen
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace Lander
open Supply Costume Mirror WireSys Filter
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s s' : Script}

namespace Plate

variable (P : Plate l E s) (e : I → ℝ)

abbrev quay (i) := P.actor.socket (P.win.view (e i))

abbrev basins (i) := (P.win.locker (e i)).gear

variable {x : Costume E s'} {v : x.View}
  (t : x.Spine) (z : I → TFun t.C P.actor.B.N)

abbrev sinks (i) := ((P.quay e i).port.pull (z i)).sys

variable {P e t z}
  {j : (t.sys v).Junction (P.sinks e t z)}

structure Fair (U : UFrame I) (j : (t.sys v).Junction (P.sinks e t z)) : Prop where
  valid : j.Valid U
  loyal (X) (a : Sb ((x.eye v).eval (t.inc X))) :
    (x.socket v).ctrl.Supports ⊥ a →
    ∃ b : ∀ i, Sb ((P.quay e i).eye.eval (z i X)),
      j.rel (X := X) a b ∧ ∀ᶠ i in U.f, (P.quay e i).ctrl.Supports ⊥ (b i)

variable (h : Fair U j)
  (gen : P.win.General)
  (pano : Screen U (P.sinks e t z))

def lower (P : Plate l E s) (gen : P.win.General) (d : ℝ) :
    (P.win.locker d).c.port.Emb (P.actor.socket (P.win.view d)).port :=
  (gen.dock d).choose

def submerged (gen : P.win.General) (z : I → TFun t.C P.actor.B.N) (i) :
    (((P.basins e i).c.port.pull (z i)).sys).Emb (P.sinks e t z i) :=
  WireSys.Emb.pull (P.lower gen (e i)) (z i)

lemma full_take {B : Bench} (s : Socket B) {X} (a : s.palet.Cut X) :
    s.full.take a = a := s.full.take_sb a

def center (h : Fair U j) (pano : Screen U (P.sinks e t z)) :
    ((x.socket v).full.port.pull t.inc).Emb pano.p :=
  pano.embed h.valid

def tide : Round (bazaar (x.socket v)) t.inc U (P.basins e) z where
  bij := t.bij
  script := by constructor <;> intros <;> trivial
  e := (x.socket v).full
  exhibits ha := ha
  T := pano.D
  F := pano.F
  p := pano.p
  picked := (center h pano).asSpec
  cast := pano.cast (submerged gen z)
  sal {X} a ha := by
    obtain ⟨b,rel,lives⟩ := h.loyal _ a ha.2
    have hb : ∀ᶠ i in U.f,
        ∃ r : (P.basins e i).c.Cut (z i X), (P.lower gen (e i)).sb r = b i :=
      lives.mono fun i => (gen.dock (e i)).choose_spec _
    let y := fun i => Classical.epsilon fun r => (P.lower gen (e i)).sb r = b i
    refine ⟨y, ?_⟩
    rw [full_take]
    apply pano.seen _ h.valid
    exact h.valid.congr rel (hb.mono fun i hi => (Classical.epsilon_spec hi).symm)
  arrow {X Y} f _ := by
    let c := center h pano
    let g := (x.socket v).full.ev.map f
    refine ⟨_, c.graph (X := X) (Y := Y) g, fun _ => ?_⟩
    have top : c.sb (X := X) ⊤ = ⊤ := c.app_top
    exact ((c.push (X := X) (Y := Y) g ⊤).trans (congrArg _ top)).symm

lemma through_iso {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
    (G : Palet N C) {X Y Z : N} (f : Mor Y Z) (u : IsoA X Y) :
    G.map u.inv (G.comap f ⊥) = (G.ev.map u.hom).pull (G.ev.map f).ker := by
  unfold Palet.comap Palet.map
  rw [Mor.pull_bot]
  exact ((G.ev.iso u).pull_eq_push _).symm

lemma lower_through (d : ℝ)
    {X Y Z : P.actor.B.N} (f : Mor Y Z) (u : IsoA X Y) :
    let G := (P.win.locker d).c
    let F := (P.actor.eye (P.win.view d)).eval
    (P.lower gen d).sb (G.map u.inv (G.comap f ⊥)) =
      (F.map u.hom).pull (F.map f).ker := by
  let q := (P.actor.socket (P.win.view d)).palet
  exact Eq.trans ((P.lower gen d).app_map _ _) <|
    Eq.trans (congrArg (q.map u.inv) <| ((P.lower gen d).app_pre _ _).trans
      (congrArg (q.comap f) (P.lower gen d).app_bot)) (through_iso q f u)

variable (iso : ∀ i, (t.core.seq (z i)).TIso P.actor.wire)

def alignment : Bridge (bazaar (x.socket v)) t.inc z x.wire
    (A := P.basins e) (fun _ => P.actor.wire) where
  wire := t.core
  src := t.through
  tgt := iso
  ink _ := ⟨trivial,trivial⟩

abbrev slant {B : Bench} (q : Socket B) {X Y Z : B.N} (u : IsoA X Y) (f : Mor Y Z) :=
  (q.eye.eval.map u.hom).pull (q.eye.eval.map f).ker

abbrev tracked (j : (t.sys v).Junction (P.sinks e t z))
    (iso : ∀ i, (t.core.seq (z i)).TIso P.actor.wire)
    {X : K} {Y} (f : Mor (x.wire X) Y) {Y' : I → P.actor.B.N}
    (g : ∀ i, Mor (P.actor.wire X) (Y' i)) :=
  j.rel (X := t.core X)
    (slant (x.socket v) (t.through.app X) f)
    (fun i => slant (P.quay e i) ((iso i).app X) (g i))

include h gen in
lemma pier_of [RankQuotients.{0}] [HasRealizations.{0}] [RoundKit]
    (ready : x.Ready)
    {a : s'.Record} {n : I → s.Record}
    (reads : ∀ A, A ⊆ a.tray.badges →
      tracked j iso ((x.chart a).π A)
        (fun i => (P.actor.chart {(n i) with tray := a.tray}).π A)) :
    P.Pier x v a U e n := by
  obtain ⟨sc⟩ := Screen.get h.valid
  obtain ⟨m,showing⟩ := RoundKit.law (tide h gen sc) (alignment iso) (gen.loom U e)
  let D := bazaar (x.socket v)
  refine ⟨D,bazaar_ready _ _ ready.supply,m, fun A hA =>
    (showing _ _ _ (D.comap _ (D.bot _))).mpr ?_⟩
  dsimp only [tide,alignment]
  rw [full_take, through_iso]
  apply sc.seen _ h.valid
  apply h.valid.congr (reads _ hA)
  exact Eventually.of_forall fun i => (lower_through gen _ _ _).symm

def broadBack (x : Costume E s') : x.Spine where
  C := x.B.N
  inc := TFun.id _
  bij := Function.bijective_id
  core := x.wire
  through := TFun.TIso.seqId _

include gen in
lemma docks [RankQuotients.{0}] [HasRealizations.{0}] [RoundKit]
    (ready : P.actor.Ready) : P.Docks := by
  constructor
  · intro I i e n _
    let t := broadBack P.actor
    let z (_ : I) := t.inc
    let j := spot (P.sinks e t z) i
    have h : Fair (v := P.win.view (e i)) ⟨pure i⟩ (z := z) j := by
      refine ⟨spot_valid _ _, ?_⟩
      intro X a ha
      classical
      let b : ∀ k, Sb ((P.quay e k).eye.eval (z k X)) :=
        Function.update (fun _ => ⊥) i a
      have eq : b i = a := by simp [b]
      exact ⟨b,eq.symm,show (P.quay e i).ctrl.Supports ⊥ (b i) by rwa [eq]⟩
    exact pier_of h gen (fun _ => t.through) ready (fun _ _ => rfl)
  · intro s' I x v e g U a n src ok adm
    have h : Fair U (P := P) (e := e) (t := g.s) (z := g.wind.along) g.wind.blow :=
      ⟨ok.valid,ok.loyal⟩
    exact pier_of h gen g.wind.align src (ok.reads adm)

end Plate
end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
