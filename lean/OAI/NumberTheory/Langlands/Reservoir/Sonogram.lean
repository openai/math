module
public import OAI.NumberTheory.Langlands.Reservoir.River.Boat.Ticket
public import OAI.NumberTheory.Langlands.Reservoir.River.Boat.Beach
public import OAI.NumberTheory.Langlands.Reservoir.River.Ping
public import OAI.NumberTheory.Langlands.Ballast
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact
import OAI.NumberTheory.Langlands.DG.Db.IntegerShows
import OAI.NumberTheory.Langlands.Reservoir.ReservoirFF
public import OAI.NumberTheory.Langlands.Price.Compare
/-!
Effective freight and positivity at a live probe.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir
open scoped Ac
open _root_.CategoryTheory DG

variable {I : Type} {U : UFrame I} {P : I → Cloud} {w : Width}
  [U.CI] [Serre.Available.{0}] [Brew] [∀ i, QLinear (P i).C] [Db.Law] [BUP.Law]
  {E : DGCat.{0}} [Stable E]
  {Ω : Feed U P w E} {Q : Price E.triCat} {p : ℝ} {r : ℂ}
  {m : ∀ i, (P i).S.Move} {z : (U.brew P).N} {Γ : E.Obj ⥤ (D U P w).Obj}
  (t : Manifest Ω m z Γ) (s : Fed Ω Q p r)

local notation "C" => Eff U P w
local notation "A" => effPrice U P w
local notation "j" => DMap.h (cmp U P w)

def Manifest.convoy {g : E ⟶ C} (i : g.h ⋙ j ≅ Γ) :
    Freight m z (s.L.h ⋙ g.h) (𝟭 _) :=
  letI := (cmp_ff U P w).1
  letI := (cmp_ff U P w).2
  { iso X := (j).preimageIso <| i.app _ ≪≫ (t.freight s).iso X
    fac X Y f := by
      apply (j).map_injective
      simp only [Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage]
      exact ((CommSq.mk (i.hom.naturality _)).vert_comp
        (CommSq.mk ((t.freight s).fac X Y f))).w }

omit [U.CI] [BUP.Law] in
lemma positive_id : Positive (A).toCuts (-1/2) (𝟭 _) :=
  ⟨TriCat.exact_id _, Db.lands _⟩

include t in
lemma Manifest.dives {g : E ⟶ C} (i : g.h ⋙ j ≅ Γ) {d} (bd : Q.Sends A g.h d) :
    Positive (A).toCuts (-1/2) (s.L.h ⋙ g.h) :=
  (t.convoy s i).positive (s.L.exact.comp g.exact)
    ⟨p - d - 1, _, fun X =>
      ⟨bd.ge (Q.high_ge (s.sent X).1) (by linarith), bd.low (s.sent X).2⟩⟩
    positive_id

omit [U.CI] [BUP.Law] in
lemma Positive.level {F : (C).Obj ⥤ (C).Obj} (h : Positive (A).toCuts (-1/2) F) :
    (A).Sends A F 0 := by
  have hl := Db.high_low h.exact fun X => (Db.integral _).pure_iHeart ⟨_, h.sent X⟩
  constructor
  · intro p X x
    rw [sub_zero]
    exact fun q l => (hl q X).1 (x l)
  · intro p X x
    rw [add_zero]
    exact (hl p X).2 x

end OAI.NumberTheory.Langlands.Reservoir

namespace OAI.NumberTheory.Langlands.Reservoir.Flotilla

open scoped Ac
open LatticeModifications PIT Bench DG _root_.CategoryTheory
open River

variable {I δ ι : Type} [AddCommGroup δ] {R : River I} {b : R.Boat} {F : Folio b.M δ ι}
  [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0, 0}]
  [Db.Law] [BUP.Law] [F.U.CI] [Rollout.Tools]
  {L : Lab ι} {m : Seal.Mode} {w : Width} {l : F.Liner (R.eye F.U w)}
  {e : Performance (F.venue L m).C F.thread}
  (h : Flotilla w (F.venue L m) e (F.gen L m))
  (n : l.Bare) (r : (l.glass L m).Ready) (p : F.Token)

/-- The manifest at a live seed. For `t := h.log n r p k x hx`,
`a` a `Gauge` at this probe and `s : Fed` here:

* `t.convoy s a.compare` : comparison at panels,
* `t.dives s a.compare bd` : `Positive` (if coarse `Sends` at `s`'s price),
* hence `.level` : desired Sends 0 for sweep `Seeded` at this probe. -/
abbrev log (k : F.hedge.Oar) (x : F.seeds.Obj) (hx : F.roll.live x p) :
    Manifest (h.seed_sails.feed k x) k.m (l.wire x p hx) (h.bay.skin.inc ⋙ (l.glass L m).atEye p) :=
  Boat.ticket (y := h.seed) (Γ := h.bay.skin.inc ⋙ (l.glass L m).atEye p) n
    ⟨(Boat.voucher r p).iso, (Boat.voucher r p).square⟩ h.seed_sails k x hx

end OAI.NumberTheory.Langlands.Reservoir.Flotilla
