module
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Ship
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Cinching
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Width
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Inertial.Pogo
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Inertial.HopGait
import OAI.NumberTheory.Langlands.Reservoir.River.SyncSlide
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Summer
import OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Square
import OAI.NumberTheory.Langlands.LatticeModifications.Certify
import OAI.NumberTheory.Langlands.Price.Factor.FactorBasic
import OAI.NumberTheory.Langlands.LatticeModifications.ActorShrink

/-! Sleeve station motion across width, passive activation and shrinking slots. -/

/-! Bell synchrony for passive activation itself. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir.River
open scoped Ac
open _root_.CategoryTheory DG
variable {I : Type} {R : River I} {U : UFrame I}
  {V : DGCat.{0}} [Stable V] (s : Performance V (R.thread U))

private lemma sync_actor (a : R.thread U) : Sync s s (s.actor a).h := by
  intro d X
  apply Turn.symm
  exact ⟨s.switchRipple _ _ _, s.switchRipple_nat _ _ _⟩

variable {s} {W : DGCat.{0}} [Stable W]
  {t : Performance W (R.thread U)}

private lemma on_actor {F : V ⟶ W}
    (h : s.action.DSlide t.action F) (a : R.thread U) (X : V.Obj) :
    Nonempty ((t.actor a).h.obj (F.h.obj X) ≅ F.h.obj ((s.actor a).h.obj X)) := by
  obtain ⟨e⟩ := h.on_rep
  exact ⟨(e.app (V.triCat.pack X) a).untri⟩

end OAI.NumberTheory.Langlands.Reservoir.River
end

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloudYears.Ship
open Years Supply PIT Reservoir DG _root_.CategoryTheory
open scoped Water
variable [WaterLaw] {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {A : I → Cloud}
  [∀ i, QLinear (A i).C] {x : CloudYears K S A} {U : UFrame I} {F : Face} {m : S.Records}
local notation "F'" => x.tack U F m

private lemma tack_actor [DayLaw] [SealLaw] (h : x.Ship U F m) {d w : Width} (e : d ≤ w) (a X) :
    Nonempty (((h.actor w).actor a).h.obj ((F' d w).h.obj X) ≅
       (F' d w).h.obj (((h.actor d).actor a).h.obj X)) := by
  apply River.on_actor
  obtain ⟨_, _, b⟩ := h.both d w
  exact (x.spans U e).dslide_actor b .direct

private lemma tack_actor_vertex [DayLaw] [SealLaw] (h : x.Ship U F m) {d w : Width} (e : d ≤ w) (a v) :
    let y := (x.dock U F m d).gen
    Nonempty (((h.actor w).actor a).h.obj ((F' d w).h.obj (y.obj v)) ≅
       (F' d w).h.obj (y.obj (Hedge.loaded v a))) := by
  intro y
  obtain ⟨i⟩ := h.tack_actor e a (y.obj v)
  obtain ⟨r⟩ := (h.flotilla d).deck
  exact ⟨i.trans ((F' d w).h.mapIso (r.iso v a))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloudYears.Ship

end

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloudYears.Ship
open Years Supply PIT Reservoir DG _root_.CategoryTheory Widen
open scoped Water
variable [WaterLaw] {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {A : I → Cloud}
  [∀ i, QLinear (A i).C] {x : CloudYears K S A} {U : UFrame I} {F : Face} {m : S.Records}
  (h : x.Ship U F m)
local notation "T" => x.tack U F m
local notation "D" => x.dock U F m
include h

private lemma tack_trans_vertex {d v w : Width} (e : d ≤ v) (f : v ≤ w) (i) :
    let Y := (D d).gen.obj i
    Nonempty ((T v w).h.obj ((T d v).h.obj Y) ≅ (T d w).h.obj Y) := by
  intro Y
  have a := (h.widening (e.trans f)).square
    (p := (D w).price) (f := 𝟙 _) (s := 1) (g := T d v ≫ T v w)
  have b := (h.widening f).banded.trans ((h.widening e).banded.post (T v w))
  specialize a (fun _ _ => .refl _) (fun z hz => by
    rw [mul_one, ← div_mul_div_cancel₀ v.property.ne']
    exact ((h.widening e).shows hz).trans ((h.widening f).shows hz))
    (b.of_iso ((D w).gen.postIso (DMap.hId _).symm)
      ((D d).gen.postIso (DMap.hComp _ _).symm))
  rw [Category.comp_id] at a
  obtain ⟨j⟩ := a
  exact ⟨((DMap.hComp _ _).symm.app Y).trans (Graph.Rep.isoAt j.symm i)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloudYears.Ship

end

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric

open LatticeModifications Emission Reservoir _root_.CategoryTheory DG River UpperHalfPlane
open scoped Water CloudYears

variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι} {A : ι → Cloud}
    {U : UFrame ι} [∀ i, QLinear (A i).C]
    {x : Auric K S A U}

lemma Bright.bench [SealLaw] (h : x.Bright) (w : Width) :
    ∃ b, (x.port w).P.Bench b := by
  obtain ⟨_, e⟩ := (h.ship.sweet w).production
  exact ⟨_, e.valid.bench .direct⟩

namespace Slots
variable {a : Cinch A} {ν : Tuck A}
  (u : x.Slots a ν) (h : x.Bright)
  [SealLaw]
include u h

lemma shows_shrink [ShrinkLaw] (w) :
    (x.dial w).Shows ((x.cinch a).dial w) (x.shrink a ν w) 1 := by
  obtain ⟨_, _, e⟩ := u.shrinks h
  obtain ⟨_, b⟩ := h.bench w
  obtain ⟨_, c⟩ := (h.cinch u.valid).bench w
  intro z
  exact ((e w).valid .direct).points.toPassport.shows b c
    (h.pos.slice z) (.self (h.pos.slice z))

lemma shows_enlarge [EnlargeLaw] (w) :
    ((x.cinch a).dial w).Shows (x.dial w) (x.enlarge a w) 1 := by
  obtain ⟨_, _, e⟩ := u.shrinks h
  obtain ⟨_, b⟩ := h.bench w
  obtain ⟨_, c⟩ := (h.cinch u.valid).bench w
  intro z
  exact (EnlargeLaw.points (e w).enlarges .direct).toPassport.shows c b
    (h.pos.slice z) (.self (h.pos.slice z))

omit [SealLaw] in
lemma back [ShrinkLaw] (w Y) :
    Nonempty ((x.enlarge a w).obj ((x.shrink a ν w).obj Y) ≅ Y) := by
  obtain ⟨_, _, e⟩ := u.shrinks h
  exact ((e w).valid .direct).back Y

omit [SealLaw] in
private lemma both (d w) : ∃ p : x.x.Helms, ∃ s,
    ((x.x.pair d w).redress a).Both U p s x.F x.m ∧
    ((x.x.pair d w).redress x.now).Both U p s x.F x.m := by
  obtain ⟨p, k, e⟩ := u.shrinks h
  refine ⟨p, k, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (e d).small
  · exact (e w).small
  · exact (e d).large
  · exact (e w).large

lemma shrink_sq [ShrinkLaw] [DayLaw] {d w} (s : d ≤ w) :
    CommSq (x.tack d w) (x.shrink a ν d) (x.shrink a ν w)
      ((x.cinch a).tack d w) := by
  obtain ⟨_, _, i, j⟩ := both u h d w
  exact (x.x.spans U s).shrink (ν := ν) i j (u.smaller d) (u.fits d) .direct

lemma enlarge_sq [EnlargeLaw] [DayLaw] {d w} (s : d ≤ w) :
    CommSq ((x.cinch a).tack d w) (x.enlarge a d)
      (x.enlarge a w) (x.tack d w) := by
  obtain ⟨_, _, i, j⟩ := both u h d w
  exact (x.x.spans U s).enlarge i j (u.smaller d).toGrowth .direct

omit [SealLaw] in
lemma shrink_post [ShrinkLaw] {t b} (p : x.Post t b) :
    ∃ c, (x.cinch a).Post t c ∧ ∀ w,
      Nonempty ((x.shrink a ν w).obj ((x.gen w).obj b) ≅
        ((x.cinch a).gen w).obj c) := by
  obtain ⟨_, _, e⟩ := u.shrinks h
  let v : Width := ⟨1, zero_lt_one⟩
  have r : x.shore.Twirls (x.cinch a).shore ν := (e v).twirls
  refine ⟨(r.seeds _).obj b, p, fun w => ?_⟩
  obtain ⟨i⟩ := ((e w).valid .direct).points.gen
  exact ⟨Graph.Rep.isoAt i b⟩

end Slots

noncomputable def across {A B C D : DGCat.{0}}
    {f : A ⟶ B} {g : A ⟶ C} {h : B ⟶ D} {i : C ⟶ D} (s : CommSq f g h i) (X) :
    h.obj (f.obj X) ≅ i.obj (g.obj X) :=
  (DMap.objComp f h X).symm ≪≫
    eqToIso (congrArg (fun F => DMap.obj F X) s.w) ≪≫ DMap.objComp g i X

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric

end

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Inertial

open LatticeModifications Emission Reservoir _root_.CategoryTheory DG River UpperHalfPlane
open scoped Water CloudYears

variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι} {A : ι → Cloud}
    {U : UFrame ι} [∀ i, QLinear (A i).C]
    {x : Auric K S A U} (X : x.Inertial)

private lemma tack_whirls {d w : Width} (b : X.Balanced) (e : d ≤ w) :
    X.Whirls X (x.tack d w) (d.val / w.val) := by
  refine X.whirls X e (X.ship.sync e)
    (fun z => (X.ship.widening e).shows (X.pos.slice z)) ?_ (b.widens e)
  intro t a p
  exact ⟨a, p, fun _ f => X.ship.tack_trans_vertex f e a⟩

private lemma ribbon_whirls [DayLaw] [SealLaw] {w a}
    (fee : ∀ v, X.fee w ((X.ribbon w a).obj v) = Bench.Thread.wt a * X.fee w v)
    (pos : 0 < Bench.Thread.wt a) :
    X.Whirls X (X.ribbon w a) (Bench.Thread.wt a) := by
  refine X.whirls X le_rfl ?_ ?_ ?_ fee
  · exact (sync_actor (X.ship.actor w) a).iso (DMap.hMk _).symm
  · intro z
    have f := ((X.ship.flotilla w).bay.sea (X.pos.slice z)).factor a
    exact Price.Factor.mk_shows f pos
  · intro t b p
    refine ⟨PIT.Hedge.loaded b a, p, ?_⟩
    intro d f
    obtain ⟨j⟩ := X.ship.tack_actor_vertex f a b
    exact ⟨(DMap.objMk _ _).trans j⟩

lemma hopping [ShrinkLaw] [DayLaw] : X.Hopping := by
  have : SealLaw := CanvasLaw.sealLaw
  refine ⟨X.tack_whirls, fun _ _ => X.ribbon_whirls, ?_⟩
  intro a ν u Y w fee
  let h := X.toBright
  refine X.whirls Y le_rfl ?_ (u.shows_shrink h w) ?_ (fun b => by rw [fee, one_mul])
  · apply sync_dslide
    obtain ⟨_, _, e⟩ := u.shrinks h
    exact (e w).dslide_actor .direct
  · intro t b p
    obtain ⟨c, q, m⟩ := u.shrink_post h p
    refine ⟨c, q, fun d s => ?_⟩
    obtain ⟨i⟩ := m d
    exact ⟨(across (u.shrink_sq h s) _).trans
      (((x.cinch a).tack d w).h.mapIso i)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Inertial

end
