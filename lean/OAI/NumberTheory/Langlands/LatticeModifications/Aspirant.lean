module

public import OAI.NumberTheory.Langlands.LatticeModifications.Outpost.Singer
public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainFlash
public import OAI.NumberTheory.Langlands.LatticeModifications.Agency
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ink.InkZoom

/-!
# Uniform licenses from an assembly thermometer
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Rates Supply Compression _root_.Filter

variable [GenericKit.{0}] {B : Backdrop}

omit [GenericKit] in
private lemma assoc {C D E F : SG} (x : SGFun C D) (y : SGFun D E) (z : SGFun E F) :
    x.seq (y.seq z) = (x.seq y).seq z := by
  simp [SGFun.seq]

private lemma assoc' (o : Outpost B) : B.rep.seq o.fiber.core = o.singer.rep.fiber :=
  assoc B.rep o.cast.core (genT o.C).core

omit [GenericKit] in
private lemma castFire {K : LabelKit} {C : Ac.{0}}
    [Abel C] [Measured C] [Tensor C] [TensorMeasured C]
    {R R' : KitRep K C} (e : R = R') (T : Thermometer R)
    {ι : Type} [Fintype ι] {A : Lab K} {bank : Option ι → Lab K} (M : Press A bank) :
    ∃ T' : Thermometer R', (∀ L, T.m L ≍ T'.m L) ∧ M.fire T ≍ M.fire T' := by
  cases e
  exact ⟨T,fun _ => .rfl,.rfl⟩

variable [VelocityKit.{0}]

/-- The calibration needed for thermal masks. -/
structure Outpost.Aspirant (o : Outpost B)
    [Abel B.N] [Measured B.N] [TensorMeasured B.N]
    (θ : Thermometer B.rep) (b : ℝ) (t : Tuner) : Prop where
  tuner : o.tuner = t
  valid : o.singer.Valid
  cal : o.singer.Cal b
  scale : o.fiber.toAF.Scales 1
  marks : ∀ L, ((θ.push o.fiber scale).m L).Marks (fun s => o.vocal.draw (EN.anchor o.geo L s))

namespace ArchFlash

private def dummy (B : Backdrop) (p : Nat.Primes) (t : Tuner) : Fleet B.rates p where
  tuner := t
  lam _ := 1
  lam_pos _ := one_pos
  lam_bdd := ⟨_,one_pos,by simp⟩
  has _ := False

private lemma rigorous (p : Nat.Primes) (t : Tuner) : (dummy B p t).Rigorous where
  consistent h := False.elim h
  represented h := False.elim h

omit [GenericKit] [VelocityKit] in
private lemma ready {Leg : Type} [Fintype Leg] {c : ClockData Leg} {h : Chassis c} {R : Reel c}
    {b : Band h R} {m : Micro} {B L : ℝ}
    (h : b.Ready m B L) : b.BuzzOK m B L where
  pos := h.pos
  size := h.size
  ripe := h.ripe
  total := h.total

variable [Abel B.N] [Measured B.N] [TensorMeasured B.N] [LengthComplete B.N]
  {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

variable (θ : Thermometer B.rep) (b : ℝ) (t : Tuner)

private lemma render {ι : Type} [Fintype ι] {A : Lab B.K} {bank : Option ι → Lab B.K}
    {o : Outpost B}
    (M : Press A bank) (g : o.Aspirant θ b t) :
    o.singer.Fires M (M.render o (M.fire θ)) := by
  obtain ⟨Y,p,q⟩ := castFire (assoc' o) (θ.push o.fiber g.scale) M
  exact ⟨Y, fun L => (eq_of_heq (p L)) ▸ g.marks L,
    (M.map_fire _ g.scale θ).trans (eq_of_heq q)⟩

theorem sponsor [AgencyAPI] {serve : Outpost B → Prop}
    (h : ∀ o, serve o → o.Aspirant θ b t) (N : ℝ) :
    ∃ D : ℝ, Sponsor S t serve N D := by
  have a := AgencyAPI.law B.rates t
  obtain ⟨X,hX⟩ := eventually_atTop.mp (eventually_comap.mp (a.raw S.chassis))
  obtain ⟨Y,hY⟩ := eventually_atTop.mp ((a.heat S.chassis).and
    (Ink.tendsto_zoom_M.eventually (eventually_ge_atTop N)))
  refine ⟨max (max N X) Y, fun e => (h _ e).tuner, ?_, ?_⟩
  · intro m w R k g l fits
    rw [max_le_iff,max_le_iff] at l
    have ag := hX _ l.1.2 m rfl
    obtain ⟨M,hm⟩ := ag.ship fits
    refine ⟨M,M.fire θ,l.1.1, fun o e => ?_⟩
    have g := h o e
    exact ⟨hm g.valid g.tuner (render θ b t M g),
      ready ((ag.week (rigorous o.p t) rfl).ready fits)⟩
  · intro s q l fits
    obtain ⟨ag,n⟩ := hY s ((le_max_right ..).trans l)
    obtain ⟨M,hm⟩ := ag.ship fits b
    refine ⟨M,M.fire θ,n, fun o e => ?_⟩
    have g := h o e
    exact ⟨hm g.valid g.tuner g.cal (render θ b t M g),
      ready ((ag.week (rigorous o.p t) rfl).ready fits)⟩
end ArchFlash
end OAI.NumberTheory.Langlands.LatticeModifications
