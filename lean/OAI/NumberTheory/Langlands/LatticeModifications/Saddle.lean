module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.DayAbacus
public import OAI.NumberTheory.Langlands.LatticeModifications.Compass
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Pigment
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw

/-!
# A common wheel with a width-only ray saddle
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Wheel

open Supply Probe

variable {I σ D : Type} {M : Machine I} [Finite σ] {p : σ → Forge M} [AddCommGroup D]

/-- Abacus at a given stamp; width rays, no yaw. -/
def saddle (u : Wheel p) (t : Stamp M) (w : σ → Qty) :
    Abacus M D (Line ℚ (dims p)) where
  stamp := t
  ruler := u.ruler (fun i => (w i).path)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Wheel

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller

open PIT Supply Wall Emission _root_.Filter

/-- Direction stencil with zero yaw. -/
def north {σ D ι : Type} [AddCommGroup D]
    (h : Heading D ι) (w : σ → Qty) : Lab.Stencil σ ι :=
  compass h (I := Unit) (fun i => (w i).path)

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R} {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records}
    {p : x.Wide} {P : Counter S F}
    {b : x.Buttons} {j : ℕ → ℕ}
    {σ : Type} {l : σ → Forge (x.machine m)}
    {D : Deposit (m.station U F) (x.wide p m) P}

namespace Deposit.Fits

variable {w : σ → Qty} (h : D.Fits b j) (s : ∀ a, F.Sunray (w a))
  (axes : ∀ a, l a = x.axis b j m (w a))

include h

lemma base : D.layer.Basic :=
  ⟨h.window.wharf,h.toPosted.ledger.heading⟩

include s axes

/-- Obtain bare wheels on any prescribed finite list. -/
lemma factory :
    Forge.Factory l (x.edict m U F) (fun i => (w i).path) := by
  obtain ⟨_,a⟩ := h.age
  constructor <;> intro i <;> rw [axes]
  · exact a.stocks.axis_stocks _ a.sound a.decks _
  · exact (a.sun _ (s i)).backs a.decks.growing

lemma wheel [Countable σ] :
    ∃ u : Forge.Wheel l, u.Ok (x.edict m U F) (fun i => (w i).path) :=
  (h.factory s axes).wheel h.age.choose_spec.basic

variable {u : Forge.Wheel l} (ready : u.Ok (x.edict m U F) (fun i => (w i).path))

include ready

/-- Wheel authority: same bare capsules, any refining speeds. -/
theorem ok :
    u.Ok D.layer (fun i => (w i).path) := by
  refine ⟨fun i => ?_, ready.disj⟩
  have r := (ready.deploy i).toReady
  have g : (l i).Bright (w i).path D.layer := by rw [axes]; exact h.bright (s i)
  exact ⟨r,g.axis,g.license _
    { r.usage with roles := .of_forall fun _ _ _ => trivial } _ r.grows⟩

end Deposit.Fits

variable [Finite σ] [Serre.Available.{0}]

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false

structure Saddle (D : Deposit (m.station U F) (x.wide p m) P)
    (u : Forge.Wheel l) (w : σ → Qty) (t : Stamp (x.machine m)) (r : ℝ) : Prop where
  bare : (u.saddle t w).Valid ((x.stage U).bill F m) (north F.plainHead w) r (.id _)
  paid : (u.saddle t w).Valid D.paint.bill (north P.ledger.heading w) r (.id _)
  slider : Slider (R := (x.machine m).R)
    ((x.stage U).bill F m) D.paint.bill 0 D.door (u.saddle t w) (u.saddle t w)

namespace Saddle

variable {u : Forge.Wheel l} {w : σ → Qty} {t : Stamp (x.machine m)} {r : ℝ}

lemma along (s : Saddle D u w t r) :
    (u.saddle t w).Valid D.paint.bill (north P.ledger.heading w) r D.door :=
  ⟨s.paid.toPlaced.pre D.door,s.paid.calibrated⟩

end Saddle

namespace Deposit.Fits

variable {u : Forge.Wheel l} {w : σ → Qty} {t : Stamp (x.machine m)} {r : ℝ}

omit [Serre.Available] in
private lemma same (u : Forge.Wheel l) :
    u.reel.Twin (R := (x.machine m).R) U u.reel := by
  refine ⟨fun _ => rfl, fun f => ?_⟩
  exact Eventually.of_forall fun _ _ _ _ => Car.Twin.refl _

omit [Serre.Available] in
private lemma tag (u : Forge.Wheel l) (t : Stamp (x.machine m)) (z) :
    Entry.relabel 0 ((u.saddle (D := Idle) t w).ruler.tag z) =
      (u.saddle (D := P.Yaw) t w).ruler.tag z := by
  let := Fintype.ofFinite σ
  change Entry.relabel 0 (0 + ∑ i, (w i).path (z.level i)) =
     0 + ∑ i, (w i).path (z.level i)
  rw [map_add,map_zero,map_sum]
  rfl

variable [Forge.DialLaw] [DayLaw]

private theorem saddle_any (h : D.Fits b j) (s : ∀ a, F.Sunray (w a))
    (axes : ∀ a, l a = x.axis b j m (w a))
    (ready : u.Ok (x.edict m U F) (fun i => (w i).path))
    (p0 : 0 < r) (scaled : t.Scaled (m.station U F) r)
    (fits : ∀ {roles : Roles I} {c : Batch (x.machine m).N},
      Usage U m.kit F roles c.use → t.Fits (m.station U F) c) :
    Saddle D u w t r := by
  obtain ⟨_,age⟩ := h.age
  have a := Forge.DialLaw.calibrated ready age.basic
  have placed : (u.saddle (D := Idle) t w).Placed ((x.stage U).bill F m) r (.id _) := by
    refine ⟨p0,scaled,fun i => fits (a.accepts i).usage,fun v => ?_⟩
    change t.Fits _ (Batch.word v.1.val.w v.1.val.aux)
    apply fits
    rw [Batch.use_word]
    exact v.1.property.usage
  have c := Forge.DialLaw.calibrated (h.ok s axes ready) h.base
  refine ⟨⟨placed,a⟩, ⟨⟨p0,scaled,placed.packet,fun v => placed.seed (v.1,0)⟩,c⟩,
      ⟨?_,rfl,same u,tag u t⟩⟩
  have i := age.prod.toSetup
  unfold door Years.Painting.door
  apply Playbill.skid 0 i
  exact i.grown.slated
  exact fun _ => rfl

theorem saddle (h : D.Fits b j) (s : ∀ a, F.Sunray (w a))
    (axes : ∀ a, l a = x.axis b j m (w a))
    (ready : u.Ok (x.edict m U F) (fun i => (w i).path))
    (stamp : x.AtMark U m F r t) :
    Saddle D u w t r :=
  h.saddle_any s axes ready stamp.pos stamp.scaled (stamp.fits h.age.choose_spec)

theorem saddle_final (h : D.Fits b j) (s : ∀ a, F.Sunray (w a))
    (axes : ∀ a, l a = x.axis b j m (w a))
    (ready : u.Ok (x.edict m U F) (fun i => (w i).path))
    (stamp : t.Final (m.station U F)) :
    Saddle D u w t 1 :=
  let v := stamp.1
  h.saddle_any s axes ready one_pos
    ⟨⟨v.allowed,v.mark,v.spare,v.factor.isBoundedUnder_le⟩,v.factor⟩
    (fun p => stamp.2 _ p.toAllowed p.spare)

end Deposit.Fits

theorem Deposit.Fits.daywheel [Forge.DialLaw] [DayLaw]
    (h : D.Fits b j) {A} (inc : A ⊆ F)
    {u : x.Daywheel b j m A} (yu : u.Ready U F)
    {t r} (stamp : x.AtMark U m F r t) :
    Saddle D u A.rays t r :=
  h.saddle (fun i => (A.sun_rays i).mono inc) 
    (Years.spokes_eq (Face.daylot_ok inc)) yu stamp

theorem Deposit.Fits.canonical [Forge.DialLaw] [DayLaw]
    (h : D.Fits b j) {A} (inc : A ⊆ F) :
    Saddle D (x.wheel b j m A F) A.rays (x.scenery.stamp m F) 1 :=
  h.daywheel inc (h.age.choose_spec.ready inc) h.age.choose_spec.atMark

omit [Serre.Available]

lemma north_plain (A F : Face) : north F.plainHead A.rays = A.window F := by
  refine Lab.Stencil.ext rfl (funext fun a => ?_)
  change F.pack ((1:ℚ) • _) = _
  rw [one_smul]
  rfl

lemma north_route (P : Counter S F) (w : σ → Qty) (z) :
    (north P.ledger.heading w).route z = P.dir.old ((north F.plainHead w).route z) := by
  simpa only [forward_path] using!
    width_route (I := Unit) P (fun i => (w i).path) z

end OAI.NumberTheory.Langlands.LatticeModifications.Teller
