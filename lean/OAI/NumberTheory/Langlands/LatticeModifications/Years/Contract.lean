module

public import OAI.NumberTheory.Langlands.LatticeModifications.Years.Column
public import OAI.NumberTheory.Langlands.LatticeModifications.Opal
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Price
public import OAI.NumberTheory.Langlands.LatticeModifications.GlassDuet
import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Costs
import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Tour

/-!
# From Opal to Sharp to all openings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Years

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter Crystal Glass
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]
variable {X : Role U r} {b : Audio f C P v} {N : Stand r.v Z}

open Lucent

lemma tidy (g : X.Mint b N) :
    Tidy (wing N.cone) X.factor (X.board b N) where
  outline := g.outline
  anti hz h := g.mono h hz
  scale hz s h := by
    simp only [gap, inf_bot_eq, Snapshot.rk_bot, sub_zero]
    exact g.scale s hz h

omit [GenericKit] [VelocityKit] [Serre.Available] in
lemma stalls (s : X.Stall N) (d : X.d.Valid r U X.A) (t) : (X.loop t).Stall N :=
  ⟨fun _ => d,s.good,s.staff⟩

/-- A contract: besides general pricing regularity, one-slot
calibration and the right to append. -/
structure Contract (r : Station I l y) (b : Audio f C P v) (G : Backbeat v) : Prop
    extends Forecast r b where
  calibrates {k : ℕ} {X : Role U r} {N : Stand r.v {k}} :
    X.Stall N → X.d.Valid r U X.A →
    ∀ L, GoodCone L → L ⊆ N.cone → (∀ x ∈ L, x + 1 ∈ L) → ∀ t : ℕ → X.d.Tape X.A,
    Calibrated v L X.factor (fun n => (X.loop (t n)).aerial b)
      (fun n => (X.loop (t n)).board b N) (X.amount N)
  beats {Z : Finset ℕ} {X : Role U r} {N : Stand r.v Z} :
    X.Stall N → X.d.Valid r U X.A → ∀ (k : Z), k.val = X.d.slot → Beat X b N G k

-- Wrapper to align Sold syntax before specializing Opal.
private structure Ring {sites : I → Type} (v : Viewport U) (c : Capsule C sites)
    (h : c.Valid U) (s : Set (Σ i, sites i)) (t : ℝ) (a : c.aerial.Pic v) : Prop where
  sold : c.Sold h v s t a

private lemma rew {s t a u} (p : X.Sold b u s t a) :
    Ring v (X.play b u) (X.play_valid b u) s t a :=
  ⟨p⟩

private lemma announce {t : X.d.Tape X.A} {u s h a}
    (p : (X.loop t).Sold b u s h a) :
    Ring v (X.d.dyed r b.vox (f.gears S.chassis) P X.A t u)
      ((X.loop t).play_valid b u) s h a :=
  rew (X := X.loop t) p

lemma beat [U.CI] (m : Forecast r b) (G : Backbeat v) (s : X.Stall N)
    (d : X.d.Valid r U X.A) (k : Z) (hk : k.val = X.d.slot)
    (o : Fleet.Opal.{u} f l)
    (ear : ∀ {Y : Role U r}, Y.Stall N → ∀ t z, z ∈ N.cone →
      ∀ radius : I → ℝ, (∀ i, 0 < radius i) → ∀ h,
      Y.Sold b t (N.arrived r Y.A k v.width z radius) h (Y.board b N t z h)) :
    Beat X b N G k := by
  have hm := s.slots.le (Station.Fast.slot d.fast)
  obtain rfl : k = ⟨X.d.slot,hm⟩ := Subtype.ext hk
  have pay := o r b.vox b.has (f.gears S.chassis) P X.A X.d X.valid d v N s.good hm
    (fun t => (X.loop t).board b N) (fun t => (X.loop t).play_valid b)
    (fun t u z hz a ha h => (announce (ear (stalls s d t) u z hz a ha h)).sold)
  let k : Z := ⟨X.d.slot,hm⟩
  refine ⟨Station.Fast.slot d.fast, fun t => tidy (X := X.loop t) (m.mint (stalls s d t)),
    fun n t => ⟨pay.free n t⟩, ?_⟩
  intro i z g zone
  let n : X.d.Note X.A := ⟨(N.atSlot k).reading i.1, Station.Fast.slot d.fast⟩
  obtain ⟨cap,hc,go⟩ := pay.axial n i rfl zone (G.shift N k) (G.shift_tends N k)
  exact ⟨n,cap,hc,fun ℓ hl t => ⟨go ℓ hl t⟩⟩

variable {G : Backbeat v}

lemma Beat.rises [Subsingleton (↥Z)] {k : Z} (p : Beat X b N G k)
    {L} (good : GoodCone L) (sub : L ⊆ N.cone) {c : ℝ} (hc : 0 ≤ c)
    (cap : ∀ t, SoftCap (wing L) ((X.loop t).board b N 0) c) :
    Rises v L X.factor (fun n => (X.loop (p.tape n)).aerial b)
      (fun n => (X.loop (p.tape n)).board b N) c 10 (G.overhead N) where
  coarse := hc
  mag_ge := by norm_num
  tidy n := (p.tidy _).restrict (fun _ hz => ⟨closure_mono sub hz.1,hz.2⟩)
  soft n := fun _ hz => cap _ _ (good.toWing hz)
  grows h := ((p.grows h).restrict sub).pay
  adds := by
    rintro z g zone ⟨j,i⟩ a ha w hw m
    obtain rfl : j = k := Subsingleton.elim ..
    obtain ⟨n,hn⟩ := p.adds (z := z) (g := g) ⟨zone.1,zone.2.trans sub⟩ i ha hw.le m
    exact ⟨n,hn.pay⟩

-- Package aerial and board to switch (unused) drums efficiently.
private structure Strip (C : I → Ac.{0}) [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] (v : Viewport U) (ι : Type) where
  air : Aerial C
  chart : ScoreChart ι Tint (air.Pic v)

private def strip (X : Role U r) (b : Audio f C P v) (N : Stand r.v Z) :
    Strip C v (S.Pegboard Z) :=
  ⟨X.aerial b, X.board b N⟩

private lemma blank {A} (h : r.Valid U A) (e d : Drum S I) :
    strip ⟨A,h,e,[]⟩ b N = strip ⟨A,h,d,[]⟩ b N := rfl

private def Offer (W : Strip C v (S.Pegboard Z)) (M : ℝ) (factor : Tint → ℝ) (N g : Set (Glass.Depth S Z))
    (j : Z) (i : S.clock.Osc) (a w : ℝ) : Prop :=
  ∃ (Y : Aerial C) (E : Chart (S.Pegboard Z) Tint (Y.Pic v)),
    Tidy (wing N) factor E ∧ SoftCap N (E 0) M ∧ LocalPay N W.chart E 0 ∧
    LocalPay g W.chart E (fun y => w + a * y (j,i))

namespace Contract

variable [PriceAPI.{u}] (q : Contract r b G)

include q

private lemma sharp {k} {N : Stand r.v {k}} (s : X.Stall N) (d : X.d.Valid r U X.A) :
    X.Opened b N := by
  let p := q.beats s d ⟨_,s.slots.le (Station.Fast.slot d.fast)⟩ rfl

  have nn : 0 ≤ X.amount N := Role.amount_nonneg
  refine SoftCap.winged ?_ N.goodCone ((q.mint s).outline 0).toDeclines nn
  intro z hz
  obtain ⟨L,good,sub,stable,hz,c,hc,cap⟩ := q.coarse s d z hz
  exact PriceAPI.sharp good (fun t => (X.factor_pos t).le) (p.rises good sub hc cap)
    nn (q.calibrates s d L good sub stable p.tape) 0 z (good.toWing hz)

private lemma single {k} {N : Stand r.v {k}} (s : X.Stall N) : X.Opened b N := by
  by_cases h : X.t = []
  · obtain ⟨A,vld,d,t⟩ := X
    change t = [] at h
    subst t
    obtain ⟨e,_,g⟩ := has_drum vld (s.slots.ge (Finset.mem_singleton_self k))
    let X : Role U r := ⟨A,vld,d,[]⟩
    change SoftCap (wing N.cone) ((strip ⟨A,vld,d,[]⟩ b N).chart 0) (X.amount N)
    rw [blank _ _ e]
    exact q.sharp (X := ⟨A,vld,e,[]⟩) ⟨fun _ => g,s.good,s.staff⟩ g
  exact q.sharp s (s.active h)

variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]
  [U.CI]

lemma opened (s : X.Stall N) : X.Opened b N :=
  tour (fun X Z => ∀ N : Stand r.v Z, X.Stall N → X.Opened b N)
    (fun _ _ _ s => (q.empty s).1)
    (fun _ _ _ _ => q.single)
    (fun _ _ y l r _ s =>
      have a := y.stall_left s
      have b := y.stall_right s
      y.opened (q.mint a).toReady (q.mint b).toReady (l _ a) (r _ b))
    X s.slots N s

lemma soft (s : X.Stall N) :
    SoftCap N.cone (X.board b N 0) (X.amount N) :=
  fun _ hz => q.opened s _ (N.goodCone.toWing hz)

private lemma offer (s : X.Stall N) (d : X.d.Valid r U X.A)
    (k : Z) (hk : k.val = X.d.slot) {z g} (zone : CardZone 10 N.cone z g)
    (i) {a w} (ha : 0 < a) (hw : a * G.overhead N < w) :
    Offer (strip X b N) (X.amount N) X.factor N.cone (Metric.closedBall z g) k i a w := by
  let p := q.beats s d k hk
  obtain ⟨n,h⟩ := p.adds zone i ha hw.le 0
  exact ⟨_,_,p.tidy (p.tape n),q.soft (stalls s d _),
    (p.grows (Nat.zero_le n)).pay,h.pay⟩

lemma admits (s : X.Stall N) (h : X.t = []) :
    Admits v N.cone X.factor (X.aerial b) (X.board b N) (X.amount N) 10 (G.overhead N) where
  nonneg := Role.amount_nonneg
  tidy := tidy (q.mint s)
  soft := q.soft s
  adds := by
    rintro z g zone ⟨j,i⟩ a ha w hw
    obtain ⟨A,vld,d,t⟩ := X
    change t = [] at h
    subst t
    obtain ⟨e,he,r⟩ := has_drum vld (s.slots.ge j.2)
    let Y : Role U _ := ⟨A,vld,e,[]⟩
    have s' : Y.Stall N := ⟨fun _ => r,s.good,s.staff⟩
    let X : Role U _ := ⟨A,vld,d,[]⟩
    change Offer (strip ⟨A,vld,d,[]⟩ b N) (X.amount N) X.factor N.cone
      (Metric.closedBall z g) j i a w
    rw [blank _ _ e]
    exact q.offer (X := Y) s' r j he.symm zone i ha hw

end Contract

end OAI.NumberTheory.Langlands.LatticeModifications.Years
