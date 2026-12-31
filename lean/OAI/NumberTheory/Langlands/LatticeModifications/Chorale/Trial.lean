module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chorale.Choir
public import OAI.NumberTheory.Langlands.LatticeModifications.Chorale.Surf
public import OAI.NumberTheory.Langlands.LatticeModifications.Chorale.Packet
public import OAI.NumberTheory.Langlands.LatticeModifications.Chorale.Triad
import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Plug

/-!
# The cast in a frame bank
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Chorale

open CategoryTheory.Langlands

open Filter Set
open scoped _root_.Topology

set_option autoImplicit false

/-!
## Single-voice setting in a frame
-/

section
open Lucent Crystal Crystal.Singer
open scoped Ac

universe u
section
variable {I : Type u} {U : UFrame I}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)] [∀ i, TauDepth (C i)]
  [Serre.Available.{u}] {ι S : Type} [Fintype ι]

section
variable [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, Subsingleton (Eval (C i))] {v : Viewport U} {X : Aerial C} {b : X.Watt}

def Amp.line (x : Cord v b) : Amp (X.sound v) x.src ι where
  obj := x.tgt
  sound := b.target.sound v
  pulse := x.pulse
  rate := b.gain.rank
  works := pulse_nozzle x
  pos := b.gain.pos
  unit := b.unit
  play := x.play
  sub := x.play_sub
  mono := fun _ _ => (x.play_le ..).mpr
  sup := x.play_sup
  bot := x.play_bot
  inf := x.play_inf
  display := x.display
  plane _ _ _ := rfl
  mask _ _ := rfl
  μ _ := rfl

end
end

open FieldSetup MGL Glass
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {Z : Finset ℕ} {n : Type}
  {U : UFrame I} {r : Station I l y}
  [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]
  [∀ i, Subsingleton (Eval (C i))]
  {a : Audio f C P v}

variable {J T : Type} {V : UFrame J} {E : Era r.v Z J} {ω : ℝ} {W : UFrame T}
  {e : Sliver W}

set_option backward.isDefEq.respectTransparency.types false in
/-- A spectral cut, charged within a packet. -/
structure Screening (a : Audio f C P v) (X : Role U r)
    (fr : E.Framed V ω) (e : Sliver W)
    (u : T → S.Pegboard Z → ℝ) (b : T → ℝ) (z : S.Pegboard Z → ℝ) (B : ℝ)
    (q : Pkt Z S.clock.Osc) where
  card : X.Scorecard a E V ω
  probe : card.estate.Probe e u b z B
  inside : q.pool ⊆ simplex z B
  mask : (probe.spec 0).mask q.poolᶜ ≤ probe.cut

/-- Packet specifier for the station requests. On a parent, request
the same packet as the X-child (different from the actual charged packet). -/
structure Script (S' A : Type) where
  pitch : (S' → ℝ) → Tint
  zero : pitch 0 = 0
  pkt : Pkt S' A

namespace Screening
variable {X : Role U r} {u : T → S.Pegboard Z → ℝ} {b : T → ℝ}
  {z : S.Pegboard Z → ℝ} {B : ℝ} {q : Pkt Z S.clock.Osc} {fr : E.Framed V ω}
  (s : Screening a X fr e u b z B q)

def setting :
    Setting (S.Pegboard Z) (ordinary V E.depot v (X.aerial a)) e.zoom Tint where
  K := E.cone
  sub := fun _ => fr.dirs.toWing
  factor := X.factor
  nonneg := s.card.estate.nonneg
  base := s.card.estate.base
  D := s.card.chart
  c := X.rate * ω
  pos := s.probe.pos
  clear := s.card.clear
  pages := _
  binds := s.card.binds
  y := u
  b := b
  z := z
  B := B
  slit := s.probe.slit
  wide := s.probe.wide
  a := Amp.line s.probe.cord

def cost := s.probe.cost q.pool

include s in
lemma pos : 0 < ω :=
  pos_of_mul_pos_right s.setting.pos X.rate_pos.le

variable (d : Script Z S.clock.Osc)

abbrev call (_ : Screening a X fr e u b z B q) (d : Script Z S.clock.Osc)
    : Call (S.Pegboard Z) Z Tint :=
  ⟨d.pitch, d.zero, q.pool, X.rate * d.pkt.size⟩

def mic := s.setting.mic (s.call d)

lemma ready : (s.mic d).Ready :=
  s.setting.ready _ q.meas s.inside q.vol_pos (mul_pos X.rate_pos d.pkt.size_pos)

lemma pure (h : Tuned X.factor d.pitch) : (s.mic d).Pure :=
  s.setting.pure _ h s.inside (s.ready d)

lemma spectrum : (s.mic d).spec 0 = s.probe.spec 0 :=
  s.setting.spec_zero _

lemma cost_eq : (s.mic d).cost s.probe.cut = s.cost := by
  erw [Mic.cost, s.spectrum]
  rfl

lemma paid_ratio (tempo : T × J × I → Tempo)
    (width : ∀ k, v.width k.2.2 * e.η k.1 = (tempo k).w)
    {r' : ℝ} (ratio : q.size = d.pkt.size * r') :
    (s.mic d).Paid (ω * r') tempo s.probe.cut where
  toReady := s.ready d
  width := width
  eqn := by
    unfold mic
    rw [s.setting.mass (s.call d) q.meas s.inside]
    change X.rate * ω * MeasureTheory.volume.real q.pool = X.rate * d.pkt.size * _
    rw [q.vol, ratio, mul_mul_mul_comm]
  fee := by
    erw [Mic.Fee, Mic.free, Mic.high, Mic.layer, s.spectrum]
    exact ⟨s.mask, s.probe.layer.2⟩

lemma paid (tempo : T × J × I → Tempo)
    (width : ∀ k, v.width k.2.2 * e.η k.1 = (tempo k).w)
    (same : d.pkt = q) : (s.mic d).Paid ω tempo s.probe.cut :=
  by simpa only [mul_one] using s.paid_ratio d tempo width (r' := 1) (by rw [same, mul_one])

end Screening

end

/-!
## Cast for a frame test
-/

section
open FieldSetup MGL Glass
open Lucent Crystal Crystal.Singer

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {Z : Finset ℕ} {n : Type}
  {U : UFrame I} {r : Station I l y}
  [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]
  {a : Audio f C P v}

variable {J T : Type} {V : UFrame J} {E : Era r.v Z J} {ω : ℝ} {W : UFrame T}
  {e : Sliver W}

structure Trial (a : Audio f C P v) (h : Troupe r U n) (fr : E.Framed V ω) (e : Sliver W) where
  x : T → S.Pegboard Z → ℝ
  b : T → ℝ
  c : T → ℝ
  z : S.Pegboard Z → ℝ
  A : ℝ
  B : ℝ
  p₁ : Pkt Z S.clock.Osc
  p₂ : Pkt Z S.clock.Osc
  fast (j) : Screening a (h.left j) fr e x b z A p₁
  slow (j) : Screening a (h.right j) fr e x c z B p₂
  whole : Screening a h.parent fr e x (b+c) z (A+B) (p₁.plus p₂)
  test (j) : (fast j).probe.Test (slow j).probe whole.probe ((a.counter r).split (h.cat j))

structure Libretto (h : Troupe r U n) (Z : Finset ℕ) where
  e₁ : n → (Z → ℝ) → Tint
  e₂ : n → (Z → ℝ) → Tint
  tuned₁ (j) : Tuned (h.left j).factor (e₁ j)
  tuned₂ (j) : Tuned (h.right j).factor (e₂ j)

namespace Trial

variable {h : Troupe r U n} {fr : E.Framed V ω}
  (s : Trial a h fr e) (d : Libretto h Z)

def fastScript (j : n) : Script Z S.clock.Osc := ⟨d.e₁ j, (d.tuned₁ j).zero, s.p₁⟩
def slowScript (j : n) : Script Z S.clock.Osc := ⟨d.e₂ j, (d.tuned₂ j).zero, s.p₂⟩
def wholeScript : Script Z S.clock.Osc := ⟨0, rfl, s.p₁⟩

def tempo (k : T × J × I) : Tempo where
  w := v.width k.2.2 * e.η k.1
  x := v.width k.2.2 * s.b k.1
  y := v.width k.2.2 * s.c k.1

def feed (j) := (s.test j).choose

def cast : Cast (W.prod (V.prod U)) (fun k => C k.2.2) n (S.Pegboard Z) Z where
  b := s.tempo
  X j := (s.fast j).mic (s.fastScript d j)
  Y j := (s.slow j).mic (s.slowScript d j)
  Z := s.whole.mic s.wholeScript
  x j := (s.fast j).probe.cut
  y j := (s.slow j).probe.cut
  z := s.whole.probe.cut
  send j := ((E.depot.outer I).reindex Prod.snd).arrow (e.viewport (v.outer V))
    (((((a.counter r).split (h.cat j)).outer V).outer W).watt
      (s.fast j).probe.power (s.slow j).probe.power s.whole.probe.power (s.feed j))

variable [Nonempty n]

lemma wide₁ : e.zoom.Wide E.cone s.x s.b := (s.fast (Classical.ofNonempty)).probe.wide
lemma wide₂ : e.zoom.Wide E.cone s.x s.c := (s.slow (Classical.ofNonempty)).probe.wide

lemma beat : ∀ᶠ k in (W.prod (V.prod U)).f, (s.tempo k).Valid ∧
    0 ≤ (s.tempo k).H ∧ (s.tempo k).H ≤ v.W k.2.2 := by
  change ∀ᶠ t in W.f, ∀ᶠ j in V.f, ∀ᶠ i in U.f, (s.tempo (t,j,i)).Valid ∧
    0 ≤ (s.tempo (t,j,i)).H ∧ (s.tempo (t,j,i)).H ≤ v.W i
  filter_upwards [s.wide₁.feasible 0 0, s.wide₂.feasible 0 0] with t hb hc
  simp only [mul_zero, add_zero] at hb hc
  refine .of_forall fun j => ?_
  filter_upwards [v.wide (s.b t + s.c t + e.η t)] with i hi
  have h0 : (s.tempo (t,j,i)).Valid :=
    ⟨mul_pos (v.width_pos _) (e.pos _), (mul_pos (v.width_pos _) hb.2).le,
      (mul_pos (v.width_pos _) hc.2).le⟩
  exact ⟨h0, add_nonneg (add_nonneg h0.x h0.y) h0.w.le, by simpa [Tempo.H, tempo, mul_add] using hi⟩

lemma exam : (s.cast d).Exam ω (s.p₁.growth s.p₂) where
  valid := s.beat.mono fun _ => And.left
  px j := (s.fast j).pure (s.fastScript d j) (d.tuned₁ j)
  py j := (s.slow j).pure (s.slowScript d j) (d.tuned₂ j)
  fast j := (s.fast j).paid (s.fastScript d j) s.tempo (fun _ => rfl) rfl
  slow j := (s.slow j).paid (s.slowScript d j) s.tempo (fun _ => rfl) rfl
  whole := s.whole.paid_ratio s.wholeScript s.tempo (fun _ => rfl) (s.p₁.plus_size s.p₂)
  test j := (s.test j).choose_spec

variable [Fintype n] [Nonempty Z]

lemma pass (p₀ : Pressure.{u}) {t : Tolerance}
    (ht : Tame.{u} (Fintype.card S.clock.Osc) (Fintype.card Z) t)
    (hs : s.p₂.a ≤ t.δ * s.p₁.a)
    (can : (s.cast d).CanSing (Fintype.card S.clock.Osc) ω) :
    Pass t (fun j => (s.fast j).cost) (fun j => (s.slow j).cost) s.whole.cost := by
  obtain ⟨lo, hi⟩ := s.p₁.growth_bounds s.p₂ hs
  have fx : (fun j => ((s.cast d).X j).cost ((s.cast d).x j)) = fun j => (s.fast j).cost :=
    funext (fun j => (s.fast j).cost_eq (s.fastScript d j))
  have fy : (fun j => ((s.cast d).Y j).cost ((s.cast d).y j)) = fun j => (s.slow j).cost :=
    funext (fun j => (s.slow j).cost_eq (s.slowScript d j))
  have fz : (s.cast d).Z.cost (s.cast d).z = s.whole.cost :=
    s.whole.cost_eq s.wholeScript
  have hp := p₀ s.whole.pos (s.cast d) lo hi ht (s.exam d) can
  rw [fx, fy, fz] at hp
  exact hp

end Trial

end

/-!
## Session pipes and performance
-/

section
open FieldSetup MGL Glass
open Lucent Crystal Crystal.Singer

universe u

private lemma through_depot {I : Type u} {U : UFrame I} {C : I → Ac.{0}}
    [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LocalCore (C i)]
    [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)] [∀ i, StarTensor (C i)]
    [∀ i, WindowTensor (C i)] {X Y Z : Aerial C}
    (P : Depot I) (v : Viewport U) (s : X.Sends Y Z) (a : X.Watt) (b : Y.Watt) (c : Z.Watt)
    (feed : a.gain.Feeds b.gain c.gain) (i) (r : P.racks i)
    (h : ℝ) (hl : 0 ≤ h) (hu : h ≤ v.W i) (x y z)
    (t : Triad h (prefArrow (v.W i) (s.send i)) x y z) :
    Triad h (P.arrow v (s.watt a b c feed) i)
      ((P.cord v a).pulse i ((Diagonal.incl _ r).push x))
      ((P.cord v b).pulse i ((Diagonal.incl _ r).push y))
      ((P.cord v c).pulse i ((Diagonal.incl _ r).push z)) :=
  Triad.pulse hl hu (depot_plugged P v s a b c feed i)
    (t.push _ _ _ (Diagonal.incl_arrow ..))

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {Z : Finset ℕ} {n : Type}
  {U : UFrame I} {r : Station I l y}
  [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]
  {a : Audio f C P v}

variable {J T : Type} {V : UFrame J} {E : Era r.v Z J} {ω : ℝ} {W : UFrame T}
  {e : Sliver W}

namespace Trial

variable {h : Troupe r U n} {fr : E.Framed V ω}
  (s : Trial a h fr e) (d : Libretto h Z)

variable (D₁ D₂ : Stencil (S.Pegboard Z)) (δ : T → Slack Tint)

private def band (k : T × J) (r₀ : (E.batch k.2).ι) :=
  h.band a ((E.batch k.2).stand r₀) (E.R k.2) d.e₁ d.e₂ s.p₁ s.p₂ D₁ D₂
    (s.x k.1) (s.b k.1) (s.c k.1) (e.η k.1) (δ k.1)

variable [Nonempty n]

private def pipe : Pipe (layout W V U) (s.band d D₁ D₂ δ) ((s.cast d).band D₁ D₂) where
  x j := (s.fast j).setting.tube ((s.fast j).call (s.fastScript d j)) D₁ δ
  y j := (s.slow j).setting.tube ((s.slow j).call (s.slowScript d j)) D₂ δ
  z := s.whole.setting.tube (s.whole.call s.wholeScript) default δ
  tempo := .of_forall fun _ _ => rfl
  rate j := .of_forall (feed_rank (s.feed j))
  echo j := by
    filter_upwards [s.beat] with k hk r₀ x y z t
    exact through_depot ((E.depot.outer I).reindex Prod.snd) (e.viewport (v.outer V))
      ((((a.counter r).split (h.cat j)).outer V).outer W)
      (s.fast j).probe.power (s.slow j).probe.power s.whole.probe.power
      (s.feed j) k r₀ (s.tempo k).H hk.2.1 hk.2.2 x y z t

variable [Fintype n]

include s in
omit [Nonempty n] in
lemma booked : ∀ᶠ j in V.f, ∀ r₀, h.Booked ((E.batch j).stand r₀) := by
  filter_upwards [eventually_all.mpr (fun j => (s.fast j).card.stalls),
    eventually_all.mpr (fun j => (s.slow j).card.stalls), s.whole.card.stalls]
      with _ hx hy hz r₀
  exact ⟨fun j => hx j r₀, fun j => hy j r₀, hz r₀⟩

include s in
omit [Nonempty n] [Fintype n] in
lemma full : ∀ᶠ j in V.f, Nonempty (E.batch j).ι := by
  filter_upwards [fr.limit.eventually (lt_mem_nhds s.whole.pos)] with j hj
  by_contra! emp
  simp [Era.omega, Carton.area] at hj

private def balance (E : Era r.v Z J) (m : ℝ) (k : T × J) (r₀ : (E.batch k.2).ι) :=
  m * (((E.batch k.2).stand r₀).area / E.R k.2 ^ Fintype.card (S.Pegboard Z))

set_option backward.isDefEq.respectTransparency.types false in
private lemma sings (Q : Program Z) (m : ℝ)
    (hget : ∀ᶠ k in (W.prod V).f, ∃ c, ∀ r₀,
      (s.band d D₁ D₂ δ k r₀).Sings (Fintype.card S.clock.Osc) Q c (balance E m k r₀)) :
    ∃ c, ((s.cast d).band D₁ D₂).Sings (Fintype.card S.clock.Osc) Q c (m*ω) := by
  have : Nonempty (Coins I n) := ⟨⟨0,0,0,0⟩⟩
  obtain ⟨c, hc⟩ := pick hget
  refine ⟨_, (s.pipe d D₁ D₂ δ).sings ?_ ?_ ?_ hc⟩
  · change ∀ᶠ _ in W.f, ∀ᶠ j in V.f, Nonempty (E.batch j).ι
    exact .of_forall fun _ => s.full
  · exact Function.LeftInverse.injective (g := fun x => (x.1.1,x.1.2,x.2)) (fun _ => rfl)
  · have ts : Tendsto Prod.snd (W.prod V).f V.f :=
      fun _ hh => show ∀ᶠ _ in W.f, ∀ᶠ j in V.f, _ from .of_forall fun _ => hh
    simp only [balance, ← Finset.mul_sum, ← Finset.sum_div]
    exact (fr.limit.comp ts).const_mul m

lemma canSing (rehearsed : h.Rehearsed a Z) :
    ∃ d, (s.cast d).CanSing (Fintype.card S.clock.Osc) ω := by
  obtain ⟨e₁,e₂,t₁,t₂,get⟩ := rehearsed
  let d : Libretto h Z := ⟨e₁,e₂,t₁,t₂⟩
  refine ⟨d, fun Q => ?_⟩
  obtain ⟨B₁,hB₁⟩ := s.wide₁.bounded
  obtain ⟨B₂,hB₂⟩ := s.wide₂.bounded
  obtain ⟨D₁,D₂,air,f₁,f₂,m,hm,get'⟩ :=
    get s.p₁ s.p₂ Q (max (max B₁ B₂) 1) (lt_max_of_lt_right one_pos)
  refine ⟨D₁, D₂, fun _ => f₁, fun _ => f₂, m, hm, ?_⟩

  have hx := air_clear s.wide₁ air
  have hy := air_clear s.wide₂ air
  have ns : Nonempty (Slack Tint) := ⟨⟨0,0⟩⟩
  obtain ⟨δ,hδ⟩ := pick ((((hB₁.and hB₂).and hx).and hy).mono fun t ht =>
    get' (s.x t) (s.b t) (s.c t) (e.η t)
      (le_max_of_le_left (le_max_of_le_left ht.1.1.1))
      (le_max_of_le_left (le_max_of_le_right ht.1.1.2))
      (ht.1.2.mono (subset_univ _)) (ht.2.mono (subset_univ _)))
  refine s.sings d D₁ D₂ δ Q m ?_
  change ∀ᶠ t in W.f, ∀ᶠ j in V.f, ∃ c, ∀ r₀,
    (s.band d D₁ D₂ δ (t,j) r₀).Sings (Fintype.card S.clock.Osc) Q c _
  filter_upwards [hx, hy, hδ] with t hxt hyt ht
  filter_upwards [fr.common, s.booked] with j hj bok
  obtain ⟨c,hc⟩ := ht _ (E.R_pos j)
  exact ⟨c, fun r₀ => hc _ (bok r₀) (hxt.mono (hj r₀).ge) (hyt.mono (hj r₀).ge)⟩

end Trial

end

end OAI.NumberTheory.Langlands.LatticeModifications.Chorale
