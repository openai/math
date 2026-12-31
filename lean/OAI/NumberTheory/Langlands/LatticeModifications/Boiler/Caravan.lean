module

public import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.Gauge
public import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.OnAir
public import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.Parcel

/-!
# Paid trip

One concert purchases annual slab packs on any desired mask that
is still small at the aperture `m` in the amplified voice.
Works for unary dust and multi insertion, including the bank.

Convention: `M` (upper mass bound) goes into `fare`; lower bounds
only needed for a *positive* deficit tolerance. There is no uniform
positivity hypothesis on the actual budget.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Boiler

open Mirror Filter Hum
open scoped Ac ENNReal
open Custodian (Books Wallet Register)

variable {I : Type} {U : UFrame I} {g : I → Gear}
  {b : Books g} {R : Type*} {W : Wallet U g R b} {q : Cue R}

namespace Gauge

variable {A : Badges} {r : ℝ}
  (p : Gauge (W A) r)
  (t : Tick U g)
  {c : ℝ}

def plain (p : Gauge (W A) r) (t : Tick U g) (e : q.plays A 0 c) :
    Role W 1 q t.h where
  A := A
  fee := 0
  radius := c
  plays := e
  cash := 0
  nonneg := le_rfl
  limit _ := le_rfl
  job := {
    le := by simpa using (smul_nonneg t.pulse.pos.le (show (0 : R → ℝ) ≤ 1 from fun _ => zero_le_one))
    step := by simp
    room := ⟨le_rfl, _, p.deep t.pulse, fun _ => t.pulse.pos.le⟩
    room' := by simpa [Pi.smul_def] using Epic.Crate.deep_room (p.deep t.pulse)
    cap := ⊤
    base := layer t.a _
    top := p.top
    bot := by simpa [Pi.smul_def] using p.layer_full t.pulse
  }

variable {η : ℝ} {a : R → ℝ}
variable (s : Tick.Shift U g η) (nn : 0 ≤ a) (bound : ∀ i, a i ≤ η)

include p s nn bound in
lemma hires :
    ∃ x : Loop (W A) a (a+t.h • 1) t.h, layer (fun i => t.a i+η) _ ≤ x.base := by
  have d := p.deep (t.shift s)
  have le : a ≤ a+t.h • 1 := fun i => by simpa using t.pulse.pos.le
  have hle (i) : (a+t.h • 1) i ≤ t.h + η := by rw [add_comm t.h]; simpa using bound i
  have room : (W A).crate.Room a := ⟨nn, _, d, fun i => (le i).trans (hle i)⟩
  obtain ⟨cap,hcap⟩ := p.fiscal.exists_full room
  obtain ⟨base,hbase,h⟩ := p.full_above (t.shift s) (nn.trans le) hle
  exact ⟨⟨le, by simp, room, ⟨nn.trans le, _, d, hle⟩, cap, base, hcap, hbase⟩,h⟩

def charged (e : q.plays A a c) : Role W 1 q t.h where
  A := A
  fee := a
  radius := c
  plays := e
  cash := η
  nonneg := s.1
  limit := bound
  job := (p.hires t s nn bound).choose

lemma charged_base (e : q.plays A a c) :
    layer (fun i => t.a i+η) _ ≤ (p.charged t s nn bound e).job.base :=
  (p.hires t s nn bound).choose_spec

end Gauge


def fare (ε M : ℝ) := ε / (4*M)

lemma fare_pos {ε M} (h : 0 < ε) (k : 0 < M) : 0 < fare ε M :=
  div_pos h (by positivity)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {sh : ℕ → S.QuakeShape} {r : Station I l sh}
variable {Z : Finset ℕ} {T : Set Crystal.Tolerance}
variable {K : Type} [Fintype K]

def Route (r : Station I l sh) (Z : Finset ℕ) (b : Books g)
    (X Y : K → Badges) (A : Badges) (n : ℕ) (U : UFrame I) : Prop :=
  Fintype.card K = 1 ∧ (∀ j, BoxOffice.Dominates r U Z (X j) A)
  ∨ n ≤ Fintype.card K ∧ (∀ j, BoxOffice.Dominates r U Z (Y j) A) ∧
    BoxOffice.Diverse r U Z X ∧
    ∀ j, ∀ᶠ i in U.f, b.mul (X j) (Y j) A i = turn (b.mul (Y j) (X j) A) i

structure Trip (r : Station I l sh) (Z : Finset ℕ) (T : Set Crystal.Tolerance)
    (t : Tick U g) (x y : K → Role W 1 q t.h) (z : Role W 1 q t.h)
    (c m M ε δ η B : ℝ) : Prop where
  positive : 0 < ε
  price : 0 < M
  pos : 0 < m
  le : m ≤ c
  dim : 0 < Fintype.card (S.Pegboard Z)
  tunes : Crystal.Tunes T
  shift : Tick.Shift U g η
  cost : η*B ≤ ε/8
  left (j) : (x j).radius ≤ c
  right (j) : m ≤ (y j).radius
  upper : q.budget * vol (Fintype.card (S.Pegboard Z)) c ≤ M
  lower :
    let d := Fintype.card (S.Pegboard Z)
    δ ≤ temp d T (fare ε M) * (q.budget * vol d m)
  full (j) : (y j).prize = t.h * (q.budget * vol (Fintype.card (S.Pegboard Z)) (y j).radius)
  mix (j) : (x j).Mix (y j) z
  route : Route r Z b (fun j => (x j).A) (fun j => (y j).A) z.A (pilot T (fare ε M)).N U
  exact (j) : (x j).job.cap = ⊤ ∧ (x j).job.base = layer t.a _
  final : layer (fun i => t.a i+η) _ ≤ z.job.base
  bound : ∀ᶠ i in U.f, (g i).c.rank (b.v z.A i) / (W z.A).money.unit i ≤ B

abbrev Passage (b : Books g) (X Y : K → Badges) (A : Badges) (i : I)
    (mask : ∀ j, (g i).c.Cut (b.v (Y j) i)) (rate : Badges → ℝ)
    (h ε δ : ℝ) : Prop :=
  Parcel.Pack (fun j => b.mul (X j) (Y j) A i) mask (fun j => rate (X j))
    (fun j => rate (Y j)) (rate A) h δ ε

lemma passage_of_meter {X Y : K → Badges} {A i mask} {m n : Badges → ℝ} {h ε δ}
    (hx : ∀ j, m (X j) = n (X j)) (hy : ∀ j, m (Y j) = n (Y j)) (ha : m A = n A)
    (hp : Passage b X Y A i mask m h ε δ) : Passage b X Y A i mask n h ε δ := by
  unfold Passage at *
  simpa only [hx,hy,ha] using hp

namespace Trip

open CategoryTheory.Langlands

variable {t : Tick U g} {x y : K → Role W 1 q t.h} {z : Role W 1 q t.h}
    {c m M ε δ η B : ℝ}
    (h : Trip r Z T t x y z c m M ε δ η B)
include h

local notation "d" => Fintype.card (S.Pegboard Z)
local notation "Λ" => q.budget * vol d m
local notation "e" => fare ε M

lemma request (nn : 0 ≤ q.budget) : Request r Z T x y z c m Λ e := by
  have ep := fare_pos h.positive h.price
  refine ⟨h.dim, h.tunes, ep, h.pos, h.le, h.left, h.right, le_rfl, ?_, h.mix, h.route⟩
  intro j
  rw [h.full]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg (temp_pos d T e ep).le
    (mul_nonneg nn (vol_pos _ h.pos).le))) t.pulse.pos.le

lemma thresh : ENNReal.ofReal (t.h*δ) ≤ .ofReal (temp d T e * t.h * (Λ)) :=
  ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_left h.lower t.pulse.pos.le).trans_eq (by ring))

lemma loss : ENNReal.ofReal (e*t.h*(Λ)*(c/m)^d) < .ofReal (t.h * (ε/2)) := by
  apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos t.pulse.pos (half_pos h.positive))).mpr
  have ub := mul_le_mul_of_nonneg_left h.upper
    (mul_nonneg (fare_pos h.positive h.price).le t.pulse.pos.le)
  rw [vol_ratio _ _ h.pos, ← mul_assoc q.budget, ← mul_assoc] at ub
  refine ub.trans_lt ?_
  have mp := h.price
  rw [show e*t.h*M = t.h*(ε/4) by unfold fare; field_simp]
  exact mul_lt_mul_of_pos_left (by linarith [h.positive]) t.pulse.pos

variable [Serre.Available.{0}] {v : Viewport U}
variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LocalCore (C i)]
  [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
  [∀ i, Subsingleton (Eval (C i))]
variable {O : BoxOffice C r v}
variable {ok : Badges → Prop} {pic : O.Still R}
variable [Nonempty K]

lemma pack (api : GiftAPI) (bc : Broadcast O W Z ok pic)
    (gig : O.Gig Z T ok 1 pic q (fun _ => True)) :
    ∀ᶠ i in U.f, Passage b (fun j => (x j).A) (fun j => (y j).A) z.A i ⊥
      (fun A => (W A).money.unit i) (t.a i) ε δ := by
  obtain ⟨u⟩ := bc
  have gift := (h.request gig.sound.budget_nonneg).direct api u gig t.pulse.pos trivial
  have got := Parcel.deliver gift h.thresh h.loss
    (fun j => (W (x j).A).money.pos) (fun j => (W (y j).A).money.pos) (W z.A).money.pos
    t.pulse.lim h.shift.1 (t.years h.shift h.positive h.cost) h.bound h.exact
    (fun _ => bot_le) (.of_forall h.final)
  exact got


variable {u : Transmitter O W Z ok pic} (s : Stage u T 1 q t.h)
local notation "ρ" => s.V.prodSnd U

lemma masks (api : GiftAPI)
    (hx : ∀ j, s.Hired (x j)) (hy : ∀ j, s.Hired (y j)) (hz : s.Hired z)
    {Q : ∀ j, Cut (dub ρ (b.v (y j).A))}
    (wear : ∀ j, (s.song (hy j)).Wears m (Q j))
    (small : ∀ j, Q j ≤ dub ρ (y j).job.cap) :
    ∀ᶠ i in (s.V.prod U).f, Passage b (fun j => (x j).A) (fun j => (y j).A) z.A (ρ i)
      (fun j => Q j i) (fun A => (W A).money.unit (ρ i)) (t.a (ρ i)) ε δ := by
  have gift := s.tune hx hy hz (h.request s.sound.budget_nonneg) api wear
  have pos (A) := (ρ).tendsto.eventually (W A).money.pos
  have left (j) : (s.song (hx j)).s.cap = ⊤ ∧
      (s.song (hx j)).s.base = layer (t.a ∘ (ρ)) _ :=
    ⟨funext (fun _ => congrFun (h.exact j).1 _), funext (fun _ => congrFun (h.exact j).2 _)⟩
  have got := Parcel.deliver gift h.thresh h.loss (fun j => pos (x j).A)
    (fun j => pos (y j).A) (pos z.A) (t.pulse.lim.comp (ρ).tendsto)
    h.shift.1 ((ρ).tendsto.eventually (t.years h.shift h.positive h.cost))
    ((ρ).tendsto.eventually h.bound) left small (.of_forall fun i => h.final (ρ i))
  exact got

end Trip
end OAI.NumberTheory.Langlands.LatticeModifications.Boiler
