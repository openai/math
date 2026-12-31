module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Salary
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Ceiling
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Reel.Knit

/-!
# Deposits

The economic input for a unary teller:
a yearly salary plus a chosen system of shifts.
A deposit chooses its own awarded buttons; every awarded
step must be backed by an annual license.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open PIT Pillar Supply Wall

variable {I : Type} {M : Machine I} {R : Roster} {S : Wall.Shape R}
    {s : Station I} {v : Viewer M} {Q : Counter S s.F}

namespace Bakery.Salary

open Teller

variable (a : Salary s v Q)

@[instance_reducible] def award : Award M Q.Yaw where
  wins x b _ w := a.q.License w a.orchard.native 0 (a.q.ink x) (a.fee b)

end Bakery.Salary

namespace Teller

open Bakery

/-- Salary plus chosen shifts and awards. -/
structure Deposit (s : Station I) (v : Viewer M) (Q : Counter S s.F) extends Salary s v Q where
  sun : ℝ → Sun M
  award : Award M Q.Yaw := toSalary.award

namespace Deposit

variable (D : Deposit s v Q)

/-- Year-local program backing all live rays. -/
def Capital (r : Reel M Q.Yaw) :=
  ∀ x b, Q.ledger.live x b → r.Reliable D.award s x b ∧ r.Knits s x b

/-- Main criterion at annual scale. -/
structure Posted : Prop extends D.Valid where
  licensed {x a Y} (w : Button M Y) : Q.ledger.live x a → Stack s x Y →
    D.award.wins x a w → D.toSalary.award.wins x a w
  shift (t) : 0 < t → Shift D.q 0 (D.sun t) t
  capital : ∃ r, D.Capital r
  high (x) : s.F.White x → OrdLE s x ⊤ (D.office.duo.hi 0)
  low (x) : s.F.White x → OrdLE s x (D.office.duo.lo 0) (Plate.push ⊤ v.lamp.τ)

/-- A preferred large shift multiplier. -/
def large : ℕ := (exists_nat_gt (D.q.W / D.price.depth)).choose

open scoped NNRat

@[instance_reducible] def teller : Teller M Q.Yaw where
  schedule := D.award.schedule s Q.ledger D.orchard.dim
  emits b sun kill :=
    ∃ r : ℚ≥0, 0 < r ∧ (Q.costs.scalar.val = 0 → r = D.large) ∧
      b = (r • Q.costs.scalar).val ∧ sun = D.sun ((r : ℝ) * D.price.depth) ∧
      (kill = true → D.q.W ≤ (r : ℝ) * D.price.depth)

@[instance_reducible] def edict (w : Wharf M) {Q : Counter S w.st.F}
    (D : Deposit w.st v Q) : Edict M Q.Yaw Q.ι :=
  D.teller.edict w Q D.office

variable {D}

theorem emits_unique {b c c' k k'}
    (h : D.teller.emits b c k) (g : D.teller.emits b c' k') : c = c' := by
  obtain ⟨r,_,r0,rfl,rfl,_⟩ := h
  obtain ⟨t,_,t0,e,rfl,_⟩ := g
  have : r = t := by
    by_cases z : Q.costs.scalar.val = 0
    · exact (r0 z).trans (t0 z).symm
    apply NNRat.coe_inj.mp
    apply smul_left_injective ℚ z
    exact (NNRat.cast_smul_eq_nnqsmul ℚ r _).trans <| e.trans (NNRat.cast_smul_eq_nnqsmul ℚ t _).symm
  rw [this]


variable (h : D.Posted)
include h

namespace Posted

lemma large_enough : D.q.W < (D.large : ℝ) * D.price.depth :=
  (div_lt_iff₀ h.tiler.pos).mp (exists_nat_gt _).choose_spec

lemma large_pos : 0 < D.large :=
  Nat.cast_pos (α := ℝ) |>.mp <|
    pos_of_mul_pos_left (lt_trans h.ready.window h.large_enough) h.tiler.pos.le

lemma kill (k) : ∃ sun,
    D.teller.emits (((D.large : ℚ≥0) • Q.costs.scalar).val) sun k :=
  ⟨_, D.large, Nat.cast_pos.mpr h.large_pos, fun _ => rfl,
    rfl, rfl, fun _ => by simpa using h.large_enough.le⟩

lemma emits (r : ℚ≥0) (p : 0 < r) :
    ∃ sun, D.teller.emits (r • Q.costs.scalar).val sun false := by
  by_cases z : Q.costs.scalar.val = 0
  · simpa [z] using h.kill false
  exact ⟨_, r, p, (z · |>.elim), rfl, rfl, by simp⟩

end Posted
end Deposit

namespace Reel

open Filter

variable {D : Type} [AddCommGroup D] [Module ℚ D]
  {r r' : Reel M D} {c : Award M D} {x : Qty} {a : D}

/-- Reliability passes to a smaller menu. -/
theorem Reliable.mono (h : r.Reliable c s x a)
    (g : ∀ᶠ i in s.U.f, ∀ t : ℚ, 0 < t → ∀ A ⊆ (s.K i).tokens, ∀ w,
      r'.leaf (t • x) (t • a) i A w → r.leaf (t • x) (t • a) i A w) :
    r'.Reliable c s x a := by
  intro t ht Y hy w hw
  apply h t ht hy w
  filter_upwards [hw,g,hy.reserve.valid] with i hi gi vi
  obtain ⟨n,y⟩ := hi
  refine ⟨n, Book.Twisted.mono_on y ?_⟩
  intro A s
  rw [smul_smul, smul_smul]
  exact gi _ (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Book.Twisted.pos y))) ht) A (s.trans vi)

end Reel
end Teller
end OAI.NumberTheory.Langlands.LatticeModifications

/-!
# Paying in parallel

Select finitely many priced motions, using a common battery throughout.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller

open PIT Pillar Supply Filter Mirror Wall

variable {I : Type} {M : Machine I} {s : Station I}

namespace Deposit

variable {R : Roster} {S : Wall.Shape R} {v : Viewer M} {Q : Counter S s.F}
  {D : Deposit s v Q}

set_option backward.isDefEq.respectTransparency.types false in
theorem Posted.button (h : D.Posted) {x a} (l : Q.ledger.live x a)
    {Y} (y : Stack s x Y) :
    ∃ w : Button M Y, RankOne M s.U (fun i => (w i).carrier) ∧ D.award.wins x a w := by
  classical
  obtain ⟨r,h⟩ := h.capital
  obtain ⟨hr,k⟩ := h _ _ l
  have z : ∀ᶠ i in s.U.f, ∃ w, r.leaf x a i (Y i) w := by
    simpa using k 1 zero_lt_one ((one_smul ℚ x).symm ▸ y)
  let w : Button M Y := fun i => if h : ∃ w, r.leaf x a i (Y i) w
    then h.choose else ⟨0,0⟩
  have leaf : ∀ᶠ i in s.U.f, r.leaf x a i (Y i) (w i) :=
    z.mono (fun _ h => by simp only [w, dite_eq_left h]; exact h.choose_spec)
  refine ⟨w,leaf.mono (fun _ l => l.2.2.1),?_⟩
  have := hr _ one_pos (Y := Y)
  rw [one_smul, one_smul] at this
  exact this y w (leaf.mono fun _ l => ⟨1, by constructor; simpa using l⟩)


variable [BoardKit] {J : Type} [Finite J] {n : J → ℕ}
  {Y : ∀ j, Fin (n j) → I → Tokens}

theorem gather (s : Station I) (w : ∀ j k, Button M (Y j k))
    (h : ∀ j k, RankOne M s.U (fun i => (w j k i).carrier)) :
    ∃ E, RankOne M s.U E ∧ ∀ j, ∃ f : ∀ k, StepOp (Y j k) E, Plays s f (w j) := by
  let b := fun i (u : (j : J) × Fin (n j)) => w u.1 u.2 i
  let c := fun i => Mixer.make (b i)
  have g : ∀ᶠ i in s.U.f, (c i).Runs (M.bench i).rank (b i) := by
    filter_upwards [eventually_all.mpr (fun j => eventually_all.mpr (fun k => h j k))] with i hi
    exact BoardKit.make_runs
      ⟨(M.bench i).rank_nonneg,
        fun e => ((M.bench i).iso_iff ..).mp ⟨(M.bench i).F.iso e⟩,
        (M.bench i).rank_bip, (M.bench i).rank_tensor⟩
      (M.bench i).rank_unit (fun _ => hi _ _)
  refine ⟨fun i => (c i).C, g.mono (fun _ h => h.one), fun j =>
    ⟨fun k i => (c i).send ⟨j,k⟩, g.mono (fun i h =>
      ⟨h.one, fun k => h.single ⟨j,k⟩, fun k => ?_⟩)⟩⟩
  obtain ⟨_,e,f,p⟩ := h.split ⟨j,k⟩
  exact ⟨_,e,f,fun k ne => p ⟨j,k⟩ (by simpa using ne)⟩

theorem Posted.pick (h : D.Posted) {x : J → Qty} {a : J → Q.Yaw}
    (l : ∀ j, Q.ledger.live (x j) (a j)) (dim : ∀ j, D.orchard.dim < n j)
    (y : ∀ j k, Stack s (x j) (Y j k)) :
    ∃ E, RankOne M s.U E ∧
      ∀ j, ∃ f : ∀ k, StepOp (Y j k) E,
        D.teller.schedule.admits ⟨x j, fun _ => x j, a j⟩ f := by
  choose w r g using (fun j k => h.button (l j) (y j k))
  obtain ⟨E,hE,p⟩ := gather s w r
  refine ⟨E,hE,fun j => ?_⟩
  obtain ⟨f,hf⟩ := p j
  exact ⟨f,dim j,rfl,l j,y j,w j,hf,g j⟩

end Deposit
end OAI.NumberTheory.Langlands.LatticeModifications.Teller

/-!
# Bright axes at ample yaw fees
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit

open PIT Supply Filter Wall

variable {I : Type} {M : Machine I} {R : Roster} {S : Wall.Shape R}
    {s : Station I} {v : Viewer M} {Q : Counter S s.F}
    {D : Deposit s v Q}

namespace Posted

lemma ledger (h : D.Posted) : Q.ledger.Valid :=
  h.healthy.valid_ledger h.one

variable (h : D.Posted) {x : Qty} {a : Q.Yaw}
    (l : Q.ledger.live x a)
    {r : Reel M Q.Yaw}
    (b : r.Reliable D.award s x a)
    {m : ℕ} (dim : D.orchard.dim ≤ m)

include h l

theorem axis (r : Reel M Q.Yaw) (m) :
    (r.forge m x a).Axis s (rate x a) :=
  ⟨h.ledger.live_nonneg l, h.ledger.live_supports l,
    one_smul _ _, funext fun _ => one_smul _ _⟩

variable {E : I → Tokens} {k : I → ℕ}
    (g : Tendsto k s.U.f atTop) {t : ℚ} (ht : 0 < t)

include b dim g ht

theorem admits
    {Y : Fin (m+1) → I → Tokens} {P : Battery M}
    (f : ∀ j, StepOp (Y j) P)
    (hp : Schedule.SetUp s (rate x a t) Y P)
    (run : (r.forge m x a).Runs s E k (fun _ => ()) t f) :
    D.teller.schedule.admits (rate x a t) f := by
  obtain ⟨-,exactYear,live,stack,plays⟩ := b.admits h.ledger l g ht hp run
  exact ⟨Nat.lt_succ_of_le dim,exactYear,live,stack,plays⟩

theorem scheduled {q} (sli : (r.forge m x a).Slice s E k (rate x a) t q) :
    D.teller.schedule.Scheduled s (rate x a t) q := by
  obtain ⟨Y,rad,prep,go⟩ := sli
  obtain ⟨f,e,-,run⟩ := go (fun _ => ())
  refine ⟨Y,rad,prep,f,?_,h.admits l b dim g ht f prep run⟩
  filter_upwards [e] with i ei
  intro u v step
  obtain ⟨he,t⟩ := ei u v step
  exact ⟨he,fun k => t k rfl⟩

end Posted

namespace Posted

variable {w : Wharf M} {Q : Counter S w.st.F} {D : Deposit w.st v Q}
    (h : D.Posted) {x : Qty} {a : Q.Yaw} (l : Q.ledger.live x a)
    {m : ℕ}

include h l

theorem bright {r : Reel M Q.Yaw}
    (b : r.Reliable D.award w.st x a) (dim : D.orchard.dim ≤ m) :
    (r.forge m x a).Bright (rate x a) (D.edict w) := by
  refine ⟨h.axis l _ _,?_⟩
  intro E _ k g t ht q sli
  apply (motion_iff ..).mpr
  exact .inr (.inl ⟨q,h.scheduled l b dim g ht sli,Eventually.of_forall fun _ => rfl⟩)

theorem torch (ci : w.st.U.CI) (any : w.guard = Guard.any M)
    (dim : D.orchard.dim ≤ m) :
    ∃ p : Forge M, p.n = m ∧ p.Early w.st ∧ p.Stocks w.st w.guard ∧
      p.Bright (rate x a) (D.edict w) := by
  obtain ⟨r,u⟩ := h.capital
  obtain ⟨b,k⟩ := u _ _ l
  exact ⟨r.forge m x a,rfl,(fun _ e => by cases e), any ▸ k.stocks _, h.bright l b dim⟩

omit l in
theorem credit (ci : w.st.U.CI) (any : w.guard = Guard.any M) :
    D.teller.Credit w D.orchard.dim Q := by
  obtain ⟨_,u⟩ := h.capital
  intro x a l
  obtain ⟨b,k⟩ := u _ _ l
  exact ⟨_,b.funds h.ledger l rfl (any ▸ k.stocks _)⟩

end Posted
end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
