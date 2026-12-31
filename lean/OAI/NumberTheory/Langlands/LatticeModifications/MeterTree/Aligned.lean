module

public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Link

/-!
# Positioning all ladders

Use the root through-links to change seed by common left action per lane. This preserves
all links while giving a fixed envelope on the root columns.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MeterTree

open Fr Rates Matrix _root_.OAI.NumberTheory.Langlands.Witt Real

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  {T : MeterTree} {D L : ℕ} {m : ℤ} {F : T.Tariff}

local notation "V" => ι → FrameC p
local notation "A" => AinfC p

lemma Trajectory.left {b : ℕ} {r : Tape b ℕ} {f : Tape b ℝ} {Y : ℕ → Fr p ι}
    (h : Trajectory D L m r f Y) (g : Fr p ι) : Trajectory D L m r f (fun n => g * Y n) := by
  intro hl
  obtain ⟨n, w, e, z, h⟩ := h hl
  exact ⟨n, w, e, z, fun k hk => by simp only [h k hk, mul_assoc]⟩

variable (T p ι) in
/-- Prepared sector. Frames X (columns after caning), U (uppers), z tighter.
Padding evaluated on *actual* sector.
-/
structure Cast where
  X : T.Row → Fr p ι
  U : T.Row → Fr p ι
  z : Fr p ι
  a : T.Pool → ℚ
  g : T.Dial
  res : Reserve
  D : ℕ
  L : ℕ
  u : ℝ
  m : ℤ
  K : ℤ
  F : T.Tariff

namespace Cast

variable (c : Cast p ι T)

def d (q : T.Pool) := (c.g.2 q + need c.res q) * exp (-c.u)
def w (q : T.Pool) := need c.res q * exp (-c.u)
def ph := phase p c.D c.m
def coil := T.loom p c.a

structure Padded : Prop where
  fit : Fits c.g c.res c.L
  peak : ∀ q, T.level q ≤ c.L → c.w q ≤ c.w none
  upper (i) : columnsOf (c.X i) ≤ columnsOf (c.U i)
  tighter (q l) (hi : T.level q ≤ c.L) : SubAt (c.d q) (c.X (q, l)) c.z
  room (i) : FitsIn (-c.K) (columnsOf c.z) (columnsOf (c.U i))
  large : 2 + (T.b:ℤ) * T.N ≤ c.K
  scalar (hp : T.pair = true) (q) : ∃ k : ℤ, c.a q = (p:ℚ)^k ∧ 1+k ≤ c.K
  emap (e : T.Edge) :
    (columnsOf (c.U e.src)).map (c.coil.ins e • LinearMap.id) ≤ columnsOf (c.U e.dst)
  nmap (hp : T.pair = true) (q) :
    (columnsOf (c.U (q, T.left))).map (c.a q • LinearMap.id) ≤
      columnsOf (c.U (q, T.right hp))
  normal (hp : T.pair = true) (q) (hq : T.level q ≤ c.L) :
    need c.res q + exp c.u * (c.ph (T.level q) * c.F.normalLoss) ≤ c.g.2 q
  price (e : T.Edge) (he : e.path.length < c.L) :
    exp c.u * (c.ph e.path.length * c.F.loss e.lane e.path e.slot) ≤ c.res.defect e.path.length

structure Links (Y : T.Lane → ℕ → Fr p ι) : Prop where
  unary : T.pair = false → c.F.normal = 0 ∧ c.F.normalLoss = 0
  lane (l) : Trajectory c.D c.L c.m (c.F.read l) (c.F.loss l) (Y l)
  single (hp : T.pair = false) (q) (hq : T.level q ≤ c.L) :
    Like (c.w q) (c.X (q, T.left)) (Y T.left (T.level q))
  paired (hp : T.pair = true) (q) (hq : T.level q ≤ c.L) :
    Link (c.d q) (c.w q) (c.a q) (c.X (q, T.left)) (c.X (q, T.right hp))
      (Y T.left (T.level q)) (Y (T.right hp) (T.level q))
      c.F.normal (c.ph (T.level q) * c.F.normalLoss)

structure Aligned (Y : T.Lane → ℕ → Fr p ι) : Prop extends c.Padded, c.Links Y where
  bound (l) : FitsIn 1 (columnsOf (Y l 0)) (columnsOf c.z)

namespace Padded

variable {c} (h : c.Padded) {Y : T.Lane → ℕ → Fr p ι}
include h

lemma le (q) : c.w q ≤ c.d q :=
  mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (h.fit.normal q).1) (exp_pos _).le

lemma pos (q) (hq : T.level q ≤ c.L) : 0 < c.w q :=
  mul_pos (h.fit.need_pos q hq) (exp_pos _)

/-- At the root, all output columns fit to root precision. -/
lemma at_root (hy : c.Links Y) (l : T.Lane) :
    ∃ z, SubAt (c.w none) (Y l 0) z ∧ FitsIn 1 (columnsOf z) (columnsOf c.z) := by
  have hl := h.le none
  have hh : T.level none ≤ c.L := Nat.zero_le _
  have up (l) := h.tighter none l hh
  cases hp : T.pair
  · rw [lane_eq hp l]
    exact ⟨_, (hy.single hp none hh).2.trans ((up _).mono hl), FitsIn.refl.mono zero_le_one⟩
  obtain ⟨h1, h2⟩ := (hy.paired hp none hh).upper (up _) (up _)
    ((h.pos none hh).trans_le hl) hl
  rcases lane_cases l with rfl|⟨_, rfl⟩
  · exact ⟨_, h1, FitsIn.refl.mono zero_le_one⟩
  · exact h2

lemma align (hy : c.Links Y) : ∃ Y', c.Aligned Y' := by
  have (l : T.Lane) : ∃ g : Fr p ι, (∀ x, Like (c.w none) (g * x) x) ∧
      FitsIn 1 (columnsOf (g * Y l 0)) (columnsOf c.z) := by
    obtain ⟨_, h1, h2⟩ := h.at_root hy l
    obtain ⟨g, hg, hl⟩ := lift_columns h1 (h.pos none (Nat.zero_le _))
    exact ⟨g, hl, fun _ hx => h2 _ (hg hx)⟩
  choose g like bound using this
  refine ⟨fun l n => g l * Y l n, h, ⟨hy.unary, fun l => (hy.lane l).left _, ?_, ?_⟩, bound⟩
  · exact fun hp q hq => (hy.single hp q hq).trans (((like _ _).mono (h.peak q hq)).symm)
  · exact fun hp q hq => (hy.paired hp q hq).congr (.refl _) (.refl _)
      ((like _ _).mono (h.peak q hq)) ((like _ _).mono (h.peak q hq))

