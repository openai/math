module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Arena.Vertical
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.DD

/-!
# Input to abstract Jordan assembly

One-scale data on one window (a `Sail`). We call the two
classes of high sides critical and late.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Arena

open scoped Ac
open BiproData

variable {C : Ac} [Abel C]

/-- Offset parameters. -/
structure Pace where
  /-- Basic relative error unit. -/
  γ : ℝ
  nonneg : 0 ≤ γ
  le_one : γ ≤ 1
  /-- Number of copies. -/
  N : ℕ
  N_pos : 0 < N
  /-- Maximum shift. -/
  stride : ℕ
  stride_le : stride ≤ γ * N
  /-- Offset depth unit. -/
  u : ℝ
  /-- Depth margins, for gusts. -/
  margin : ℝ
  /-- Acceptable layer depth, for gusts. -/
  fine : Set ℝ
  /-- Through depth allowed for copying slot arrays. -/
  thick : Set ℝ
  /-- Likewise, for late sides. -/
  thin : Set ℝ

/-- Away from end margins; layer J acceptable for critical copying. -/
structure Interior (p : Pace) (I J : Zone) : Prop where
  sub : J.Sub I
  room : J.hi + p.margin ≤ I.hi
  fine : J.size ∈ p.fine

variable [Measured C]

/-- Slice splitting with offsets on some of the slices. -/
structure Wind (p : Pace) (X : Win C) where
  Idx : Type
  [finiteIdx : Fintype Idx]
  active : Set Idx
  jump : Idx → ℕ
  jump_le (i) : jump i ≤ p.stride
  split (I : Zone) : Split (I.atW X) Idx
  cut {I J : Zone} (h : J.Sub I) : (I.cut J X).Blockwise (split I) (split J)
  enough (I : Zone) :
    len C (I.atW X) - (len C).sb ((split I).part active) ≤ p.γ * len C (I.atW X)

attribute [instance] Wind.finiteIdx

variable {p : Pace} {X : Win C}

namespace Wind

variable (W : Wind p X)

def Still : Prop := W.active = Set.univ ∧ ∀ i, W.jump i = 0

def offset (i : W.Idx) : ℝ := W.jump i * p.u

open Classical in
/-- Staircase outer approximation to a tilt. -/
def slack (I : Zone) (d : ℝ) : Sb (I.atW X) :=
  (W.split I).mix fun i => if i ∈ W.active then I.through X (d + W.offset i) else ⊤

/-- Low layouts nearly carve the slices, with total charge small. -/
def Trim {κ : Type} (I : Zone) (L : Layout (I.atW X) κ) : Prop :=
  ∃ A : W.Idx → Sb L.obj, (∀ i, L.split.Stable (A i)) ∧
    (∑ i, (L.defect (len C) + (len C).sbDist (L.pack.push (A i)) ((W.split I).block i)))
      ≤ p.γ * len C (I.atW X)

end Wind

/-- Single-lane input. -/
structure Sail (b : Board) (p : Pace) (full : Zone) (tiny : ℝ) (X : Win C) where
  rate : ℝ
  law : Win.Law X rate
  start : Scene (len C) (full.atW X) b (p.γ * len C (full.atW X))
  slot (I : Zone) (h) : b.H h → Sb (I.atW X)
  slot_start (h v) : slot full h v ≤ (start.high h).image v
  slot_cut {I J : Zone} (s : J.Sub I) (h v) :
    slot J h v ≤ (I.cut J X).push (slot I h v)
  slot_spans (I : Zone) (h) (ok : I.size ∈ p.thick ∨ b.Late h ∧ I.size ∈ p.thin) :
    (len C).Spans (slot I h) (p.γ * len C (I.atW X))
  orbit (I : Zone) (h) : b.Late h → Split (I.atW X) (b.O h)
  orbit_slot (I h) (l : b.Late h) (v) :
    slot I h v ≤ (orbit I h l).block (b.orb h v)
  orbit_cut {I J : Zone} (s : J.Sub I) (h) (l : b.Late h) (o) :
    (orbit J h l).block o ≤ (I.cut J X).push ((orbit I h l).block o)
  orbit_match (I : Zone) (h h') (l : b.Late h) (l' : b.Late h') (f)
      (m : b.Match h h' f) (t : I.size ≤ tiny) :
    (len C).Spans (fun o => (orbit I h l).block o ⊓ (orbit I h' l').block (f o))
      (p.γ * len C (I.atW X))
  wind (h : b.High) : Wind p X
  trim (h l) : (wind h).Trim full (start.low l)
  calm (h) : b.Late h → (wind h).Still
  same (h h') (ch : ¬ b.Late h) (ch' : ¬ b.Late h') (f) (m : b.Match h h' f) :
    wind h = wind h'
  /-- Gust generators for copying through one interior layer. -/
  gust (I J : Zone) (h) : b.H h → Sb (I.atW X)
  gust_le {I J} (s : Interior p I J) (h) (ch : ¬ b.Late h) (v) :
    gust I J h v ≤ slot I h v ⊓ (wind h).slack I J.hi
  /-- These generators jointly span almost enough modulo the preceding staircase. -/
  cover {I J} (s : Interior p I J) (h) (ch : ¬ b.Late h) (T : Sb (I.atW X))
      (old : (wind h).slack I J.lo ≤ T) (all_gen : ∀ v, gust I J h v ≤ T)
      (i) (a : i ∈ (wind h).active) :
    ((wind h).split I).block i ⊓ (I.through X (J.hi + (wind h).offset i - p.γ * J.size)) ≤ T
  /-- On matches, each generator is spanned by corresponding ones on the other side. -/
  gust_match {I J} (s : Interior p I J) (h h') (ch : ¬ b.Late h) (ch' : ¬ b.Late h')
      (f) (m : b.Match h h' f) (v) (T : Sb (I.atW X)) (old : (wind h).slack I J.lo ≤ T)
      (gen : ∀ v', b.orb h' v' = f (b.orb h v) → gust I J h' v' ≤ T) :
    gust I J h v ≤ T

/-- Depth schedules with small exceptional ends. -/
structure Tide (p : Pace) (I : Zone) (n : ℕ) where
  grid : Fin p.N → Grid I n
  rim : Finset (Fin (n + 1))
  loss (j) : ∑ i ∈ rim, ((grid j).layer i).size ≤ p.γ * I.size
  thin (j i) : ((grid j).layer i).size ∈ p.thin
  good (j i) (m : i ∉ rim) : Interior p I ((grid j).layer i)
  translate (j j' : Fin p.N) (i) (m : i ∉ rim) (a : ℕ) (e : j.val + a = j'.val) :
    ((grid j).layer i).lo + a * p.u = ((grid j').layer i).lo ∧
      ((grid j).layer i).hi + a * p.u = ((grid j').layer i).hi

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Arena

/-!
## Two-scale Jordan assembly interface

Input: one large window; strip windows and their comparison; sail structure
on each at respective scales; timetables.

-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Arena

open scoped Ac
open BiproData

/-- Grid availability for the two offset moves. -/
def Timetable (p q : Pace) (full : Zone) : Prop :=
  ∃ (n m : ℕ) (t : Tide p full n),
    ∀ j i, (((t.grid j).layer i).size ∈ q.thick) ∧ Nonempty (Tide q ((t.grid j).layer i) m)

structure Fleet (C : Ac) [Abel C] [Measured C] {s b : Board} (link : Link s b) where
  full : Zone
  tiny : ℝ
  tiny_pos : 0 < tiny
  p : Pace
  q : Pace
  order : q.γ ≤ p.γ
  time : Timetable p q full
  X : Win C
  big : Sail b q full tiny X
  mass_pos : 0 < len C (full.atW X)
  Strip : Type
  [finite : Fintype Strip]
  [linear : LinearOrder Strip]
  Y : Strip → Win C
  small (i) : Sail s p full tiny (Y i)
  strips (I : Zone) : On (fun i => I.atW (Y i)) (I.atW X)
  natural {I J : Zone} (sub : J.Sub I) (i) :
    (I.cut J (Y i)).Maps (I.cut J X) ((strips I).incl i) ((strips J).incl i)
  low (l l') (f) (m : link.MatchLow l l' f) :
    (len C).Spans (fun v => (big.start.low l).image v ⊓
      (strips full).collect (fun i => ((small i).start.low l').image (f v)))
      (2 * p.γ * len C (full.atW X))
  cross (I : Zone) (t : I.size ≤ tiny) (h h') (l : b.Late h) (l' : s.Late h')
      (f) (m : link.MatchLate h h' f) (i) :
    (len C).Spans (fun o =>
      ((strips I).proj i).push
        ((big.orbit I h l).block o ⊓ (strips I).split.part (Set.Iic i)) ⊓
        ((small i).orbit I h' l').block (f o))
      (p.γ * len C (I.atW (Y i)))

attribute [instance] Fleet.finite Fleet.linear

/-- Abstract Jordan theorem. -/
def Assembly : Prop :=
  ∀ (C : Ac.{0}) [Abel C] [Measured C] (s b : Board) (link : Link s b)
    (F : Fleet C link) (ε η : ℝ), 1000 * F.p.γ ≤ ε → 1000 * F.q.γ ≤ η →
    ∃ M : ℝ, 0 < M ∧ ∀ ℓ : Length C ℝ, (∀ U, ℓ U = M⁻¹ * len C U) →
      Nonempty (DD ℓ link ε η)

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Arena
