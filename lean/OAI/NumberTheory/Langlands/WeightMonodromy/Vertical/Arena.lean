module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Coarse
public import OAI.NumberTheory.Langlands.WeightMonodromy.Vertical.Season
import OAI.NumberTheory.Langlands.Layout.Align

/-!
# Festival of layouts

Construct a scene from an incidence atlas and certified overlap costs. Keep
the high layouts exact: these are chosen first, independently of any edge,
subject only to support in the atlas vertices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Vertical

open Incidence Season

variable {G L K V W : Type} [Group G] [Group L] [Group K]
  [Finite L] [Fintype W]

/-- For any sample set, the places witnessing any failed edge can all be
charged within the same omitted-place bill (at fixed high request and low side). -/
def Charged (b : Board G V) (c : ℝ) (n : ℕ) (P : Route W L)
    (d : Deck G L K) (g : G) (s y : ℝ) (h : G) : Prop :=
  let Q := low d n g
  let U := high d n s y h
  ∀ S, ∃ t : Finset W, (∀ w ∈ t, w ∈ P.active) ∧
    (∑ w ∈ t, P.lowShare Q.toSide U.toSide w) ≤ c * b.missing S y c ∧
    ∀ {i j w}, P.Overlap Q U i j w → w ∉ t →
      b.Linked c n S y (g * d.t (d.tag i)) (h * d.t (d.tag j))

variable {C : Ac} [Abel C] {X : C}


structure Festival (b : Board G V) (k : ℕ) (c : ℝ) (n : ℕ)
    (P : Route W L) (d : Deck G L K) (s : V → ℝ) (ℓ : Length C ℝ) (a : Atlas L (Sb X)) where
  season : Season n
  vol : P.vol = 1
  length : ℓ X = 1
  nonempty : b.tests.Nonempty
  coarse i : b.congr k (d.t i) 1
  pair {v y} (hv : v ∈ b.tests) (hy : y ∈ window n) (g h) :
    let Q := low d n g
    let U := high d n (s v) y h
    P.Open Q U ∧
    a.CoarseSquare P ℓ.sb Q U (scale n).ε ∧
    Charged b c n P d g (s v) y h
  hi {v} (hv : v ∈ b.tests) (y h) : Split X (high d n (s v) y h).Vert
  hosted {v y} (hv : v ∈ b.tests) (hy : y ∈ window n) (h) :
    Hosted ℓ (a.high (high d n (s v) y h)) (hi hv y h).layout (scale n).ε

namespace Festival

variable {b : Board G V} {k : ℕ} {c : ℝ} {n : ℕ}
  {P : Route W L} {d : Deck G L K} {s : V → ℝ} {ℓ : Length C ℝ} {a : Atlas L (Sb X)}
  (F : Festival b k c n P d s ℓ a)

include F in
theorem lo_exists (g) : ∃ l, Hosted ℓ (a.low (low d n g)) l (scale n).ε :=
  (F.pair F.nonempty.choose_spec F.season.window_early g g).2.1.left.exists_hosted

def lo (g) := (F.lo_exists g).choose

theorem lo_hosted (g) : Hosted ℓ (a.low (low d n g)) (F.lo g) (scale n).ε :=
  (F.lo_exists g).choose_spec

open Classical in
def highSplit (v : V) (y : ℝ) (h : G) : Split X d.Tag :=
  if hv : v ∈ b.tests then (F.hi hv y h).map d.tag
  else (F.hi F.nonempty.choose_spec y h).map d.tag

theorem highSplit_eq {v} (hv : v ∈ b.tests) (y h) :
    F.highSplit v y h = (F.hi hv y h).map d.tag :=
  dite_eq_left hv

theorem high_align {v y h} (hv : v ∈ b.tests) (hy : y ∈ window n)
    {l} (hl : Hosted ℓ (a.high (high d n (s v) y h)) l (scale n).ε) :
    (l.map d.tag).Aligns ℓ (F.highSplit v y h).layout (δ n) := by
  rw [F.highSplit_eq hv]
  exact (((F.pair hv hy h h).2.1.right.aligned hl
    (F.hosted hv hy h)).mono F.season.fee).map d.tag

include F in
theorem bound : 14 * (scale n).ε ≤ err n := by
  linarith only [F.season.fee, F.season.err_lower, δ_pos n]

theorem claims {v y} (hv : v ∈ b.tests) (hy : y ∈ window n) (g h : G) :
    ∃ N : Layout X (d.Tag × d.Tag),
      N.defect ℓ ≤ err n ∧
      N.Refines ℓ ((F.lo g).map d.tag) Prod.fst (err n) ∧
      N.Refines ℓ (F.highSplit v y h).layout Prod.snd (err n) ∧
      ∀ S (t : Finset W),
        (∀ {i j w}, P.Overlap (low d n g) (high d n (s v) y h) i j w → w ∉ t →
          b.Linked c n S y (g * d.t (d.tag i)) (h * d.t (d.tag j))) →
        ℓ.sb (N.split.part {i | ¬ b.Linked c n S y (g * d.t i.1) (h * d.t i.2)})
          ≤ P.fee (low d n g) (high d n (s v) y h) t := by
  obtain ⟨ho, hs, -⟩ := F.pair hv hy g h
  obtain ⟨N, hj⟩ := hs.joint (F.lo_hosted g) (F.hosted hv hy h)
  have he : 112 * (scale n).ε ≤ err n := by
    linarith only [F.season.fee, F.season.err_lower, δ_pos n]
  refine ⟨N.map (Prod.map d.tag d.tag), hj.defect.trans F.bound,
    (hj.left.map d.tag).mono he, ?_, fun S t ht => ?_⟩
  · rw [F.highSplit_eq hv]
    exact (hj.right.map d.tag).mono he
  · exact Route.joint_fee hj ho (t := {p | ¬ b.Linked c n S y
      (g * d.t (d.tag p.1)) (h * d.t (d.tag p.2))}) (fun i j hne w hwo =>
        Classical.byContradiction fun hn => hne (ht hwo hn))

/-- Base scene; no vertical conditions yet. -/
def scene : Scene b k c n ℓ X where
  length := F.length
  I := d.Tag
  fin := Fintype.ofFinite _
  t := d.t
  coarse := F.coarse
  low g := (F.lo g).map d.tag
  high := F.highSplit
  low_defect g := (F.lo_hosted g).defect.trans F.bound
  edge {v y} hv hy g h := by
    obtain ⟨ho, _, hc⟩ := F.pair hv hy g h
    obtain ⟨N, hd, hl, hr, hf⟩ := F.claims hv hy g h
    refine ⟨N, hd, hl, hr, fun S ↦ ?_⟩
    obtain ⟨t, ht, hm, he⟩ := hc S
    refine ((hf S t he).trans (Route.fee_le ho ht)).trans ?_
    rw [F.vol, one_mul]
    have herr : 0 ≤ err n := Real.exp_nonneg _
    exact hm.trans (le_add_of_nonneg_left herr)

end Festival
end OAI.NumberTheory.Langlands.WeightMonodromy.Vertical

/-!
# Arena for vertical assembly

Route-only hypotheses to generate a scene; an incidence diagram for that route
will be supplied independently.
-/


namespace OAI.NumberTheory.Langlands.WeightMonodromy.Vertical

open Season Incidence

variable {G L K V J : Type} [Group G] [Group L] [Group K]

/-- A place suitable for the mesh at a given span, and a Frobenius shift by some
positive power giving the desired label. -/
def Local (P : Route J L) (d : Deck G L K) (s a : ℝ) (i : J) (σ : G) : Prop :=
  i ∈ P.active ∧ 1/2 ≤ P.logP i ∧
    ∃ φ : L, P.frob i = Equiv.mulLeft φ ∧ s = orderOf (d.base φ) * P.logP i ∧
      ∃ j : ℕ, 0 < j ∧ a = j * P.logP i ∧ d.lab σ = φ ^ j

/-- Set of places to measure, identified Frobenius shifts. -/
structure Ticket (P : Route J L) (d : Deck G L K) (s a : ℝ) where
  S : Finset J
  spare : J
  free : spare ∉ S
  σ : J → G
  size : Real.exp (-P.R) ≤ ∑ i ∈ S, P.n i
  active (i) (hi : i ∈ S) : Local P d s a i (σ i)


variable [Finite L]

/-- Purely arithmetic and numerical requirements for a vertical scene. -/
structure Arena (b : Board G V) (k : ℕ) (c : ℝ) (n : ℕ) (P : Route J L)
    (d : Deck G L K) (s : V → ℝ) (Reg : Finset L → Prop) : Prop where
  season : Season n
  eq_scale : P.toScale = scale n
  small : (Nat.card K : ℝ) ≤ n
  regular (g) : Reg (d.fiber g)
  tests : b.tests.Nonempty
  coarse i : b.congr k (d.t i) 1
  fine (g h) : d.lab g = d.lab h → b.congr n g h
  charge {v y} (hv : v ∈ b.tests) (hy : y ∈ window n) (g h) :
    Charged b c n P d g (s v) y h
  span {v} : v ∈ b.tests → Span n (s v)
  step {v} : v ∈ b.tests → b.logQ v ∈ Set.Icc 0 (early n / 2)
  single {v} (hv : v ∈ b.tests) (ψ) (hp : IsConj (b.frob v) ψ) :
    ∃ r : Ticket P d (s v) (b.logQ v), ∀ i, r.σ i = ψ
  multi {v} (hv : v ∈ b.tests) (ψ) (hp : IsConj (b.frob v) ψ) :
    ∃ r : Ticket P d (s v) (b.logQ v),
      (∀ i, IsConj ψ (r.σ i)) ∧ (∀ i, d.key (r.σ i) = d.key ψ) ∧
      (∀ i, b.congr (chunk n) (r.σ i) ψ) ∧
      P.d ≤ ∑ i ∈ r.S, P.n i

namespace Arena

variable {b : Board G V} {k : ℕ} {c : ℝ} {n : ℕ} {P : Route J L}
  {d : Deck G L K} {s : V → ℝ} {Reg : Finset L → Prop}
variable (h : Arena b k c n P d s Reg)
include h

theorem vol : P.vol = 1 := by rw [h.eq_scale]; exact Season.vol n

theorem low_fit (g : G) : P.Low (low d n g).toSide := by
  rw [h.eq_scale]
  exact h.season.fit_low d h.small g

theorem high_fit {v y} (hv : v ∈ b.tests) (hy : y ∈ window n) (g : G) :
    P.High (high d n (s v) y g).toSide := by
  let : Finite K := Finite.of_surjective _ d.onto
  rw [h.eq_scale]
  exact h.season.fit_high d h.small (h.span hv) hy g

theorem low_quality (g) : (low d n g).Quality P.R (1 / 16) := by
  rw [h.eq_scale]
  exact d.quality (by linarith [h.season.n_big, h.season.n_le']) h.season.R_one

theorem high_quality {v} (hv : v ∈ b.tests) (y g) :
    (high d n (s v) y g).Quality P.R (1 / 16) := by
  rw [h.eq_scale]
  refine d.quality (by linarith [h.season.n_big, h.season.n_le']) ?_
  linarith [(h.span hv).2, h.season.early_le, h.season.n_le']

theorem open_pair (hp : P.Good) {v y} (hv : v ∈ b.tests) (hy : y ∈ window n)
    (g g' : G) : P.Open (low d n g) (high d n (s v) y g') :=
  .of_fit hp (d.good zero_lt_one) (d.good (h.span hv).pos)
    (h.low_fit g) (h.high_fit hv hy g')

variable [Fintype J] {C : Ac} [Abel C] {X : C} {ℓ : Length C ℝ} {a : Atlas L (Sb X)}

theorem exists_festival (hp : P.Good) (ha : IncidenceLaw P ℓ.sb a Reg)
    (hl : ℓ X = 1)
    (hh : ∀ v ∈ b.tests, ∀ y g, ∃ T : Split X (high d n (s v) y g).Vert,
      Hosted ℓ (a.high (high d n (s v) y g)) T.layout (scale n).ε) :
    Nonempty (Festival b k c n P d s ℓ a) := by
  choose T hT using hh
  refine ⟨{
    season := h.season
    vol := h.vol
    length := hl
    nonempty := h.tests
    coarse := h.coarse
    pair := ?_
    hi := T _
    hosted hv _ g := hT _ hv _ g
  }⟩
  intro v y hv hy g g'
  refine ⟨h.open_pair hp hv hy g g', ?_, h.charge hv hy g g'⟩
  have hc := ha.coarse (Q := low d n g) (U := high d n (s v) y g') (h.low_fit g)
    (h.high_fit hv hy g') (h.regular g') (h.low_quality _) (h.high_quality hv _ _)
  rw [h.vol, mul_one, h.eq_scale] at hc
  exact hc

end Arena
end OAI.NumberTheory.Langlands.WeightMonodromy.Vertical
