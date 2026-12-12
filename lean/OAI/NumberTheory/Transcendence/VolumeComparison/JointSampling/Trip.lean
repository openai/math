module

public import OAI.NumberTheory.Transcendence.VolumeComparison.JointSampling.Route
public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.OperandPairs
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.WireProducts
public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Rename


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.JointSampling

open Filter PeriodBounds EmbeddingLaw Puiseux OAI.NumberTheory.Transcendence.Schanuel.Presentation
open scoped OAI.Analysis.Harmonic

variable {p : ℕ} [Fact p.Prime] {Req : Type}
variable {d : Day p Req} {X Y : Reg ℕ}
variable {n b N M : ℕ}

abbrev Day.crew (d : Day p Req) (n : ℕ) : ℝ → Reg ℕ → Prop :=
  Crew tick atTop d.k (d.R n)

theorem crew_iff {k M : ℝ} (hk : 1 ≤ k) (l : Filter ℕ) :
    Crew tick l k (signal k n) M X ↔
      ∀ᶠ b in l, Real.log (Fintype.card (X b)) ≤ M * 2^n * b.succ * Real.log k := by
  have hk' := zero_lt_one.trans_le hk
  have h : (signal k n / k)^2 = 2^n * Real.log k := by
    rw [div_pow, signal_sq hk, div_eq_iff (pow_ne_zero _ hk'.ne')]
    ring
  refine eventually_congr (.of_forall fun b ↦ ?_)
  rw [tick_sq, h, inv_mul_le_iff₀ (by positivity)]
  rw [show (b.succ : ℝ) * (M * (2^n * Real.log k)) = M * 2^n * b.succ * Real.log k by ring]

namespace Chart

variable (c : Chart d)

abbrev ren : Puiseux c.I c.K →+* Puiseux c.J c.K := Puiseux.rename c.φ

/-- Arithmetic operand. -/
abbrev Word (X : Reg ℕ) :=
  Operand (Fleet c.I c.K) (Fleet c.J c.K) X

/-- Chart-global requirements through cloud (including expenses). -/
structure SetUp (l : Lane) (n N : ℕ) (ε : ℝ) : Prop where
  radix : c.L.Prime
  ne : c.L ≠ p
  card : Fintype.card c.J ≤ N
  cheap : ∀ᶠ b in atTop, c.Cheap l n b N ε

/-- Managing a single primitive gate pre-final. -/
def FundsSeed (X : Reg ℕ) (A : Fleet c.I c.K X) : Prop :=
  ∀ᶠ b in atTop,
    (c.seed b).ProfileBounds (A b) ∧
      (c.full b).ProfileBounds (Matrix.GeneralLinearGroup.map c.ren (A b))

def FundsFinal (X : Reg ℕ) (A : Fleet c.J c.K X) : Prop :=
  ∀ᶠ b in atTop, (c.full b).ProfileBounds (A b)

/-- Bounds for an operand (in addition to SetUp). -/
structure Suit (n N : ℕ) (x : c.Word X) : Prop where
  crew : d.crew n N X
  depth : x.depth ≤ N
  tepid : x.Tepid atTop c.L (N * d.k)
  seed : x.seed.All c.FundsSeed
  finalGate : x.finalGate.All c.FundsFinal

variable {c} {x : c.Word X} {y : c.Word Y}
variable {l : Lane} {ε η : ℝ}

lemma SetUp.mono (h : c.SetUp l n N ε) (le : N ≤ M) (w : ε ≤ η) : c.SetUp l n M η :=
  { h with
    card := h.card.trans le
    cheap := h.cheap.mono fun _ hb ↦ hb.mono (by exact_mod_cast le) w }

lemma Suit.mono (h : c.Suit n N x) (le : N ≤ M) : c.Suit n M x :=
  { h with
    crew := h.crew.mono (by exact_mod_cast le)
    depth := h.depth.trans le
    tepid := Seed.Tepid.mono h.tepid
      (mul_le_mul_of_nonneg_right (by exact_mod_cast le) d.k_pos.le) }

lemma Suit.perm (h : c.Suit n N x) (e : ∀ b, X b ≃ Y b) :
    c.Suit n (N+1) (x.perm e) :=
  let h' := h.mono (Nat.le_succ N)
  { crew := h'.crew.perm e
    depth := by simpa only [Operand.depth_perm, add_le_add_iff_right] using h.depth
    tepid := h'.tepid
    seed := h.seed
    finalGate := h.finalGate }

lemma Suit.tensor (hx : c.Suit n N x) (hy : c.Suit n M y) :
    c.Suit n (N+M+1) (x.tensor y) where
  crew := (hx.crew.prod hy.crew).mono (by push_cast; exact le_add_of_nonneg_right zero_le_one)
  depth := by
    rw [Operand.depth_tensor]
    exact Nat.add_le_add_right (max_le
      (hx.depth.trans (Nat.le_add_right ..))
      (hy.depth.trans (Nat.le_add_left ..))) _
  tepid := ⟨(hx.mono (M := N+M+1) (by omega)).tepid, (hy.mono (M := N+M+1) (by omega)).tepid⟩
  seed := ⟨hx.seed, hy.seed⟩
  finalGate := ⟨hx.finalGate, hy.finalGate⟩

end Chart

/-- Local prescription through indices b at one choice of candidate (or independent). -/
structure Cell (d : Day p Req) extends Chart d where
  race : Race I J K

structure Cell.SetUp (c : Cell d) (l : Lane) (n N : ℕ) (ε : ℝ) : Prop where
  setup : c.toChart.SetUp l n N ε
  lhs : c.Suit n N c.race.lhs
  rhs : c.Suit n N c.race.rhs

variable {ε η : ℝ}

lemma Cell.SetUp.mono {c : Cell d} {l : Lane} (h : c.SetUp l n N ε)
    (le : N ≤ M) (w : ε ≤ η) : c.SetUp l n M η :=
  ⟨h.setup.mono le w, h.lhs.mono le, h.rhs.mono le⟩

/-- Both raw coefficient budgets cover both directions on all primitive
gates that apply. -/
def Cell.Funded (c : Cell d) (b : ℕ) : Prop :=
  c.race.FundsSeed b (c.seed b) ∧ c.race.ProfileBounds c.ren b (c.full b)

namespace Cell.SetUp

variable {l : Lane} {c : Cell d} (h : c.SetUp l n N ε)
include h

lemma side (u) : c.Suit n N (c.race.side u) := by
  cases u
  · exact h.lhs
  · exact h.rhs

lemma funded : ∀ᶠ b in atTop, c.Funded b := by
  simp only [Cell.Funded, Race.FundsSeed, Race.ProfileBounds, Race.FundsFinal,
    eventually_and, Race.eventually_allSeed, Race.eventually_allFinal]
  refine ⟨fun u ↦ (h.side u).seed.imp ?_, fun u ↦ (h.side u).seed.imp ?_, fun u ↦ (h.side u).finalGate⟩
  · exact fun _ _ ha ↦ Filter.Eventually.mono ha fun _ t ↦ t.1
  · exact fun _ _ ha ↦ Filter.Eventually.mono ha fun _ t ↦ t.2

lemma depth : c.race.depth ≤ N :=
  max_le h.lhs.depth h.rhs.depth

lemma tepid : c.race.Tepid atTop c.L (N * d.k) := fun u ↦ (h.side u).tepid

end Cell.SetUp

/-- Day and n. Heads of lists may contain conditional prescriptions:
`active` specifies where the test is requested (ex ante, possibly at no candidates).
Second lane: same test across (active) candidates. -/
structure Itinerary (d : Day p Req) where
  lane : Lane
  req : Req
  active : d.fog.J → Prop
  cell : ∀ j, active j → Cell d
  independent : lane = .second → ∀ j j' h h', cell j h = cell j' h'

namespace Itinerary

variable (i : Itinerary d)

def SetUp (n N : ℕ) (ε : ℝ) : Prop :=
  ∀ j h, (i.cell j h).SetUp i.lane n N ε

def Clear (n b : ℕ) (ε : ℝ) (x : d.Draw b) : Prop :=
  ∀ h, (i.cell x.candidate h).Clear i.lane i.req n b ε x

variable {i}

lemma SetUp.mono (h : i.SetUp n N ε)
    (le : N ≤ M) (w : ε ≤ η) : i.SetUp n M η :=
  fun j hj ↦ (h j hj).mono le w

lemma Clear.mono {x : d.Draw b} (h : i.Clear n b ε x)
    (w : ε ≤ η) : i.Clear n b η x :=
  fun hj ↦ (h hj).mono w

end Itinerary

abbrev Trip (Y : Year p Req) :=
  ∀ (t _ : ℕ), Itinerary (Y t).toDay

variable {y : Year p Req} {A : Almanac p Req}

/-- Expenses required to vanish at large scales, also local expenses
under joint sampling, uniformly in replica exponent n after cloud limit.
Presentation-index expenses in set-up (nonremote costs) required eventually
along atTop, see Chart.SetUp. -/
structure Trip.Fits (T : Trip y) (N : ℕ) : Prop where
  setup : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ n, (T t n).SetUp n N ε
  clear : ∀ ε : ℝ, 0 < ε → y.Forecast (fun t n b ↦ (T t n).Clear n b ε)

lemma Trip.Fits.mono {T : Trip y} (h : T.Fits N) (le : N ≤ M) : T.Fits M :=
  ⟨fun ε hε ↦ (h.setup ε hε).mono fun _ ht n ↦ (ht n).mono le le_rfl, h.clear⟩

/-- One family with a global bound (e.g., a test at given accuracy
with retained parameter combinations).
For many accuracies (etc.) use many families. -/
structure FleetList (A : Almanac p Req) where
  cap : ℕ
  trips : ∀ m, Set (Trip (A m))
  finite (m) : (trips m).Finite
  fits (m) : ∀ T ∈ trips m, T.Fits cap

/-- Can use arbitrary index labels. -/
def FleetList.ofFinite {H : ℕ → Type*} [∀ m, Finite (H m)]
    (N : ℕ) (T : ∀ m, H m → Trip (A m))
    (h : ∀ m i, (T m i).Fits N) : FleetList A where
  cap := N
  trips m := Set.range (T m)
  finite _ := Set.finite_range _
  fits _ := Set.forall_mem_range.mpr (h _)

end OAI.NumberTheory.Transcendence.VolumeComparison.JointSampling
