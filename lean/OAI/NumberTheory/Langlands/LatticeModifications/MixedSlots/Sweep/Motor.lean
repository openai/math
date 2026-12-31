module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Sweep.Lineup
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourPredict

/-!
# Supply of synchronized tour engines

Each block gets an engine with prescribed budget parameters
and voting accuracy. We equip a lineup with all synchronized engines:
their gears needn't match but tick rate does, which will allow using
the zig estimates across the whole lineup.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Sweep

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Gale

variable {a : Trial w} {i : a.I} {L : Lineup a i}

/-- Meetup parameters, including common pole, horizon, error control
for engines and for joint sweep. -/
structure Tune (w : Piece l) where
  H : ℝ
  P : ℝ
  N : ℕ
  K : w.B → ℝ
  C : w.B → ℝ
  δ : ℝ
  α : ℝ
  pos : 0 < H
  enough : H ≤ P
  capacity (b) : 0 < C b
  delta : 0 < δ
  alpha : 0 < α

namespace Tune

variable (c : Tune w)

abbrev world (b : w.B) : World :=
  ⟨c.K b, c.N, c.H, c.P/c.H, c.P, c.C b, c.δ⟩

lemma ok (b) : (c.world b).Ok :=
  ⟨(one_le_div c.pos).mpr c.enough, c.pos,
   ⟨c.pos.le.trans c.enough, (div_mul_cancel₀ c.P c.pos.ne').ge⟩, c.capacity b, c.delta⟩

abbrev tick (r) := r / (c.P / c.H * c.H)

/-- Effective tick-error budget: five zig steps plus row errors plus voting errors. -/
def error (L : Lineup a i) :=
  5 * c.δ + ∑ b, (Engine.aperture (L.jobs b) + 1) * c.δ

end Tune

/-- A playable ensemble. -/
structure Motor (L : Lineup a i) (c : Tune w) (rain : a.Pose i → ℝ) where
  geom (b) : (L.tour b).InBounds (c.K b) (allowed a i c.N b)
  method (b j r) : ((L.tour b).song j r).Method (c.world b)
  tracks (b) : Tracks ((a.r b).v i) (L.tour b).votes (weight a b) c.δ
  single : L.Single c.H c.C c.δ c.α
  pot : L.Pot c.H c.C c.δ rain

/-- Local engine on a block. Uses auxiliary single sweep potential to furnish the
self-contained engine. We'll use this mainly as a source of moves and fares. -/
abbrev Motor.engine {c : Tune w} {rain} (g : Motor L c rain) (b) :
    Engine ((a.r b).v i) (w.badges b).slots (L.jobs b) where
  W := c.world b
  α := c.α
  δ := c.δ
  t := L.tour b
  allowed := allowed a i c.N b
  ok := c.ok b
  alpha := c.alpha
  delta := c.delta
  geom := g.geom b
  method := g.method b
  scanFn := (g.single b).choose
  sweeps := (g.single b).choose_spec

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}

lemma Potable.motor [RowAPI] [MeterAPI] {x : Audition a f} (h : Potable x)
    (H P : ℝ) (N : ℕ) (hp : 0 < H) (hP : H ≤ P)
    (η : ℝ) (he : 0 < η) (α : ℝ) (ha : α ∈ Set.Ioc 0 (1/4)) :
    ∀ᶠ i in a.U.f, ∀ T, ∃ L : Lineup a i, ∃ c : Tune w,
      c.P = P ∧ c.N = N ∧ c.error L + c.δ ≤ η ∧
      Nonempty (Motor L c (x.capsule.scan i (a.W i) H α T)) := by
  obtain ⟨m, h⟩ := h
  choose k hgeom using fun b => m.bounds b N
  choose A hA using fun b => (m.fast b).aperture
  let δ := η / (6 + ∑ b, (|A b| + 1))
  have hd : 0 < δ := by unfold δ; positivity
  choose C hC θ method using fun b =>
    RowAPI.method ((w.key b).scope l) (k b) N (P/H) ((one_le_div hp).mpr hP) δ hd
  let c : Tune w := ⟨H, P, N, k, C, δ, α, hp, hP, hC, hd, ha.1⟩
  have tracks (b) : ∀ᶠ i in a.U.f,
      Tracks ((a.r b).v i) ((m.crew i).tour b).votes (weight a b) δ := by
    obtain ⟨_, pos, good⟩ :=
      MeterAPI.tracks ((w.key b).scope l) (w.word b).shape (w.badges b).slots δ hd
    filter_upwards [(m.votes b).eventually (Metric.closedBall_mem_nhds _ pos)] with i hi
    exact good _ _ _ hi
  filter_upwards [h H hp C (fun b => (hC b).le) δ hd α ha, eventually_all.mpr hgeom,
    eventually_all.mpr hA, eventually_all.mpr tracks,
    eventually_all.mpr fun b => (m.fast b).uniform (θ b)] with i hok geom ap tr un
  intro T
  refine ⟨m.crew i, c, rfl, rfl, ?_, ⟨⟨geom,
      fun b j r => Classical.choice <| method b H hp P ((c.ok b).P) _ _ _ _ _
        ((geom b).ordered j) ((geom b).norm_le j) (un b j).1, tr, hok.1, hok.2 T⟩⟩⟩
  simp only [Tune.error, c]
  calc
    _ ≤ 5 * δ + ∑ b, (|A b|+1)*δ + δ := by
      gcongr with b
      exact (ap b).trans (le_abs_self _)
    _ = (6 + ∑ b, (|A b|+1))*δ := by rw [← Finset.sum_mul]; ring
    _ = η := mul_div_cancel₀ _ (by positivity)

end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Sweep
