module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Flight
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Ticketed

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

variable {K : Type} [Field K] [NumberField K] {N : Type}

/-- A pair of operating bands for exchange. -/
structure Gap (t s : Wing) (ε : ℝ) : Prop where
  a : t.a = s.a
  m : t.m = s.m
  L : t.L = s.L
  pos : 0 < ε
  small : ε ≤ 1
  left : s.b.a + ε*t.a ≤ t.b.a
  right : t.b.b + ε*t.a ≤ s.b.b
  price : s.p - t.p ≤ 8*ε

/-- Seed protocol width tax. -/
def delay (t : Wing) (D ε : ℝ) := D * log (2*t.L/ε)

variable {t s : Wing} {D ε v : ℝ} {ι : K →+* F} [Fintype N]

namespace Gap
variable (g : Gap t s ε)
include g

theorem rate : s.q + ε - t.q ≤ 9*ε := by
  rw [Wing.q_eq,Wing.q_eq,g.m,g.L]
  have r : s.m/(s.L:ℝ) ≤ 1 := by lcash only
  lcash only [g.price,g.pos,r]

theorem delay_nonneg (d : 1 ≤ D) : 0 ≤ delay t D ε := by
  unfold delay
  lcash only [d,g.pos,g.small]

set_option linter.unusedSectionVars false in
theorem eu : t.eu K N = s.low.eu K (N × Fin t.L) := by
  simp [Wing.eu,Wing.low]
  ring

theorem hu : t.hu N = s.low.hu (N × Fin t.L) := by
  simp [Wing.hu,Wing.low,g.a]


variable [Nonempty N]

theorem energy (x : Batch.On P K (N × Fin t.L)) :
    t.eu K N * x.desk.e = s.low.e x.batch := by rw [g.eu, Wing.energy]

theorem height (x : Batch.On P K (N × Fin t.L)) :
    t.hu N * x.desk.ht = s.low.h x.batch := by rw [g.hu, Wing.height]

theorem mass (y : ℝ) :
    t.eu K N * (lanes (N × Fin t.L) * (dimℚ K * y)) = y := by
  rw [g.eu,Wing.eu_mass]
  simp [Wing.low]

theorem loss :
    t.eu K N * (lanes N * (t.L * ε)) ≤ ε := by
  unfold Wing.eu
  lcash only [g.pos]

end Gap

variable [Laws P]

/-- Gate run on the pair of the low desk z and filler f. -/
structure Seeder (ι : K →+* F) (t s : Wing) (D ε v : ℝ)
    (z f : Batch.On P K (N × Fin t.L)) where
  β : Type
  y : Desk P β
  p : β → z.α × f.α
  Y : β → N → 𝓞 K
  up : Encoder.Upgrade (z.desk.pair f.desk) y p (lanes N * (t.L * ε))
  tag : Mark ι t.high t.m y Y
  cube : Cubic (t.L*v + t.L * delay t D ε) Y
  free : Encoder.Free y (Test.exact 10 (f.signal ∘ Prod.snd ∘ p) +
    Test.exact (10-s.p) (z.signal ∘ Prod.fst ∘ p)) Y (10 - (s.q + ε))
  decode (k : Desk P β) : y.Carries id k id →
    k.Vanish ((z.signal ∘ Prod.fst - f.signal ∘ Prod.snd) ∘ p) → k.Vanish Y →
    k.e = 0

theorem exact_via (X : α → A) (e : A → B) (d : ℝ) :
    Test.exact d (e ∘ X) ≤ (Test.exact d X : Exact α) :=
  Test.exact_le.mpr fun _ _ a => congrArg e (a.eq le_rfl)

omit [Laws P] in
theorem free_weaken {x : Desk P α} {Y : α → A} {t u : Exact α} {d : ℝ}
    (h : Encoder.Free x t Y d) (e : t ≤ u) :
    Encoder.Free x u Y d :=
  fun z f c k b => h z f c k ((Test.pull_mono e _).trans b)


open Function (curry curry_injective)

theorem Gap.seed [Nonempty N] [Spectrum.WAPI] [IsGalois ℚ K]
    (g : Gap t s ε) (gate : Encoder.SeedGate P ι D) (p : 0 ≤ v)
    {z f : Batch.On P K (N × Fin t.L)}
    (zf : s.low.Fly ι v z.batch) (ff : Cubic v f.signal) :
    Nonempty (Seeder ι t s D ε v z f) := by
  let x := z.desk.pair f.desk
  let X := curry ∘ z.signal ∘ Prod.fst (β := f.α)
  let R := curry ∘ f.signal ∘ Prod.snd (α := z.α)
  have inj : Function.Injective (fun a => (X a,R a)) := by
    intro a b e
    exact Prod.ext (z.inj (curry_injective (Prod.mk.inj e).1))
      (f.inj (curry_injective (Prod.mk.inj e).2))
  have m : Mark ι s.b 1 z.desk z.signal := by
    rw [←s.low_high]; exact zf.marked
  obtain ⟨β,y,r,Y,up,tag,cube,free,dec⟩ := gate _ _ _ t.scale _ _ t.fit
    (g.a.symm ▸ s.fit) ε g.pos g.small g.left g.right x X R inj
    (fun i j => m.holds (Holds.fst ..) (i,j)) v p
    (fun _ i j => zf.cubic _ (i,j)) (fun _ i j => ff _ (i,j))
  refine ⟨β,y,r,Y,up,tag,cube,?_,?_⟩
  · rw [add_comm,Wing.q,Wing.p,←g.a,←g.m,←g.L]
    exact free_weaken free (add_le_add (exact_via _ curry _) (exact_via _ curry _))
  · exact fun k c h => dec k c (h.comp curry)

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
