module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.PackedSeeds
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ArithmeticReduction

/- Factored Stage/Clear to Trolley; strengthened with Traced, for deeper recipe provenance. -/

/- torch provenance full-trace only. -/

/-!
# The static compiler for K.iii

This step ends with no asymptotic notation in the guarantees being promised.
It takes care of:

* the exact Room shape uniformity (even which block & slot each gate belongs to)
* choosing precision for preparation before paying for copies,
  then adjusting the recovery interpolation parameter (to be done by caller)
* preparing and compiling before choosing any arenas, and using all geometric
  comparisons eventually in Season
* choosing a lower bound on J before choosing J.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.SeedCompilation

open OAI.NumberTheory.Transcendence.Schanuel.Circuit Arena Seating ResidueTerms Filter

structure Room where
  t : unitInterval
  base : Recipe
  recipe : Recipe
  budget : ℝ

variable [Digit] {B : Type} {I : B → Type} {R : B → ℕ → Type}
  [Fintype B] [∀ b, Finite (I b)] {Y : Type} [AddCommGroup Y] [Alphabet Y] {N : ℕ}
  [OperatorBounds] [Stabilize.{1,1}]

/-- The guarantee. -/
structure Ordered (S : Stage) (room : Room) (k : ℝ) (m : SampleProduct I R Y)
    (p : Plan R N) (d : SeedPreparation (p.inputsOf I) Y) : Prop where
  traced : Traced S room.t room.base k m p d
  fits : p.Fits k
  recipe : d.recipe = room.recipe
  width : width (Y × d.W) ≤ room.budget * Real.log k
  cooks
    {A : Arena} {G : Glow A} {F : ThermalInput} {mask : Mask (Safe F.C.mood)}
    [∀ X, OAI.NumberTheory.Transcendence.Schanuel.CAT.WSpace (Dome F.C mask X)]
    {r : RecoveryOrders G F mask} {song : BlockStates I R A} {g : r.Acts (p.inputsOf I)}
    {e : B × Fin N → r.Cast → ℝ}
    (h : r.Hot)
    (hc : Clear S k m.src song)
    (inputs : Basket.Lit I S.T S.J p room.t r g song e) :
    ∃ x, dist x (d.serves G S.J (m.sample S.T song)) ≤ S.ε * √(Real.log k) ∧
      r.Tracks g d.meal x (fun c => S.factor * ∑ z, e z c)

variable (I N)

def CanOrder (S : Stage) (room : Room) : Prop :=
  ∀ {R : B → ℕ → Type} {Y : Type} [AddCommGroup Y] [Alphabet Y] (k : ℝ),
    1 ≤ k →
    ∀ m : SampleProduct I R Y, m.src.Fits N k →
      ∀ p : Plan R N, p.Fits k → p.Reset m.src →
      ∃ d : SeedPreparation (p.inputsOf I) Y, Ordered S room k m p d

theorem open_day [Arena.Facts] [Claims] {T ε : ℝ} (hT : 0 ≤ T) (he : 0 < ε) :
    ∃ a : ℝ, ∀ J : ℝ, a ≤ J → 0 ≤ J →
      ∃ S : Stage, S.ε = ε ∧ S.J = J ∧ S.T = T ∧
        ∀ t : unitInterval, ∃ room : Room, room.t = t ∧ CanOrder I N S room := by
  let D : ℝ := (N : ℝ)*N
  obtain ⟨a, w⟩ := mince he hT D (N*N)
  refine ⟨a, fun J hj hJ => ?_⟩
  obtain ⟨f, s, δ, wf, wδ, h⟩ := w J hj
  obtain ⟨side, seats⟩ := Basket.ready I T J N hT hJ
  let b := f.form side
  refine ⟨⟨ε, J, T, s, δ, f.raw, b, wδ⟩,
    rfl, rfl, rfl, fun t => ?_⟩
  obtain ⟨l, hs, w⟩ := seats t
  refine ⟨⟨t, l, ⟨cookMenu l.pile l.menu b, f.anc side, cookPile l.pile b⟩,
    D+f.coef*(D+D)⟩, rfl, ?_⟩
  intro R Y _ _ k hk m hm p hp hr
  obtain ⟨g, arranged, wg, sg, pack⟩ := w m.src p hr
  obtain ⟨u, wrap, wu, est⟩ := h m.pat g.anc hm.rank_le
  rw [← wg] at hs
  change g.anc.form = side at hs
  rw [hs] at wu
  have ef : u.pot.form = b := wu.form
  have wx : width m.src.Z ≤ D * Real.log k := hm.width_le hk
  have ux : width m.src.Z ≤ D * √(Real.log k)^2 := by
    rwa [Real.sq_sqrt (Real.log_nonneg hk)]
  refine ⟨u.dish g.pile g.meal,
    ⟨g, u, arranged, wg, sg, wrap, ef, rfl,
      fun G _ cap large => est G cap large ux⟩,
    hp, ?_, ?_, ?_⟩
  · rw [PaddedSeed.dish_recipe, ef, wu.side, ← wg]
    rfl
  · rw [width_prod]
    change width Y + width u.W ≤ (D + f.coef*(D+D)) * _
    rw [add_mul, mul_assoc f.coef, add_mul D D]
    refine add_le_add (m.pat.width_le.trans wx)
      (wu.width.trans (mul_le_mul_of_nonneg_left ?_ wf.le))
    rw [width_prod]
    exact add_le_add wx (le_trans sg wx)
  · intro A G F mask _ r song gates e hot hc inputs
    have cap := m.src.caps_emit hT hc.tune
    refine ⟨_, est G cap hc.large ux hc.self, ?_⟩
    have t := RecoveryOrders.Tracks.cooked hot
      (pack r hot gates song hc.tune e inputs) u.pot
    rw [congrArg ResidueForm.leaves ef] at t
    exact t

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.SeedCompilation
