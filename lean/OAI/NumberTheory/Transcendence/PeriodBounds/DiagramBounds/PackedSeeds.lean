module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ProductPrograms

/- Extracted definitions to Trolley; strengthened with Arranged, for deeper recipe provenance. -/

/- torch provenance full-trace only. -/

/-! Choosing the recipe for the product; also with torch provenance. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open OAI.NumberTheory.Transcendence.Schanuel Circuit CAT Arena Seating

variable [Digit] [OperatorBounds] [Stabilize.{1,1}] {B : Type} [Fintype B]
  (I : B → Type) [∀ b, Finite (I b)]

namespace Basket

variable {R : B → ℕ → Type} {N : ℕ} {A : Arena}
  (T J : ℝ) (p : Plan R N) (t : unitInterval)

def Lit {G : Glow A} {F : ThermalInput} {S : Mask (Safe F.C.mood)}
    (r : RecoveryOrders G F S) (g : r.Acts (p.inputsOf I))
    (song : BlockStates I R A) (e : B × Fin N → r.Cast → ℝ) :=
  ∀ z, (p.torch I z t J (J+T)).Plays r g J (p.light I z song) (e z)

private def spice : Seats B N → Recipe
  | .inl z => .torch (Plan.serial z) t J (J+T)
  | .inr z => .single ((if z.1 then T else 0)+J)

end Basket

namespace Basket

variable (T J : ℝ) (N : ℕ)

def Packed (t : unitInterval) (b : Recipe) : Prop :=
  ∀ {R : B → ℕ → Type} (s : Sources I R) (p : Plan R N), p.Reset s →
    ∃ d : SeedPreparation (p.inputsOf I) s.Z,
      Arranged I T J p t s d ∧ d.recipe = b ∧ d.Slim ∧
      ∀ {A : Arena} {G : Glow A} {F : ThermalInput} {S : Mask (Safe F.C.mood)}
        [∀ X, WSpace (Dome F.C S X)]
        (r : RecoveryOrders G F S) (_ : r.Hot) (g : r.Acts (p.inputsOf I))
        (song : BlockStates I R A) (_ : BoundedBlocks I T song) (e),
        Lit I T J p t r g song e →
          d.Plays r g J (s.emit T song) (fun c => ∑ z, e z c)

theorem ready [Arena.Facts] (hT : 0 ≤ T) (hJ : 0 ≤ J) :
    ∃ side, ∀ t, ∃ b : Recipe, b.side = side ∧ Packed I T J N t b := by
  obtain ⟨side, h⟩ := combine (fun z : Seats B N => (spice T J 0 z).side)
  refine ⟨side, fun t => ?_⟩
  obtain ⟨b, hb, h⟩ := h (spice T J t) (by rintro (_|_) <;> rfl)
  refine ⟨b.relabel, hb, ?_⟩
  rintro R s p ⟨a, ha⟩
  let (z : Seats B N) : Alphabet ((p.src I).X z) := (p.src I).alpha z
  let (z : Seats B N) : AddCommGroup ((p.src I).X z) := (p.src I).grp z
  let : Alphabet (∀ z : Seats B N, (p.src I).X z) :=
    inferInstanceAs (Alphabet (p.src I).Z)
  obtain ⟨q, stacked, wq, sq, hq⟩ := h _ _ (pick I T J p t) (by rintro (_|_) <;> rfl)
    (by rintro (_|_); exact le_rfl; exact SeedPreparation.slim_single _)
  refine ⟨q.relabel a.toEquiv,
    ⟨a, q, fun song => ha T song, stacked, rfl⟩,
    by erw [SeedPreparation.recipe_relabel, wq], sq.relabel _, ?_⟩
  intro A G F S _ r hot g song tune e he
  rw [ha T song]
  apply SeedPreparation.Plays.relabel hot _ hJ ((p.src I).caps_emit hT tune)
  let x (z : Seats B N) := ((p.src I).feed z).emit T song
  have xl (z : B × Fin N) : x (.inl z) = p.light I z song := run_id _
  have xr (z : Bool × Fin N) : x (.inr z) = A.anchor _ (if z.1 then T else 0) := rfl
  have xc (z) : Caps 0 T (x z) := by
    cases z with
    | inl => rw [xl]; exact tune ..
    | inr => rw [xr]; apply PeriodBounds.Arena.caps_anchor <;> split <;> simp [hT]
  have w := hq r hot g hJ hT x xc (Sum.elim e (fun _ _ => 0)) (by
    rintro (z|z)
    · rw [xl]
      exact he z
    · rw [xr]
      exact SeedPreparation.plays_single hot g (add_nonneg (by split <;> simp [hT]) hJ))
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, add_zero] at w
  exact w

end Basket
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
