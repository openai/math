module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Credit
public import OAI.NumberTheory.Langlands.RankPP.Ranked
import OAI.NumberTheory.Langlands.RawPP.Length.LengthExchange

/-!
# One-sided control implies sharp pairs give a simulation

In the application the relation uses focus slots. The crucial property is a
*lower bound* on target rank in the integral; equality-case splitting will
force sharpness and even integrability.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open MeasureTheory Filter

variable {C : Ac} {Ω : Type*} [MeasurableSpace Ω]

/-- A PP relation with a lower integral bound. Not assumed to relate
bottom to bottom: at the source we may want to pass to a quotient. -/
structure Tide (μ : Measure Ω) (A : RankPP C) (q : Ω → RankPP C) where
  base : C → ℝ
  r : ℝ
  r_pos : 0 < r
  reaches : ∀ {X}, A.pred X → (∀ z, (q z).pred X) → Prop
  sup {X x u y v} : reaches (X := X) x u → reaches y v →
    reaches (x ⊔ y) (fun z => u z ⊔ v z)
  inf {X x u y v} : reaches (X := X) x u → reaches y v →
    reaches (x ⊓ y) (fun z => u z ⊓ v z)
  map {X Y} (f : Mor X Y) {x u} :
    reaches x u → reaches (A.map f x) (fun z => (q z).map f (u z))
  pre {X Y} (f : Mor X Y) {x u} :
    reaches x u → reaches (A.pre f x) (fun z => (q z).pre f (u z))
  credit {X x u} : reaches (X := X) x u → Credit μ r (fun z => rk (u z)) (rk x - base X)

namespace Tide

variable {A : RankPP C} {μ : Measure Ω} {q : Ω → RankPP C} {X Y : C}

/-- A sharp pair: equality in the rank bound. -/
structure Sharp (t : Tide μ A q) (x : A.pred X) (u : ∀ z, (q z).pred X) : Prop where
  reaches : t.reaches x u
  int : Integrable (fun z => rk (u z)) μ
  rank : rk x - t.base X = t.r * ∫ z, rk (u z) ∂μ

namespace Sharp

variable {t : Tide μ A q}
variable {x y : A.pred X} {u v : ∀ z, (q z).pred X}

theorem le (h : t.Sharp x u) (g : t.reaches y v)
    (hle : ∀ᵐ z ∂μ, v z ≤ u z) : y ≤ x := by
  rw [← sup_eq_left]
  refine (eq_of_le_of_rk_ge le_sup_left (sub_le_sub_iff_right (t.base X) |>.mp ?_)).symm
  rw [h.rank]
  apply (t.credit (t.sup h.reaches g)).le t.r_pos h.int
  filter_upwards [hle] with z hz
  rw [sup_eq_left.mpr hz]

theorem unique_ae (h : t.Sharp x u) (g : t.Sharp y v)
    (he : ∀ᵐ z ∂μ, u z = v z) : x = y :=
  le_antisymm (g.le h.reaches (he.mono fun _ h => h.le)) (h.le g.reaches (he.mono fun _ h => h.ge))

theorem unique (h : t.Sharp x u) (g : t.Sharp y u) : x = y :=
  h.unique_ae g (Eventually.of_forall fun _ => rfl)

private theorem trade {y y' : A.pred Y} {v v' : ∀ z, (q z).pred Y}
    {x' : A.pred X} {u' : ∀ z, (q z).pred X}
    (h : t.Sharp x u) (g : t.Sharp y v)
    (hu' : t.reaches x' u') (hv' : t.reaches y' v')
    (e : rk x' + rk y' = rk x + rk y)
    (k : ∀ z, rk (u' z) + rk (v' z) = rk (u z) + rk (v z)) :
    t.Sharp x' u' ∧ t.Sharp y' v' := by
  have ke : (fun z => rk (u' z)) + (fun z => rk (v' z)) =
      (fun z => rk (u z)) + (fun z => rk (v z)) := funext k
  have sp := (t.credit hu').split (t.credit hv') t.r_pos
    (fun z => (q z).rk_nonneg _) (fun z => (q z).rk_nonneg _)
    (ke.symm ▸ h.int.add g.int)
    (by
      rw [ke, integral_add' h.int g.int, mul_add, ← h.rank, ← g.rank]
      linarith only [e])
  exact ⟨⟨hu', sp.1.1, sp.1.2⟩, ⟨hv', sp.2.1, sp.2.2⟩⟩

theorem pair (h : t.Sharp x u) (g : t.Sharp y v) :
    t.Sharp (x ⊔ y) (fun z => u z ⊔ v z) ∧
    t.Sharp (x ⊓ y) (fun z => u z ⊓ v z) :=
  h.trade g (t.sup h.reaches g.reaches) (t.inf h.reaches g.reaches)
    (rk_sup_add_rk_inf ..) (fun _ => rk_sup_add_rk_inf ..)

theorem sup (h : t.Sharp x u) (g : t.Sharp y v) :
    t.Sharp (x ⊔ y) (fun z => u z ⊔ v z) :=
  (h.pair g).1

theorem inf (h : t.Sharp x u) (g : t.Sharp y v) :
    t.Sharp (x ⊓ y) (fun z => u z ⊓ v z) :=
  (h.pair g).2

theorem exchange (f : Mor X Y) {y : A.pred Y} {v : ∀ z, (q z).pred Y}
    (h : t.Sharp x u) (g : t.Sharp y v) :
    t.Sharp (x ⊓ A.pre f y) (fun z => u z ⊓ (q z).pre f (v z)) ∧
    t.Sharp (A.map f x ⊔ y) (fun z => (q z).map f (u z) ⊔ v z) :=
  h.trade g (t.inf h.reaches (t.pre f g.reaches)) (t.sup (t.map f h.reaches) g.reaches)
    (A.len.exchange f x y) (fun z => (q z).len.exchange f (u z) (v z))

theorem map (f : Mor X Y) {b : A.pred Y}
    (h : t.Sharp x u) (bot : t.Sharp b (fun _ => ⊥)) :
    t.Sharp (A.map f x ⊔ b) (fun z => (q z).map f (u z)) := by
  simpa only [sup_bot_eq] using (h.exchange f bot).2

theorem pre (f : Mor Y X) (h : t.Sharp x u) (top : t.Sharp (⊤ : A.pred Y) (fun _ => ⊤)) :
    t.Sharp (A.pre f x) (fun z => (q z).pre f (u z)) := by
  simpa only [top_inf_eq] using (top.exchange f h).1

end Sharp
end Tide
end OAI.NumberTheory.Langlands.FundamentalCurve
