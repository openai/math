module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Marking
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Harmonic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Subst

/-!
# Recovery on a unary chart

On a decorated unary chart, a mark identifies the harmonic space with
the invariant sections. This file records the specification `Recovers`:
the two spaces correspond via `gamma`. The image section of a vector
can be identified by convergence of a sequence of points to its mark.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory Forms Filter Topology

variable {k : Type} [Field k] [Points k]

namespace Kit

variable (K : Kit k)

/-- Unary stage. -/
abbrev unaryStage := K.g.stage (K.ord 1).c

abbrev unaryChart := K.A (K.ord 1)

abbrev unaryRow (p : K.unaryStage.Rows) : K.unaryChart ⟶ K.unaryChart :=
  CommAlgCat.ofHom (K.unaryStage.rowMap p)

variable (d : Deco K.unaryChart)

/-- Row-invariant section. -/
def Fixed (x : d.O) : Prop :=
  ∀ p (hp : d.Hom d (K.unaryRow p)), hp.omap x = x

end Kit

variable {K : Kit k}

namespace Marking

open scoped TensorProduct

variable (m : Marking K (K.ord 1)) (d : Deco K.unaryChart)

/-- Witness a vector by points in one word (semantic footprint). -/
structure Shows (x : K.H) (a : ℕ → Phi K.unaryChart) : Prop where
  written : ∃ I, ∀ (n) {T : CommAlgCat.{0} k} (f g : K.unaryChart ⟶ T),
    (∀ y ∈ K.word (K.ord 1) I, f y = g y) → Phi.map f (a n) = Phi.map g (a n)
  tendsto : Tendsto (fun n => m.put (a n)) atTop (𝓝 (m.embed x))

/-- Properties of recovery. -/
structure RecoversBy (γ : K.H →ₗ[ℂ] d.O) : Prop where
  witness (x) : ∃ a : Symbol d, m.Shows x a
  symbol {x a} : m.Shows x a → IsSymbol d a
  realize {x} (a : Symbol d) : m.Shows x a → Expr.realize (1 ⊗ₜ[ℚ] a) = γ x
  row (p) : d.Hom d (K.unaryRow p)
  fixed (x) : K.Fixed d (γ x)
  lift {y} : K.Fixed d y → ∃ x, γ x = y
  injective : Function.Injective γ
  small (x : ℕ → K.H) :
    d.Small (fun i => γ (x i)) ↔ Tendsto x atTop (𝓝 0)

/-- The recovery map. -/
@[no_expose] def gamma : K.H →ₗ[ℂ] d.O :=
  Classical.epsilon (m.RecoversBy d)

abbrev Recovers : Prop := m.RecoversBy d (m.gamma d)

theorem recovers_of (h : ∃ γ, m.RecoversBy d γ) : m.Recovers d :=
  Classical.epsilon_spec h

end Marking

namespace Shift

open scoped TensorProduct

variable {L : Kit k} {m : Marking K (K.ord 1)} {m' : Marking L (L.ord 1)}
  {d : Deco K.unaryChart} {e : Deco L.unaryChart}
  {r : Shift K L (K.ord 1) (L.ord 1)} (h : r.IsMarked m m')

include h

theorem IsMarked.shows {x a} (ha : m.Shows x a) :
    m'.Shows (r.pull 0 x) (fun n => Phi.map r.f (a n)) where
  written := by
    obtain ⟨I,hI⟩ := ha.written
    obtain ⟨J,hJ⟩ := r.word I
    exact ⟨J,fun n T f g hfg => by
      rw [← Phi.map_comp, ← Phi.map_comp]
      exact hI n _ _ (fun y hy => hfg _ (hJ y hy))⟩
  tendsto := by
    rw [tendsto_iff_dist_tendsto_zero]
    have t := ((tendsto_iff_dist_tendsto_zero.mp ha.tendsto).pow 2).const_mul
      (TimeGroup.scale (r.z 0))
    rw [zero_pow (by decide), mul_zero] at t
    have t' := t.sqrt
    rw [Real.sqrt_zero] at t'
    refine t'.congr fun n => ?_
    rw [← h 0 _ (K.mem_leg_unary ..), Real.sqrt_sq dist_nonneg]

/-- Naturality of recovery. -/
theorem IsMarked.gamma [HaveOmega k] (hm : m.Recovers d) (hm' : m'.Recovers e)
    (ok : d.Hom e r.f) (x : K.H) :
    ok.omap (m.gamma d x) = m'.gamma e (r.pull 0 x) := by
  obtain ⟨a,ha⟩ := hm.witness x
  rw [← hm.realize a ha, ok.omap_realize,
    ← hm'.realize (Symbol.map ok a) (h.shows ha)]
  rw [Expr.map_tmul, map_one]
