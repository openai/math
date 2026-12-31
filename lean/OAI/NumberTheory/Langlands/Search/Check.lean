module

public import OAI.NumberTheory.Langlands.Search.Lift

/-!
# Search budget comparisons

For the upper bound, the quantitative input extracted from translations/places is
a savings on lattice submodularity. A finite list of comparisons can pay
simultaneously if the savings is at least the listed weighted sum, as tested by
one interval of levels. All heights and scores are actual units (not multiplied
by the search factor Λ).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Search
open ProbabilityTheory

variable {L S : Type} [CompleteLattice L] [CompleteLattice S]

structure IsBudget (h : S → EReal) : Prop where
  nonneg (u) : 0 ≤ h u
  bot : h ⊥ = 0
  submod (u v) : h (u ⊓ v) + h (u ⊔ v) ≤ h u + h v

def Cheap (H : Score L → Score S) (h : S → EReal) (f : Score L) (cost : ℝ) : Prop :=
  ∀ t, h ((H f).ge t) ≤ ↑cost

lemma Cheap.mono {H : Score L → Score S} {h : S → EReal} {f : Score L} {c d : ℝ}
    (h₁ : Cheap H h f c) (le : c ≤ d) : Cheap H h f d :=
  fun t => (h₁ t).trans (EReal.coe_le_coe le)

def rms [Ranked L] (f : Score L) : ℝ := Real.sqrt (f.pair f / den L)

/-- Scaled height bound from the Gaussian threshold identity, with first cost bound `c`. -/
def Budgeted [Ranked L] (H : Score L → Score S) (h : S → EReal)
    (Λ : ℝ) (f : Score L) (c : ℝ) : Prop :=
  ∀ t, h ((H f).ge t) ≤
    ↑(gaussianPDFReal 0 1 (t * Λ / rms f) * c / (rms f * Λ) : ℝ)

variable [Ranked S]

/--
One comparison `F→G` is used to certify savings when joining `u` and `v`.
If `F.ge a ≤ u`, the charge may be based on the portion of `v` hitting levels of
`G` in `[a,b]` (less double-counting of `u ⊓ v`). We allow the inclusion to fail at
a cost in rank gap.
-/
def charge (u v : S) (F G : Score S) (a b : ℝ) : ℝ :=
  (∫ t in a..b, rk (v ⊓ G.ge t)) -
    (b - a) * (gap (F.ge a) u + rk (u ⊓ v))

def Check (H : Score L → Score S) (h : S → EReal)
    {ι : Type} [Fintype ι] (w : ι → ℝ) (f g : ι → Score L) (err : ℝ) : Prop :=
  ∀ u v a b, a ≤ b →
    h (u ⊓ v) + h (u ⊔ v) +
        ↑(∑ j, w j * (charge u v (H (f j)) (H (g j)) a b - err) : ℝ) ≤
      h u + h v

/-- Budget savings can be checked on a finite list satisfying `pred`, with
a lower bound on the total weight. -/
def canPay (H : Score L → Score S) (h : S → EReal)
    (total err : ℝ) (pred : Score L → Score L → Prop) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (f g : ι → Score L),
    (∀ j, 0 ≤ w j) ∧ total ≤ ∑ j, w j ∧ (∀ j, pred (f j) (g j)) ∧ Check H h w f g err

lemma Check.mono {H : Score L → Score S} {h : S → EReal}
    {ι : Type} [Fintype ι] {w : ι → ℝ} {f g : ι → Score L} {err err' : ℝ}
    (hc : Check H h w f g err) (hw : ∀ j, 0 ≤ w j) (he : err ≤ err') :
    Check H h w f g err' := by
  intro u v a b hab
  refine le_trans ?_ (hc _ _ _ _ hab)
  refine add_le_add le_rfl (EReal.coe_le_coe (Finset.sum_le_sum ?_))
  exact fun j _ => mul_le_mul_of_nonneg_left (sub_le_sub le_rfl he) (hw j)

lemma canPay.mono {H : Score L → Score S} {h : S → EReal}
    {x y err err' : ℝ} {p q : Score L → Score L → Prop}
    (hc : canPay H h x err p) (hy : y ≤ x) (he : err ≤ err')
    (hp : ∀ f g, p f g → q f g) :
    canPay H h y err' q := by
  obtain ⟨ι, fin, w, f, g, hw, hx, hfg, hc⟩ := hc
  exact ⟨ι, fin, w, f, g, hw, hy.trans hx, fun j => hp _ _ (hfg j), hc.mono hw he⟩

end OAI.NumberTheory.Langlands.Search
