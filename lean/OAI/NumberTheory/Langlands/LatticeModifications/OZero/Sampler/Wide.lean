module

public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Sampler
public import OAI.NumberTheory.Langlands.LatticeModifications.Tender
import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Needle
import OAI.CategoryTheory.Langlands.GenRedGap

/-!
# Wide window tests

Companion to `Tests`: sufficient criterion for recession hits,
as in the proof there, using only arbitrarily wide windows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.OZero.Sampler

open CategoryTheory.Langlands

open Supply Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {I : Type} [GenericKit.{0}]

section
variable {p : Nat.Primes} {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {l : S.Scope p} {y : ℕ → S.QuakeShape}

/-- Against every allowed pose of the given tier, test successfully on
arbitrarily large widths at some sufficiently long duration (full-height
sample). The widths can depend on the pose. -/
def Wide (σ : Sampler D l y) (t : Terrain l y) (w : Sigils) (n : ℕ) (ε : ℝ)
    (c : Sb (gen C (D.parcel S w))) : Prop :=
  ∀ P : t.poses w.forget, t.Allows w n P →
    ∃ᶠ Ω : ℝ in atTop, ∃ d, Long w d Ω ∧
      gap (σ.sample t w P d Ω Ω) (genRed Ω c) ≤ ε * w.mass * Ω

end

variable [VelocityKit.{0}] {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
    {σ : Sampler o.vox l y} {U : UFrame I} {t : Terrain l y}

theorem pass_of_wide {w : Sigils} {n : ℕ} {ε : ℝ} (m : σ.Match t w n (ε/2))
    {c : o.Cuts S w} (h : σ.Wide t w n (ε/2) c) :
    Ordinary.Pass (Terrain.rects o t w n) (ε * w.mass) c := by
  rintro _ ⟨P,hP,rfl⟩
  refine le_of_tendsto_of_frequently (tendsto_gap_genRed _ _) ?_
  refine ((h P hP).and_eventually (eventually_gt_atTop 0)).mono ?_
  rintro Ω ⟨⟨d,hd,g⟩,hΩ⟩
  have f := (m (Finset.Subset.refl _) P hP Ω Ω Ω hΩ hΩ le_rfl le_rfl d hd).2
  rw [needle_eq _ _ _ le_rfl, genTail_self, max_eq_left hΩ.le] at f
  rw [div_le_iff₀ hΩ]
  exact (gap_triangle ..).trans ((add_le_add f g).trans (by rw [← add_mul, ← add_mul, add_halves]))

variable {T : I → Terrain l y} {A : Badges} {z : I → Badge → ℕ}

theorem Valid.hits_of_wide (h : σ.Valid) (v : (Terrain.land T t z).Valid U A)
    {c : ∀ i, o.Cuts S (A.withZoom (z i))}
    (hc : ∀ n ε, 0 < ε → ∀ᶠ i in U.f, σ.Wide (T i) (A.withZoom (z i)) n ε (c i)) :
    Ordinary.Hits U (fun i => (A.withZoom (z i)).mass)
      (fun i => Terrain.rects o (T i) (A.withZoom (z i))) c := by
  intro n ε he
  filter_upwards [h v n _ (half_pos he), hc n _ (half_pos he)] with i m g
  exact pass_of_wide m g

end OAI.NumberTheory.Langlands.LatticeModifications.OZero.Sampler
