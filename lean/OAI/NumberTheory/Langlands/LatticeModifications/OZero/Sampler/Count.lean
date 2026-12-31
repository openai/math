module

public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Sampler
public import OAI.NumberTheory.Langlands.Lot
import OAI.NumberTheory.Langlands.LatticeModifications.Quota
import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Needle

/-!
# Individual size calibration

The normalization in the single-sample tests reflects the actual
size of each sample, even though the latter is not definitionally
the leading-term Gaussian mass times width. We record this explicitly
so, in particular, these tests should not be thought of as licensed
to discard whole tiny samples.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.OZero

open Supply Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} [GenericKit.{0}]
  {p : Nat.Primes} {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {l : S.Scope p} {y : ℕ → S.QuakeShape}

namespace Sampler

open CategoryTheory.Langlands

variable (σ : Sampler D l y)

def Count (t : Terrain l y) (w : Sigils) (n : ℕ) (ε : ℝ) : Prop :=
  ∀ {Z}, w.forget.slots ⊆ Z → ∀ P : t.venue.Pose Z, t.Allows w n P →
    ∀ Ω H h : ℝ, 0 < Ω → 0 < H → h ≤ Ω → h ≤ H → ∀ d, Long w d H →
      |rk (σ.sample t w P d Ω h) - w.mass * max h 0| ≤ ε * w.mass * max h 0

def Counted : Prop :=
  ∀ {I : Type} {U : UFrame I} {T : I → Terrain l y} {t} {z} {A : Badges},
    (Terrain.land T t z).Valid U A →
      ∀ (n : ℕ) (ε : ℝ), 0 < ε →
        ∀ᶠ i in U.f, σ.Count (T i) (A.withZoom (z i)) n ε

variable {σ}

lemma Match.count {w : Sigils} {t : Terrain l y} {n : ℕ} {ε : ℝ}
    (m : σ.Match t w n (ε/2))
    (q : ∀ {Z}, w.forget.slots ⊆ Z → ∀ P : t.venue.Pose Z, t.Allows w n P →
      |rk (D.rect t w P) - w.mass| ≤ ε/2 * w.mass) :
    σ.Count t w n ε := by
  intro Z hZ P hp Ω H h hΩ hH hh hh' d hd
  obtain ⟨g, g'⟩ := m hZ P hp Ω H h hΩ hH hh hh' d hd

  refine (abs_sub_le _ (rk (needle D t w P Ω h)) _).trans ?_
  have g₁ : |rk (σ.sample t w P d Ω h) - rk (needle D t w P Ω h)| ≤
      ε/2 * w.mass * max h 0 :=
    abs_sub_le_iff.mpr ⟨(sub_le_sub_left (rk_mono inf_le_right) _).trans g,
      (sub_le_sub_left (rk_mono inf_le_right) _).trans g'⟩
  have g₂ : |rk (needle D t w P Ω h) - w.mass * max h 0| ≤
      ε/2 * w.mass * max h 0 := by
    rw [needle_eq _ _ _ hh, rk_genTail_of_le hh, mul_comm, ← sub_mul, abs_mul,
      abs_of_nonneg (le_max_right h 0)]
    exact mul_le_mul_of_nonneg_right (q hZ P hp) (le_max_right ..)
  exact (add_le_add g₁ g₂).trans_eq (by ring)

open _root_.Topology

/-- If the poses are loud, the samples are counted. -/
lemma Valid.counted (h : σ.Valid) (hD : D.RankLaw)
    (hl : ∀ {I : Type} {U : UFrame I} {r : Station I l y} {A : Badges},
      r.Valid U A → ∀ n, ∀ᶠ i in U.f, ∀ x, r.Allows A n i x → r.Loud D ⊤ A i x) :
    σ.Counted := by
  intro I U T t z A v n ε he
  filter_upwards [h v n _ (half_pos he), hl v n,
    (v.lot ⊤).eventually (Metric.ball_mem_nhds _ (half_pos he))]
    with i m loud g
  apply m.count
  intro Z hZ P hp

  let w := A.withZoom (z i)
  have f : A.slots = w.forget.slots := by simp [w]
  have hz : A.slots ⊆ Z := f.symm ▸ hZ
  have hs : ∀ j ∈ w, j.1.slot ∈ A.slots := by
    rw [f]
    exact fun j hj => Finset.mem_image_of_mem Badge.slot (Finset.mem_image_of_mem Prod.fst hj)
  let r := Terrain.land T t z
  have ha : r.Allows A n i (P.restrict hz) :=
    (Terrain.land_allows ..).mpr ⟨hp.1.restrict hz,hp.2⟩
  have qm : r.quota ⊤ A i = w.mass := by
    rw [Station.quota_eq]
    change (⊤ : Reserve).mass A (Terrain.lens (z i)).micro * (T i).sched.weight A = _
    simp [w, Sigils.mass_withZoom, Schedule.weight]
  rw [← Terrain.rect_restrict _ _ _ _ hz hs]
  change |rk (r.cut D ⊤ A i (P.restrict hz)) - w.mass| ≤ ε/2 * w.mass
  rw [r.rk_cut _ _ _ hD _ (loud _ ha)]
  change r.lot ⊤ A i / r.quota ⊤ A i ∈ Metric.ball 1 (ε/2) at g
  rw [qm, Metric.mem_ball, Real.dist_eq, div_sub_one w.mass_pos.ne', abs_div,
    abs_of_pos w.mass_pos, div_lt_iff₀ w.mass_pos] at g
  exact g.le

end Sampler
end OAI.NumberTheory.Langlands.LatticeModifications.OZero
