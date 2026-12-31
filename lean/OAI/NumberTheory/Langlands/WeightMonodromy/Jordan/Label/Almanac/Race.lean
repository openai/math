module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac.Climate
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac.Calendar
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.BaseBoard
import OAI.NumberTheory.Langlands.RelA.Rank
import OAI.NumberTheory.Langlands.SplitFinite

/-!
# Low matches and racing both scales
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac

open Voyage Real
open GField Incidence Restr

variable {K : GField} {r : Request K K}
variable {C : Ac.{0}} [Abel C] [Measured C] {d : Diagram C r.V r.A K.G} {v : r.V}
variable {b : Base} {s : FieldAt b} {P : Plan s} {t : ℕ} {H M : ℝ}

private lemma spans {ι : Type} [Finite ι] {X : C} {L : Layout X ι} {A : ι → Sb X}
    (h : L.Supported A) :
    (len C).Spans A (L.defect (len C)) := by
  intro U hu
  have : Fintype ι := Fintype.ofFinite _
  let R := L.pack.flip
  have fill : ⊤ ≤ R.push U := by
    rw [← L.split.sup_block]
    exact Finset.sup_le fun i _ => (h i).trans (R.push_mono (hu i))
  have le : R.rank (len C) ≤ (len C).sb U :=
    sub_le_iff_le_add.mpr (((len C).sb_mono (le_top.trans fill)).trans (R.len_push_le ..))
  have defeq : L.defect (len C) = R.defect (len C) :=
    (L.pack.defect_flip _).symm
  rw [defeq]
  exact (sub_le_sub_left le _).trans (R.src_le_defect _)

variable [Sparse.PackingAPI] {B : FieldAt b} {Q : Plan B}

/-- Run both scales on the rail. The conclusion includes a free choice
of length realizing the final normalization, to allow rescaling the panel. -/
theorem race (breeze : Breeze)
    (c : Climate r d v) (j : Rail r.A) (addr : r.world.addr v = some j.a)
    (small : Ready r d v P t j.h M) (big : Ready r d v Q (2^t) j.H M)
    (scale_sep : Y b t ≤ T (2^t)) (le : s.K ≤ B.K) :
    ∃ u : ℝ, 0 < u ∧ ∀ ℓ : Length C ℝ, (∀ X, ℓ X = u⁻¹ * len C X) →
      Nonempty (DD ℓ (P.link Q le) ((t : ℝ)^100)⁻¹ (((2^t : ℕ) : ℝ)^100)⁻¹) := by
  let p := small.p.scale
  let q := big.p.scale
  have depth := neg_le_neg (T_mono (big_ge t))
  obtain ⟨large, hlarge⟩ := big.hull c le_rfl _ j.width_big
  choose strip hstrip using fun i => small.hull c depth _ (j.width_strip i)
  refine breeze c.sky (P.link Q le) {
    rail := j
    addr := addr
    floor := -T (2^t)
    c₁ := small.p.course depth
    c₂ := big.p.course le_rfl
    order := ?_
    sep := p.separates q (big_ge t) scale_sep
    thick := p.thick_one.trans c.tall
    large := large
    strip := strip
    late := fun _ _ hl hl' _ hm =>
      ⟨big.p.full hm.1, big.p.cross_match small.p hl hl' hm⟩
    low := ?_
  } _ _ p.tol q.tol
  · change q.dial.γ ≤ p.dial.γ
    rw [p.γ, q.γ]
    exact inv_anti₀ p.r_pos (R_mono (big_ge t))
  · intro l l' g hm
    refine ⟨_, (spans (hlarge l).represents.supported).mono ?_, (hlarge l).represents.le,
      fun i a => Mor.sends_iff_push.mpr ?_⟩
    · refine (hlarge l).defect.trans ?_
      change width j.big / _ ≤ q.dial.γ * j.H
      rw [j.width_big, q.γ, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_left q.pos.le q.r_pos
        (q.r_le.trans (le_self_pow₀ q.T_one (by decide)))
    · refine le_trans ?_ ((hstrip i l').represents.le (g a))
      rw [hm.2 a]
      exact c.valid.pool_shrink v (j.strip_le_big i) (j.strip_nonneg i) M b.K big.p.le le a.1

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac
