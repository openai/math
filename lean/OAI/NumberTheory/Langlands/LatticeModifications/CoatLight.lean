module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bulk
public import OAI.NumberTheory.Langlands.Length.EGap

/-!
# Normalized comparisons and scores

With lengths normalized so washes preserve them, we can compare assembly
lengths and ranks directly. We also give the score formula for assembly
ranks, useful e.g. in applying a convex hull property from the raw layer.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter
open scoped Ac Topology ENNReal

section
variable {C : Ac} [Abel C] {X Y : C}
variable (ℓ : Length C ℝ≥0∞)

theorem sq_pull_egap (q : Sq X Y) (S T : Sb Y) :
    ℓ.eGap (q.pull S) (q.pull T) = ℓ.eGap S T := by
  rw [q.pull_eq S, q.pull_eq T, ℓ.eGap_gc, q.hi.incl_monic.pull_push,
    ← ℓ.eGap_gc, q.proj_epic.push_pull]

theorem sq_rank_egap {Z T : C} {q : Sq X Y} {r : Sq Z T} {f g}
    (h : q.Square r f g) :
    ℓ.rk g = ℓ.eGap (f.push q.hi) r.lo := by
  change ℓ.sb g.range = _
  rw [← ℓ.eGap_bot, ← sq_pull_egap ℓ r, ← Mor.push_top, h.pull_push,
    r.pull_bot, q.pull_top, ℓ.eGap_sup_left _ le_rfl]

end

namespace Bulk

variable {I : Type} {U : UFrame I} {C D : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  [∀ i, Abel (D i)] [∀ i, Measured (D i)]
  (b : Bulk U C) (d : Bulk U D)
  [Serre.Available.{0}]

theorem tendsto_score (X Y Z T : b.plan.cat) (q : ∀ i, Sq (X.rep i) (Y.rep i))
    (r : ∀ i, Sq (Z.rep i) (T.rep i))
    (f : ∀ i, Mor (X.rep i) (Z.rep i)) {g}
    (h : (b.plan.sq X Y q).Square (b.plan.sq Z T r) (b.plan.map X Z f) g) :
    Tendsto (fun i => ENNReal.ofReal
      (b.factor i * gap ((f i).push (q i).hi) (r i).lo)) U.f
      (𝓝 ((elen b.plan.cat).rk g)) := by
  rw [sq_rank_egap _ h, ULPlan.sq_hi, ULPlan.sq_lo, ← ULPlan.sub_push]
  simp_rw [← b.gap_weight]
  exact b.plan.transfers.eGap ..

def Flat (s : I → ℝ) : Prop := ∀ᶠ i in U.f, d.factor i * s i = b.factor i

omit [Serre.Available] in
theorem Flat.rises {b : Bulk U C} {d : Bulk U D} {s} (h : b.Flat d s) :
    b.Rises d s :=
  ⟨1, h.mono fun i hi => by rw [one_mul]; exact hi.le⟩


namespace Rinse

variable {b d}

/-- Flat on a rinse. -/
def Level (p : b.Rinse d) : Prop := b.Flat d (fun i => (p.w i).scale)

variable {p s : b.Rinse d}

theorem Level.sb_down (h : p.Level) (T : Sb p.X) :
    (elen d.plan.cat).sb (p.down T) = (elen b.plan.cat).sb T := by
  obtain ⟨T,rfl⟩ := b.plan.sub_surjective _ T
  rw [p.down_sub, ← Length.eGap_bot, ← Length.eGap_bot,
    ← d.plan.sub_bot, ← b.plan.sub_bot]
  apply tendsto_nhds_unique (d.plan.transfers.eGap ..)
  apply (b.plan.transfers.eGap ..).congr'
  filter_upwards [show b.Flat d _ from h] with i hi
  rw [gap_weight, gap_weight, gap, gap, inf_bot_eq, inf_bot_eq, Sb.rk_bot, Sb.rk_bot,
    sub_zero, sub_zero, (p.w i).rk_apply, ← mul_assoc, hi]

theorem Level.len (h : p.Level) :
    elen d.plan.cat p.Y = elen b.plan.cat p.X := by
  simpa using h.sb_down ⊤

theorem Tracks.rk_le {f g} (h : p.Tracks s f g) (l : s.Level) :
    (elen d.plan.cat).rk g ≤ (elen b.plan.cat).rk f := by
  change (elen d.plan.cat).sb g.range ≤ (elen b.plan.cat).sb f.range
  rw [← l.sb_down]
  apply Length.sb_mono
  simpa using h ⊤

end Rinse
end Bulk

section
variable {C : Ac} [Abel C] [EMeasured C] {X Y Z : C} {f : Mor X Y} {g : Mor Y Z}

theorem exact_of_erank_ge (z : f ≫ₐ g = 0) (m : elen C Y ≠ ⊤)
    (h : elen C Y ≤ (elen C).rk f + (elen C).rk g) : ExactA f g := by
  have incl := Mor.range_le_ker_iff.mpr z
  rw [ExactA.iff_range]
  apply le_antisymm incl
  rw [← (elen_faithful C).eGap_eq_zero]
  apply nonpos_iff_eq_zero.mp
  rw [← ENNReal.add_le_add_iff_right m, zero_add]
  apply (add_le_add le_rfl h).trans
  rw [← add_assoc]
  change _ + (elen C).sb f.range + _ ≤ _
  have := (elen C).eGap_add_sb g.ker f.range
  rw [inf_eq_right.mpr incl] at this
  rw [this, Length.ker_add_rk]

end
end OAI.NumberTheory.Langlands.LatticeModifications
