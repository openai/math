module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Rehearse
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Blade
import OAI.NumberTheory.Langlands.Cyc.Chamber.Roots
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic

/-!
# Canvas rehearsal for blade
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot

open FieldSetup Rates
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
variable {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [GenericKit.{0}]

open BLine Cyc Filter Scope.Quake

variable {L : Lot S} {n : ℕ} [Fr.API p] [Digit.ShellAPI]

omit [GenericKit] in
lemma Lot.Ready.blade (hl : L.Ready l a n) (hk : l.Kinematics) (law : l.FamilyLaw) :
    ∀ᶠ k in atTop, ∀ {target t δ D} (H : Chamber (Cyc.base p 0) target t δ D)
      (s : Study (Cyc.K p)), H.openSet ⊆ s.region → s.RegOn H.openSet id →
      ∀ τ (c : Canvas l a L n H τ),
        ∃ routes : Cyc.K p → Routes L.Jobs p,
          (∀ A ≥ 0, BladeOn L.Jobs s H.openSet A routes) ∧
          ∀ z : H.Point,
            let h := H.width (pt z.1)
            ∀ {τ'} (P : Pose (a.play l τ')), Pose.Seen (k*h) (c.pose z) P →
              BladeSight L.Jobs h (routes z.1) (L.song P) := by
  have : ∃ B > (0:ℝ), ∀ i, (L.Jobs i).amp * (L.Jobs i).m.M ^ 50 ≤ B := by
    apply Filter.Eventually.exists (f := atTop)
    exact (eventually_gt_atTop _).and
      (eventually_all.mpr (fun i => eventually_ge_atTop _))
  obtain ⟨B,hb,high⟩ := this
  filter_upwards [hl.rehearse hk law B hb] with k h
  intro target t δ D H s sub reg τ c
  obtain ⟨r,hr,hsee⟩ := h H s (H.root_regular s sub reg) c
  refine ⟨r,hr,?_⟩
  rintro z h τ' P hp
  specialize hsee z P hp
  refine ⟨fun i j => (hsee i j).2.1,fun i j => (hsee i j).2.2,?_⟩
  intro i j
  apply (hsee i j).1.mono
  rw [Micro.long, ← mul_assoc]
  obtain ⟨_,pos,_,bounds⟩ := H.bounded
  exact mul_le_mul_of_nonneg_right (high i) (pos.trans (bounds _ z.2).1).le

end OAI.NumberTheory.Langlands.LatticeModifications.Slot
