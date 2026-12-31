module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Lens

/-!
# Successful lines at one stage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

namespace Lens

variable {X S : GradeSys} {G : Type} {H : ℝ} {B : Shares}

lemma target_mass (L : Lens X S G H) : S.mass = 1 := by
  have := (L.plain.copy 1).rk_apply ⊤
  rw [map_top (L.plain.copy 1).toBoundedLatticeHom, GradeSys.rk_top, GradeSys.rk_top,
    L.plain.scale, L.mass, mul_one] at this
  exact this

structure Fit (L : Lens X S G H) (M : Line G H B) (w : PosReal) (ε : ℝ) : Prop where
  safe : L.Safe M w
  miss : (L.patch M).miss w ≤ ε

end Lens

open Filter

variable {I : Type*} {U : UFrame I} {X S : GradeSeq U}
variable {G : I → Type} {H : I → ℝ} {B : Batch U}

theorem LensSeq.full_of_fit (L : LensSeq X S G H) (M : Route G H B)
    (w : I → PosReal) {ε : I → ℝ} (hε : Tendsto ε U.f (nhds 0))
    (h : ∀ᶠ i in U.f, (L.lens i).Fit (M i) (w i) (ε i)) : L.Full M w := by
  refine ⟨h.mono fun i hi => hi.safe, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hε
    ?_ (h.mono fun i hi => hi.miss)
  refine .of_forall fun i => sub_nonneg.mpr ?_
  rw [← (S.sys i).rk_top (w i)]
  exact rk_mono le_top

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
