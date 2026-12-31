module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.Reading
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.Decoder.ReadProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.BadgeEquiv

/-!
# Gimbal activation
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open Wall Shape Rotor

@[scoped instance]
theorem gimbalAPI (R : Roster) : GimbalAPI R := by
  constructor
  intro _ S r m O D p
  have h {A : R.Alg} [PerfectRing A R.p] (c : Badge r.dst A) :
      r.Halo c (m.badgeEquiv.symm c) :=
    m.halo_iff.mpr (m.badgeEquiv.apply_symm_apply c).symm
  refine Decoder.reads ⟨fun {_ _} c => m.badgeEquiv.symm c, @h,
    fun {_ _} => m.badgeEquiv.symm.surjective, ?_, ?_, ?_⟩ p
  · intro A B _ _ c f
    exact (m.badgeEquiv.eq_symm_apply).mpr
      (m.halo_iff.mp ((h c).push_map f)).symm
  · intro A _ c j
    exact (m.badgeEquiv.symm_apply_eq).mpr
      (m.halo_iff.mp ((h c).push_smul j))
  · intro A _ c a ha
    apply m.badgeEquiv.symm_apply_eq.mpr
    have b := (h c).push_act _ (r.symm.zero_fits ha c.data)
    refine Eq.trans ?_ (m.halo_iff.mp b)
    congr 1
    have e := congrArg (r.symm.matrix ⊤).app (h c).matrix
    rw [r.matrix_left] at e
    rw [← e, r.actor_right]

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
