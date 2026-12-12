module

public import OAI.NumberTheory.Transcendence.Deep.Tray.UResidue

/-!
# Universal tray on units log

For this input, the log is trivial on U as well.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tray.U

open Function

variable {B : Tray} {P : PLRing}

private lemma to_units (hp : ∀ m, IsUnit (P.α m)) :
    ∃ φ : P.Hom (Prelog.units P.A).bundle, φ.log.IsStrict ∧ Bijective φ.ring := by
  let q : P.M →* P.Aˣ := {
    toFun m := (hp m).unit
    map_one' := Units.ext (map_one _)
    map_mul' x y := Units.ext (map_mul P.α x y) }
  let φ : P.Hom (Prelog.units P.A).bundle :=
    ⟨.id _, { map := q, comm := fun _ => rfl }⟩
  exact ⟨φ, .of_trivial _ hp (fun m => m.isUnit), bijective_id⟩

public section

variable {L : ℕ∞}

lemma residue_ring_bijective_units (f : B.res.Hom P) (h : 1 ≤ L)
    (hp : ∀ m, IsUnit (P.α m)) : Bijective (residue L f).ring := by
  obtain ⟨φ, hs, hb⟩ := to_units hp
  exact (residue_logification_of_strict f h (Prelog.units_isLog P.A)
    (inferInstanceAs (IsCancelMul P.Aˣ)) hs hb).2

variable (L)

lemma residue_ring_surjective_units (f : B.res.Hom P)
    (hp : ∀ m, IsUnit (P.α m)) : Surjective (residue L f).ring := by
  rcases eq_zero_or_pos L with rfl|h
  · intro x
    obtain ⟨x, rfl⟩ := (B.U 0 f).red_ring_surjective x
    have : x = 0 := GA.Piece.ext ((level 0 f).eq_zero (i := 0) le_rfl (by simp))
    exact ⟨0, by simp [this]⟩
  exact (residue_ring_bijective_units f (Order.one_le_iff_ne_zero.mpr h.ne') hp).surjective

lemma units_log (f : B.res.Hom P) (hp : ∀ m, IsUnit (P.α m))
    (m : (B.U L f).log.M) : IsUnit ((B.U L f).log.α m) := by
  rcases eq_zero_or_pos L with rfl|h
  · convert isUnit_one
    apply sub_eq_zero.mp
    exact GA.Piece.ext ((level 0 f).eq_zero (i := 0) le_rfl (by simp))
  obtain ⟨φ, hs, hb⟩ := to_units hp
  obtain ⟨j, hj⟩ := exists_residueLift f (Order.one_le_iff_ne_zero.mpr h.ne') (Prelog.units_isLog P.A)
    (inferInstanceAs (IsCancelMul P.Aˣ)) φ
  have iso := isIso_of_residue (Prelog.units_isLog P.A) hj hs hb
  apply (B.U L f).red_ring_isUnit
  rw [← (B.U L f).red.comm, ← j.symm_ring_apply iso ((B.U L f).res.α _)]
  apply IsUnit.map
  rw [← j.comm]
  exact Units.isUnit _

end
end OAI.NumberTheory.Transcendence.Tray.U
