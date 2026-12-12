module

public import OAI.NumberTheory.Transcendence.Deep.Tray.U
public import OAI.NumberTheory.Transcendence.Deep.Tray.Trunc

/-!
# Truncation of U

Decreasing the length parameter of U gives exactly the truncation.
Truncating the base simultaneously is also allowed.
-/

public section
namespace OAI.NumberTheory.Transcendence.Tray

open Function

variable {B B' T : Tray} {P P' : PLRing}
    {L L' K : ℕ∞} {f : B.res.Hom P} {f' : B'.res.Hom P'}

/-- U with decreased length is the truncation. -/
lemma U.shorter_isTrunc (le : L' ≤ L) (f : B.res.Hom P) :
    (shorter le f).IsTrunc L' :=
  Hom.isTrunc (level L' f)
    (shorter_lifts le (trunc_level _ _) _)
    (fun _ e => (shorter_cancel (f := f) le).mp e)

variable (b : B.Hom B') (p : P.Hom P') (h : p.comp f = f'.comp b.res)

lemma UData.pull_bijective_trunc (hb : b.IsTrunc K) (hp : p.IsIso)
    (ha : T.At K) : Bijective (fun d : UData f' T => d.pull b p h) := by
  constructor
  · intro d e he
    refine ext (hb.cancel.mp (congr_base he)) (fun a => ?_) (fun n => ?_)
    · obtain ⟨x, rfl⟩ := hp.ring_bijective.surjective a
      exact congr_x he x
    · obtain ⟨m, rfl⟩ := hp.map_bijective.surjective n
      exact congr_m he m
  · intro d
    let e : UData f' T := {
      base := hb.lift d.base ha
      residue := d.residue.comp (p.symm hp)
      comm := by
        apply PLRing.Hom.cancel_right
          (Hom.res_ring_surjective hb.f0_surjective)
          (Hom.res_map_surjective hb.map_surjective)
        rw [← Hom.comp_res, hb.lift_comp, PLRing.Hom.comp_assoc, ← h,
          PLRing.Hom.comp_assoc, ← PLRing.Hom.comp_assoc (p.symm hp),
          PLRing.Hom.symm_comp, PLRing.Hom.id_comp, d.comm]
      x a := d.x ((p.symm hp).ring a)
      m n := d.m ((p.symm hp).map n)
      red_x _ := d.red_x _
      red_m _ := d.red_m _
    }
    exact ⟨e, ext (hb.lift_comp d.base ha) (by simp [e]) (by simp [e])⟩

namespace U

/-- U with decreased length and with truncated base is the truncation. -/
lemma map_isTrunc (le : L' ≤ L) (b : B.Hom B') (p : P.Hom P')
    (h : p.comp f = f'.comp b.res)
    (hb : b.IsTrunc K) (hp : p.IsIso) (k : L' ≤ K) :
    (map le b p h).IsTrunc L' := by
  apply Hom.isTrunc (level L' f')
  · have ha := (B.U L f).trunc_level L'
    obtain ⟨d, hd⟩ := (UData.pull_bijective_trunc b p h hb hp (ha.mono k)).surjective
      ((data L f).map ((B.U L f).toTrunc L'))
    exact ⟨lift d ha, (generates L f).ext (by
      rw [UData.map_comp, map_data, ← UData.pull_map, lift_data]
      exact hd)⟩
  · intro g eg
    refine (generates L' f').ext ((UData.pull_bijective_trunc b p h hb hp
      ((level L' f').mono k)).injective ?_)
    rw [UData.map_id, UData.pull_map, ← map_data le, ← UData.map_comp, eg]

lemma map_isIso_trunc (hb : b.IsTrunc K) (hp : p.IsIso) (k : L ≤ K) :
    (map (le_refl L) b p h).IsIso :=
  (map_isTrunc le_rfl b p h hb hp k).isIso (level L f)

end U

lemma Hom.isTrunc_zero (ha : T.At 0) (φ : B.Hom T) :
    φ.IsTrunc 0 := by
  have := subsingleton_of_level_zero ha
  have hu (x : T.deg0) : IsUnit x := by
    rw [show x = 1 from GA.Piece.ext (Subsingleton.elim ..)]
    exact isUnit_one
  exact {
    level := ha
    surjective := fun _ => ⟨0, Subsingleton.elim ..⟩
    lifts := fun _ => ⟨0, zero_mem _, Subsingleton.elim ..⟩
    mem_EF := fun hi _ => by rw [nonpos_iff_eq_zero.mp hi]; simp
    strict := .of_trivial _ (fun _ => hu _) (fun _ => hu _)
  }

lemma Hom.IsTrunc.plus {b : B.Hom B'} (hb : b.IsTrunc K)
    (le : L' ≤ L) (k : L' ≤ K) : (b.plus le).IsTrunc L' := by
  by_cases hz : L' = 0
  · subst L'
    exact isTrunc_zero (B'.plus_level _) _
  · exact U.map_isTrunc le _ _ _ hb
      (hb.res_isIso ((Order.one_le_iff_ne_zero.mpr hz).trans k)) k

lemma Hom.IsTrunc.plus_isIso {b : B.Hom B'} (hb : b.IsTrunc K)
    (k : L ≤ K) : (b.plus (le_refl L)).IsIso :=
  (hb.plus le_rfl k).isIso (B.plus_level L)

end OAI.NumberTheory.Transcendence.Tray
