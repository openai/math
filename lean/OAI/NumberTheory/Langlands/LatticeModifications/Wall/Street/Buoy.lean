module

import OAI.NumberTheory.Langlands.ValuationFraction

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Dock.Exit
public import OAI.NumberTheory.Langlands.LatticeModifications.Shore
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sonar
import OAI.NumberTheory.Langlands.LatticeModifications.TagsResidue
import OAI.NumberTheory.Langlands.LatticeModifications.Tags.WittDepth

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

open Mosaic Polygon Profile
variable {F : FieldOver R.toGround} {D : ℝ} {r : F.ring}

structure Buoy (D : ℝ) (r : F.ring) : Prop where
  nz : r ≠ 0
  log : D = -Real.log ‖r‖
  pos : 0 < D

namespace Buoy
variable (b : Buoy D r)

abbrev dock : Dock R.p F.ring :=
  ⟨r, ⟨F.beach D, F.ashore D, Ideal.Quotient.mk_surjective, fun x => by
    rw [b.log]; exact F.ashore_zero _ b.nz x⟩⟩

include b

lemma red : F.residue b.dock.r = 0 := by
  have hd := b.pos
  rw [b.log, neg_pos] at hd
  exact F.residue_eq_zero.mpr ((Real.log_neg_iff (norm_pos_iff.mpr b.nz)).mp hd)

lemma reflects (x : F.ring) (h : F.residue x = 0) : ∃ n : ℕ, b.dock.r ∣ x^n := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr b.nz) (F.residue_eq_zero.mp h)
  exact ⟨n, unitBall.dvd_iff_norm_le.mpr ((norm_pow _ _).trans_le hn.le)⟩

abbrev enter (F : FieldOver R.toGround) (D : ℝ) :=
  algebraMap (F.beach D) (F.spume D)

open _root_.OAI.NumberTheory.Langlands.Witt

lemma red_surge : ∃ f : F.spume D →+* Laurent R.p R.k,
    f.comp (F.surge D) = F.residueFrame ∧
    f.comp (enter F D) = Laurent.of.comp (b.dock.special F.residue.toRingHom b.red) := by
  have kills : ∀ x ∈ F.depth D, F.residueFrame x = 0 := by
    intro x hx
    rw [FieldOver.residueFrame, RingHom.comp_apply, red_eq_zero_depth b.pos hx, map_zero]
  refine ⟨Ideal.Quotient.lift _ _ kills,rfl, RingHom.ext fun x => ?_⟩
  obtain ⟨x,rfl⟩ := b.dock.fund.surj x
  change F.residueFrame (Frame.of (Laurent.of x)) = Laurent.of
    (b.dock.special _ b.red (b.dock.pay x))
  rw [F.residueFrame_of, Laurent.map_of, Dock.special_pay]

lemma frob_surge : ∃ f : F.spume D →+* F.spume D,
    f.comp (F.surge D) = (F.surge D).comp Frame.frob.toRingHom ∧
    f.comp (enter F D) = (enter F D).comp b.dock.F := by
  let g := (F.surge D).comp Frame.frob.toRingHom
  have h : D ≤ R.p * D :=
    le_mul_of_one_le_left b.pos.le (Nat.one_le_cast.mpr (Fact.out : R.p.Prime).one_le)
  have kills : ∀ x ∈ F.depth D, g x = 0 :=
    fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr
      (F.depth_anti h (Tags.frob_mem_depth.mpr hx))
  refine ⟨Ideal.Quotient.lift _ _ kills,rfl, RingHom.ext fun x => ?_⟩
  obtain ⟨x,rfl⟩ := b.dock.fund.surj x
  change F.surge D (Frame.frob (algebraMap F.W F.Frame x)) = enter F D (b.dock.F (b.dock.pay x))
  rw [Frame.frob_algebraMap, Dock.F_pay]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Buoy
