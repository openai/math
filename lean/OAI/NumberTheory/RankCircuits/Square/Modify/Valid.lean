/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.Modify.Portal
public import OAI.NumberTheory.RankCircuits.HX.Bar

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

namespace Portal

variable {G : Scale} {κH : HX.Sig G} {H : HX G κH} {X Y Z X' Y' Z' : H.Obj}
  {s : Obs G}
variable [H.Rolls] {B : G.R}

/-- Middle-lattice quotient portal. -/
structure Valid (P : Portal X X') (B : G.R) : Prop where
  injective : P.i.Injective
  suffix_le : X.rollIm B ≤ P.lattice
  surjective : P.j.Surjective
  ker : P.j.ker = P.src.rollIm B

namespace Valid

variable {P : Portal X X'} (h : P.Valid B)
include h

theorem image_ker : P.i.image P.j.ker = P.lattice.roll B := by
  rw [h.ker, Hom.image_rollIm]

theorem dim_roll_send (U : X.Sub) (t : G.R) :
    ((P.send U).roll t).dim = ((P.cross U).roll t).leak (P.lattice.roll B) := by
  rw [send, ← Hom.image_roll, ← Sub.leak_bot, Hom.leak_image,
    ← P.image_preimage, ← Hom.image_roll, ← h.image_ker, Hom.leak_image,
    h.injective.preimage_image]
  rfl

variable {U : X.Sub} {t m n : G.R}

theorem ker_le (x : X.Free (2 * B) n) (ht : t ≤ B) :
    X.rollKer t ≤ P.lattice := by
  rw [x.ker]
  exact (X.rollIm_anti (by cash : B ≤ 2*B - t)).trans h.suffix_le

variable (x : X.Free (2 * B) n) (u : U.Free (2 * B) m)
include x u

theorem roll_cross (ht : t ≤ B) :
    (P.cross U).roll t = U ⊓ P.lattice.roll t := by
  have e := U.roll_inf_back (P.lattice.roll t) t
  rw [P.lattice.back_roll,sup_eq_right.mpr (h.ker_le x ht),
    ← u.inf_rollIm x, inf_assoc, inf_of_le_right (P.lattice.roll_le_rollIm t)] at e
  exact e

theorem dim_roll_cross (ht : t ≤ B) :
    ((P.cross U).roll t).dim = (P.cross U).dim - max t 0 * m := by
  rw [Sub.dim_roll,cross,inf_assoc,inf_of_le_right (h.ker_le x ht),
    ← Sub.depth_ker,u.depth]
  rw [min_eq_left (by cash [x.nonneg])]

/-- Free subspaces give free slices. -/
theorem free_send : (P.send U).Free B m := by
  have nB : 0 ≤ B := by cash [x.nonneg]
  refine ⟨nB, fun t => ?_⟩
  rw [h.dim_roll_send,Sub.leak]
  rcases le_total t B with ht|ht
  · have e : (P.cross U).roll t ⊓ P.lattice.roll B = (P.cross U).roll B := by
      rw [h.roll_cross x u ht,h.roll_cross x u le_rfl,
        inf_assoc,inf_of_le_right (P.lattice.roll_anti ht)]
    rw [e,h.dim_roll_cross x u ht,h.dim_roll_cross x u le_rfl]
    cash
  · rw [inf_of_le_left
      ((Sub.roll_mono t (show P.cross U ≤ P.lattice from inf_le_right)).trans
        (P.lattice.roll_anti ht))]
    cash

end Valid

/-- Exact index change for nested lattices. -/
theorem Maps.leak_range {P : Portal X X'} {Q : Portal X Y'} {g}
    (hg : Q.Maps P (Hom.id X) g)
    (hp : P.Valid B) (hq : Q.Valid B)
    (U : X.Sub) :
    (P.send U).leak g.range = (P.cross U).dim - (Q.cross U).dim := by
  have ident (V : X.Sub) : (Hom.id X).image V = V := by ext; simp [hx_mem]
  have hqp : Q.lattice ≤ P.lattice := by
    simpa [ident] using hg.lattice
  have er : g.range = P.send Q.lattice := by
    have e := hg.send_image hp.injective (Q.cross ⊤) inf_le_right
    rw [Q.send_cross,Q.send_top hq.surjective] at e
    simpa [cross,ident] using e.symm
  have hker : P.i.image P.j.ker ≤ Q.lattice := by
    rw [hp.image_ker]
    exact (P.lattice.roll_le_rollIm B).trans hq.suffix_le
  rw [er,P.leak_send_eq U _ hker,Sub.leak,cross,inf_assoc,
    inf_of_le_right hqp]
  rfl
end Portal
end OAI.NumberTheory.RankCircuits.Square
