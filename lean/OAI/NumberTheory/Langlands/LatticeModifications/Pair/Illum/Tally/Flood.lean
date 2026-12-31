module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Tally
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Track
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Perspective
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Doorway
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.East
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabOps
import OAI.NumberTheory.Langlands.Price.CompareBasic

/-!
# Tallies light on arbitrary apertures
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT DG Lab

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
variable {κ : TFun N f.K} {c : Seal.Mode}

lemma Tally.lit [GridAPI] {e : Spool f U}
    {O : Objective (f.years I) U F m} {d : ℕ}
    (s : Routes O d) {α : Focus O} (v : Perspective α)
    {χ : O.C → ℂ} (h : Tally α χ)
    (k : Mount e α) (r : Lens α) {a : O.Scope} (op : a.Open) :
    Deal.Lit (f.bank U) (k.hall r op) χ := by
  let y := Plate.height d
  have yp : 0 < y := Plate.height_pos d
  obtain ⟨p,hp⟩ := (Plate.here d).get
  obtain ⟨x,c,l⟩ := op.some
  obtain ⟨q,pos⟩ := exists_qpos O.L
  obtain ⟨w,b,t,lab⟩ := s.head.surj q
  have wp : O.head.pos w b := by unfold Heading.pos; rw [lab]; exact pos
  have live := s.head.live_of_pos t wp
  obtain ⟨u⟩ := s.tracks (s.head.bright l.live).1.supports live (a := c)
  have safe := (u.safe s op l live).on p
  have paid : u.price y ∈ O.L.tube := by
    rw [Beamlet.price,radial_price,u.dir,lab]
    simpa [mem_tube] using Hub.ray_mem_tube pos (by exact_mod_cast yp : (0:ℝ)<y)
  have fit := v.fits _ r safe ⟨y,yp,hp,paid,(Price.Close.refl _).mono (by norm_num)⟩
  have protect := h k op r paid fit
  obtain ⟨L,t,c⟩ := protect.cap
  exact ⟨_,(k.setup r op).good fit,_,protect.pay t c⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
