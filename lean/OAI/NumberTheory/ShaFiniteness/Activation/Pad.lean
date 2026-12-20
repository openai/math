module

public import OAI.NumberTheory.ShaFiniteness.Activation.LedgeSize
public import OAI.NumberTheory.ShaFiniteness.Arch.Fresh
public import OAI.NumberTheory.ShaFiniteness.Direct.Simple
import OAI.NumberTheory.ShaFiniteness.Activation.Wedge

/-!
# The flag with Fekete floor attached
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits EC Pas Param Stage OAI.NumberTheory.HeckeWeil.AR Jets

lemma Blocks.Fits.add_sup {L : Type*} [RankLat L] [FlagTheory]
    {ι : Type} [Fintype ι] {b : Blocks L ι} {x y : F L}
    (hx : b.Fits x) (hy : b.Fits y) (s : ι → ℝ) :
    b.add (x ⊔ y) s = b.add x s ⊔ b.add y s := by
  refine (b.fits_add _ _).ext_restr ((b.fits_add _ _).sup (b.fits_add _ _)) (fun i => ?_)
  rw [(b.fits_add _ _).restr_sup (b.fits_add _ _)]
  simp [hx.restr_sup hy, shift_sup]

namespace Arch.Prepared

variable [FlagTheory.{1}] {E : Geo} {u : Param} {D : ActData E u} {s : ℝ}
    {S : Square D.script} {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} {J : ArchKit D.arena}
    {W : Workshop D s} {M : Type} {l : Layout u M}
    {N : ℕ} [NeZero N] {y z : F t.Cut}

variable (p : Prepared t m J W l N y z)



def padded (_p : Prepared t m J W l N y z) : F t.Cut := z ⊔ W.shelf t N


lemma simple_padded : Simple p.padded :=
  p.simple.sup ((t.blocks (W.bins N)).simple_flag _)

lemma cap_padded : InCap (-C0) C0 p.padded :=
  ⟨p.cap.1.trans le_sup_left, sup_le p.cap.2 (W.shelf_cap t N).2⟩

lemma recipe_padded : ∃ I : Finset ℕ, Disjoint I l.mark.bits ∧
    ∀ r, t.Recipe m I (cut p.padded r) := by
  obtain ⟨I,hI,hz⟩ := p.recipe_Z
  refine ⟨I,hI,fun r => ?_⟩
  rw [padded, cut_sup, Workshop.shelf, t.cut_offset]
  exact (hz r).sup (.proj (Op.good_blocks ..) (Op.pure_blocks ..) (Op.mask_idem _))

private lemma fresh_shelf (r) : t.Fresh W.probe (cut (W.shelf t N) r) := by
  rw [Workshop.shelf, t.cut_offset, ← Obj.Hom.map_top]
  exact Tape.Fresh.top.map (Op.rat_blocks ..) (.blocks ..) W.orth_fl.symm

lemma fresh_padded (r) : t.Fresh W.probe (cut p.padded r) := by
  rw [padded, cut_sup]
  exact ((p.fresh_Z _).sub _).sup (fresh_shelf _)

lemma close_padded : dist p.padded (clip y (-C0) C0) ≤ 1/u.L + fog u := by
  have h := dist_sup_left_le z (W.shelf t N) (anchor (-C0))
  rw [sup_eq_left.mpr p.cap.1] at h
  exact (dist_triangle ..).trans (add_le_add (h.trans (W.dist_shelf t N)) p.close)


lemma height_padded (hm : t.Calibrated m) :
    spread t.ht p.padded ≤ s * u.L ^ 4 := by
  refine le_trans ?_ p.height
  rw [p.simple_padded.spread_eq t.ht_bot p.cap_padded, p.simple.spread_eq t.ht_bot p.cap]
  apply add_le_add (le_refl _)
  refine MeasureTheory.integral_mono (p.simple_padded.integrableOn _)
    (p.simple.integrableOn _) (fun r => ?_)
  change t.ht (cut p.padded r) ≤ _
  rw [padded, cut_sup]
  have hz := (p.recipe_Z.choose_spec.2 r).small hm
  have hs : t.Cheap (cut (W.shelf t N) r) := by
    rw [Workshop.shelf, t.cut_offset, ← Obj.Hom.map_top]
    exact t.cheap_top.map (Op.good_blocks ..) (Op.cost_blocks ..).le
  refine (le_add_of_nonneg_left (hz.inf hs.small).ht_nonneg).trans ?_
  exact (t.ht_submodular hz hs.small).trans_eq (by rw [hs.ht, add_zero])

def padOffset := cadd p.padded (W.offset t N)

lemma padOffset_eq :
    p.padOffset = cadd z (W.offset t N) ⊔ W.rail t N := by
  let b := t.blocks (W.label N)
  have hz : b.Fits z := fun r => ((p.fresh_Z r).sub hpSnd).split _
  have hs : b.Fits (W.shelf t N) := fun r => (fresh_shelf r).split _
  unfold padOffset padded Workshop.rail
  change cadd _ (b.flag _) = cadd _ (b.flag _) ⊔ cadd _ (b.flag _)
  rw [← (hz.sup hs).add_eq_cadd, hz.add_sup hs, hz.add_eq_cadd, hs.add_eq_cadd]



lemma padOffset_le : p.padOffset ≤ shift (W.offset t N) C0 :=
  (cadd_mono p.cap_padded.2 le_rfl).trans_eq (anchor_cadd ..)

lemma padOffset_cap : InCap (-C0 + -r0) C0 p.padOffset := by
  have hr : InCap (-r0) 0 (W.offset t N) :=
    (t.blocks (W.label N)).mix_cap fun i =>
      ⟨anchor_mono (tilt_large i).le, anchor_mono (tilt_nonpos i)⟩
  simpa only [padOffset, add_zero] using Activation.cap_cadd p.cap_padded hr

end Arch.Prepared
end OAI.NumberTheory.ShaFiniteness
