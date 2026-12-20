module

public import OAI.NumberTheory.ShaAV.SF.Activation.Primer
public import OAI.NumberTheory.ShaAV.SF.Activation.Depth
public import OAI.NumberTheory.ShaFiniteness.FS.Mask
import OAI.NumberTheory.ShaFiniteness.Fee.ProbeBite
public import OAI.NumberTheory.ShaAV.SF.Activation.Operator

/- Modified from ShaFiniteness.Activation.Compile; see also credits in ShaFiniteness. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation.SceneV

open OAI.NumberTheory.RankCircuits EC Jets ParamV Stage OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)
variable (w : WorkshopV d (scale c.q)) (N : ℕ) [NeZero N]

def work (Z : c.Flag) := cadd Z (c.depth N)
def ramp := cadd (c.depth N) (c.offset w N)
def load (Z : c.Flag) := cadd (c.work N Z) (c.offset w N)
def printFlag (T : d.script.Bop) (Z : c.Flag) := unwarp (c.P.act T) (c.work N Z)

variable {c w} in
lemma Operator.unwarp_load {T : d.script.Bop} (h : c.Operator w T) (Z : c.Flag) :
    unwarp (c.P.act T) (c.load w N Z) = cadd (c.printFlag N T Z) (c.offset w N) := by
  rw [load, unwarp_cadd, h.unwarp_offset N]; rfl

abbrev Masked (x : c.Flag) := SimpleOn (c.S.masks c.slot) x

variable {c} in
lemma Masked.stock {x : c.Flag} (h : c.Masked x) : SimpleOn c.critical.stock x :=
  ⟨h.1, fun t => (FS.Mask.good (h.mem t)).can _⟩

lemma masked_offset : c.Masked (c.offset w N) := by
  refine ⟨c.simple_offset .., fun t => ?_⟩
  rw [cut_offset]
  exact FS.Mask.range (d.script.rat_lift (Op.rat_blocks ..))

lemma masked_depth : c.Masked (c.depth N) := by
  refine ⟨c.simple_depth .., fun t => ?_⟩
  rw [cut_depth]
  exact c.S.mask_suffix _ _

variable {c} in
lemma Masked.sum {x y : c.Flag} (hx : c.Masked x) (hy : c.Masked y) :
    c.Masked (cadd x y) :=
  hx.cadd hy (c.S.basis_masks _).toIsSublattice

variable {c} in
lemma Masked.push_act {x : c.Flag} (hx : c.Masked x) {T : d.script.Bop} (r : T.Rat) :
    c.Masked (warp (c.P.act T) x) :=
  hx.warp fun _ h => FS.Mask.map h r

lemma masked_ramp : c.Masked (c.ramp w N) :=
  (c.masked_depth N).sum (c.masked_offset w N)

lemma cap_ramp : InCap (-r0) (1/u.L) (c.ramp w N) := by
  simpa [ramp] using cap_cadd (c.cap_depth N) (c.cap_offset w N)

lemma fits_depth : (c.racks w N).Fits (c.depth N) :=
  c.fits_racks w N (c.fresh_depth N w)

lemma uncolored_suffix [PriceTheory] (I) (t) :
    c.Uncolored I c.l.mark.bits (c.S.suffix c.slot t) := by
  refine Uncolored.factor (fun g _ =>
    c.S.act_suffix _ _ (d.script.rat_lift (Op.rat_gate g))) (Fee.keep c.S.menu c.slot.val t)
    (fun Z => ?_)
  rw [inf_comm]
  exact c.S.len_suffix_inf _ _ _ ((c.S.good Z).resizes_view _)

lemma uncolored_depth [PriceTheory] (I) (t) : c.Uncolored I c.l.mark.bits (cut (c.depth N) t) := by
  rw [cut_depth]
  exact c.uncolored_suffix _ _

namespace Primer

variable {c w N} [PriceTheory] {J : ArchKitV d.arena} {Y Z : c.Flag}
variable (h : c.Primer w J N Y Z)
include h

lemma masked : c.Masked Z := ⟨h.simple,h.mask⟩

lemma masked_work : c.Masked (c.work N Z) := h.masked.sum (c.masked_depth _)

lemma masked_load : c.Masked (c.load w N Z) := h.masked_work.sum (c.masked_offset ..)

lemma masked_print {T : d.script.Bop} (r : T.Rat) : c.Masked (c.printFlag N T Z) :=
  h.masked_work.unwarp fun _ hx => FS.Mask.comap hx r

lemma cap_work : InCap (-(2*C0)) (2*C0) (c.work N Z) := by
  have hh := cap_cadd h.cap (c.cap_depth N)
  exact ⟨(anchor_mono (by norm_num [C0])).trans hh.1, hh.2.trans (anchor_mono (by money))⟩

lemma cap_load : InCap (-(2*C0) - r0) (2*C0) (c.load w N Z) := by
  simpa only [load, add_zero, sub_eq_add_neg] using cap_cadd h.cap_work (c.cap_offset w N)

lemma cap_print (T) : InCap (-(2*C0)) (2*C0) (c.printFlag N T Z) := h.cap_work.unwarp _

lemma fresh_work (t) : c.P.Fresh w.probe (cut (c.work N Z) t) := by
  have b := (c.P.basis_fresh w.probe).toIsSublattice
  exact (SimpleOn.cadd ⟨h.simple,h.fresh⟩ ⟨c.simple_depth _,c.fresh_depth _ w⟩ b).mem t

lemma clean_work (T : c.Tensor) :
    ∃ I : Finset ℕ, Disjoint I c.l.mark.bits ∧
      ∀ t, c.Uncolored I c.l.mark.bits (cut (c.work N Z) t) := by
  obtain ⟨I,d,z⟩ := h.clean
  refine ⟨I,d,?_⟩
  exact (SimpleOn.cadd ⟨h.simple,z⟩ ⟨c.simple_depth _,c.uncolored_depth _ I⟩
    (Uncolored.basis T d).toIsSublattice).mem

lemma load_ramp : c.load w N Z = cadd Z (c.ramp w N) := by
  have k := c.fits_racks w N h.fresh
  have l := c.fits_depth w N
  simpa only [load, ramp, work, offset, l.add_eq_cadd, (k.cadd l).add_eq_cadd]
    using (k.cadd_add_right l (tilt N)).symm

lemma load_depth : c.load w N Z = cadd (cadd Z (c.offset w N)) (c.depth N) := by
  have k := c.fits_racks w N h.fresh
  have l := c.fits_depth w N
  rw [load, work, cadd_comm Z, cadd_comm _ (c.depth N), offset, ← k.add_eq_cadd,
    l.cadd_add_right k, (l.cadd k).add_eq_cadd]

lemma path_load {s : SwitchV d.arena c.M} {X X' : d.script.Bop}
    (r : X.Rat) (p : ∀ σ, CloseV w J c.l s (X σ) (X' σ)) :
    gap (unwarp (c.P.act X) (c.load w N Z)) (unwarp (c.P.act X') (c.load w N Z)) ≤
      scale c.q / u.P ^ (2*A) := by
  rw [h.load_depth, unwarp_cadd, unwarp_cadd (c.P.act X'),
    c.unwarp_depth _ r, c.unwarp_depth _ (fun σ => (p σ).finalEligible.rat)]
  refine le_trans ?_ (h.paths s X X' p)
  suffices ∀ x y z : c.Flag, gap (cadd x z) (cadd y z) ≤ gap x y from this _ _ _
  intro x y z
  have l : cadd (x ⊓ y) z ≤ cadd x z ⊓ cadd y z :=
    le_inf (cadd_mono inf_le_left le_rfl) (cadd_mono inf_le_right le_rfl)
  have g := len_mono l
  rw [len_cadd] at g
  rw [gap_eq, gap_eq x, len_cadd]
  linarith only [g]

end Primer
end OAI.NumberTheory.ShaFiniteness.Activation.SceneV
