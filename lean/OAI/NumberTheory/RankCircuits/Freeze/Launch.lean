module

public import OAI.NumberTheory.RankCircuits.Freeze.Phonic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX Crystal.Deck Tunnel Harp Dynamo Hearth VF St

set_option synthInstance.maxSize 4096

variable {g : Scale} {z : Archive} {s : Slot}

variable [PlaceAPI]
variable [Rails]
variable [z.Ukulele] [z.Printer] [z.Airtime]
variable [z.Weld] [z.RichHarp]

set_option linter.unusedSectionVars false
variable [SQ.Passage]

namespace Cruise
variable (R : Cruise z)

def target (p : Pano z) := R.C.high (R.showboat p)

theorem supply (g : z.Gobo (Archive.actorTag z.E) z.seed) :
    ∃ X : Snapshot → CargoFlag z, Legal X ∧
      ∀ p : Pano z, Reserves (R.target (keepsake p)) (X (snapfilm _ p)) := by
  obtain ⟨X,l,h⟩ := Film.stocking g R.h R.C
    (fun i => both R.C.duet (R.clocks (printout _ i))) (fun i => R.tack (printout _ i))
    (by unfold clocks; legal) (by unfold tack; legal)
  exact ⟨X,l,fun p => h _⟩

namespace Presto
variable {R} (h : R.Presto)
include h

omit h in
private theorem flipped (R : Cruise z) (p : Pano z) : R.showboat p = R.phon p.swap := by
  unfold Cruise.phon pan
  simp only [↓reduceIte]
  congr 1; standardize; rw [Panel.swap_swap]

private theorem pocket_plates {p : Dome z.E} {q} (k : Near p q) :
    let x := R.showboat (keepsake (inset p))
    R.C.PlatesAt x (fun i => q.swap.price (Pi.single i 1)) ∧ x.d (R.track (std q.swap)) ≺ 1 := by
  let Q : Panel (Port z.E) := ⟨q.a,q.b,q.c.block 1⟩
  have b : Near (inset p) Q :=
    k.map' (y:=inset p) (fun p => ⟨p.a,p.b,p.c.block 1⟩)
      (by apply Continuous.continuousAt; fun_prop) (by standardize; rfl)
  have a := (keepsake_near b).pan_swap
  rw [flipped,track,show inset (std q.swap) = std Q.swap by standardize; rfl]
  refine ⟨?_,h.phon_mirror.near a⟩
  intro i t j
  have e : Q.swap.price (pixelVector z.E (Pi.single i 1)) = q.swap.price (Pi.single i 1) := by
    have v : (fun l => (((Pi.single i 1 : Dot z.E → ℤ) l : ℤ):ℝ)) = Pi.single i 1 := by
      ext; simp [Pi.single_apply]
    simp [pixelVector,v,Q,Panel.price,Panel.swap,SPD.mat_block]
  dsimp only
  rw [← e]
  exact (((h.phonic j (by simp)).matches_price a.ns).trans
    (Mine.nearby (a.pan_price (near_std _)) _)).le

variable (w : Turntable z)
include w

private theorem bookable {p : Pano z} (a : NS p) :
    ∃ cost, 0 ≤ cost ∧ Oiled (R.target p) cost := by
  obtain ⟨q,k⟩ := a.pan_swap
  let J i := q.price (pixelVector z.E (Pi.single i 1))
  refine ⟨2^z.E.r * ∑ i, J i, mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => Panel.price_nonneg ..)),
    (w.rough R.C (J:=J) (h.embark a) ?_).oiled⟩
  intro i t j
  rw [flipped]
  exact (((h.phonic j (by simp)).matches_price k.ns).trans
    (Mine.nearby (k.pan_price (near_std _)) _)).le

private theorem rough {p : Dome z.E} {q} (k : Near p q) :
    Oiled (R.target (keepsake (inset p))) (2^z.E.r * q.charge) := by
  have a := h.embark (keepsake_ns (inset_ns k.ns))
  rw [target,q.charge_sum]
  exact (w.rough R.C a ((h.pocket_plates k).1)).oiled

private theorem sharp {p : Dome z.E} {q} (k : Near p q) (d : p.Diagonal) :
    Oiled (R.target (keepsake (inset p))) q.charge := by
  have a := h.embark (keepsake_ns (inset_ns k.ns))
  have e := (w.sharp R.C h.album q.swap (k.pan_diagonal d).swap a
    (h.pocket_plates k).2 ((h.pocket_plates k).1)).oiled
  rwa [Panel.swap_swap] at e

theorem manifest (supply : ∃ X : Snapshot → CargoFlag z, Legal X ∧
    ∀ p : Pano z, Reserves (R.target (keepsake p)) (X (snapfilm _ p))) :
    R.Manifest := by
  obtain ⟨X,l,s⟩ := supply
  refine ⟨X,l,?_,?_,?_⟩
  · intro p a
    obtain ⟨_,n,o⟩ := h.bookable w (keepsake_ns a)
    obtain ⟨_,r,x,b,k⟩ := s p _ n o
    exact h.stage_raw (keepsake_ns a) r b k
  · rintro p ⟨q,k⟩
    apply (s _ _ (mul_nonneg (by positivity) (Panel.charge_nonneg _)) (h.rough w k)).1.trans
    have i : Near ((2:ℝˢ)^z.E.r * p.charge) ((2:ℝ)^z.E.r * q.charge) :=
      k.pan_charge.map' (fun x => (2:ℝ)^z.E.r * x) (by fun_prop) (by standardize; rfl)
    exact (Mine.nearby i _).symm.le
  · rintro p ⟨q,k⟩ d
    exact (s _ _ q.charge_nonneg (h.sharp w k d)).1.trans (Mine.nearby k.pan_charge _).symm.le

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Cruise.Presto
