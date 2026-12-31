module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Laws
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Epoch
import OAI.NumberTheory.Langlands.LatticeModifications.Mates
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Polarization and degree

Base positivity of `polar`, rear widths, wage volume identification.
These are horizontal computations, adding the fee and
invoking the vertical invariance supplied by the ledger.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open AG Wall

namespace Piece

variable (w)

lemma bright (b) : (w.rise b).Bright (w.palette b) := by
  refine Rise.bright_split _ _ fun i => ClockData.Bold.sum ?_ ?_
  · obtain ⟨j, hj⟩ := Finset.mem_image.mp i.2
    exact ⟨j, Badges.mem_atSlot.mpr hj⟩
  · intro j hj
    obtain ⟨mem, eq⟩ := Badges.mem_atSlot.mp hj
    have ok := (w.word b).strict j mem
    rw [eq] at ok
    exact (ClockData.Bold.ink ok.1 ok.2).smul ((w.word b).x j).width_pos

lemma partial_width (c : Bool) :
    (w.shape (fun _ _ => c)).PartialWidth (w.half _ c) := by
  intro i
  rcases (w.bright i.1 i.2).1 c with eq | prism
  · right
    exact fun j => congrFun eq (((w.rise i.1).arr (fun _ => c) i.2).panelEquiv j)
  · left
    exact prism

lemma volume_total (s) :
    w.volume = w.sigma * (w.shape s).volume (w.total s) := by
  symm
  unfold sigma Shape.volume
  rw [Fintype.prod_sigma, Fintype.prod_sigma, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [Word.volume]
  congr 1
  conv_rhs => rw [← Finset.prod_attach]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ClockData.lenRR, ClockData.vol_zero, map_one, div_one]
  let g := w.rise b
  let ink (i : w.Slots b) := (w.word b).pigment i
  apply Fintype.prod_equiv ((w.rise b).arr (s b) i).panelEquiv
  intro j
  change g.sumPair (g.split ink) (g.panel (s b) ⟨i, j⟩) ^
    (((w.rise b).shape (s b)).profile i).panelDim j /
    ((((w.rise b).shape (s b)).profile i).panelDim j).factorial = _
  have q := (w.rise b).panelDim (s b) ⟨i, j⟩
  rw [Rise.sumPair_split, q]
  rfl

end Piece

namespace Stamp

variable (d : Stamp w) (H : d.Header) (X : d.Rig) (hx : H.On X.cell)

lemma rear_width :
    w.right ∘ d.rattle.perm.symm = w.half w.rear true := by
  funext j
  exact congrFun ((d.diadem j.1.1).rattle_width (h := d.opens j.1.1) (w.palette j.1.1 true))
    ⟨j.1.2, j.2⟩

lemma polar_eq :
    d.polar H X hx = X.farm.hrz (w.total w.base) + X.farm.cl (H.fee X.cell hx w.right) := by
  rw [Piece.total_eq, map_add, add_assoc]
  rfl

variable (e : d.A.Epoch)

abbrev crop (b : d.A.bunker.Ledger) : X.farm.Crop := b.crop X

lemma gross :
    w.volume = w.sigma * (d.crop X e.ledger).gross (d.polar H X hx) := by
  have hon : (d.crop X e.ledger).Honest := e.paid.honest X
  have hor : (d.crop X e.ledger).gross (X.farm.hrz _) = _ := e.gross X (w.total w.base)
  rw [polar_eq, hon.gross_add_cl, hor, w.volume_total w.base]

lemma degree :
    w.volume = ∑ i, (d.column H X hx e.ledger).mass 0 i := by
  simp only [d.gross H X hx e, Farm.Crop.gross, Finset.mul_sum, Column.mass_zero]

include e

lemma weak (v : H.Valid) :
    d.polar H X hx ∈ X.farm.special.gd.weak := by
  unfold polar
  refine add_mem (e.armed.partialWidth X (w.partial_width false)) ?_
  refine v.weak X.cell hx ?_
  rw [rear_width]; exact w.partial_width true

lemma pull_polar (v : H.Valid) (Y : d.Rig) (a : X.Arrow Y) (hy : H.On Y.cell) :
    d.polar H Y hy = EPicR.pull a.transplant.map (d.polar H X hx) := by
  unfold polar
  refine Eq.trans (congrArg₂ (· + ·) (e.armed.pull_hrz a w.left).symm ?_) (map_add ..).symm
  exact v.right_trans e.body hx a.cell w.right

end Stamp
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
