module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.CellPresentations
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.DirectSums
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Admissibility

/-!
# Printing

Proof of the foil-PP bridge. Includes closure of splices in the printed
locus, adapting JetCost.Splice, using OperatorBounds.Valid analogous to OperatorBounds.Residue.
-/

public section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
open OAI.NumberTheory.Transcendence.Schanuel Presentation ThermalPrice ShiftedLattice Circuit
open scoped Matrix

variable {ι : Type} {b : ChargeScale ι} [OperatorBounds]
variable {s : ι → Side} {p : ∀ i, Thermal (b.t i)}
local notation "F" => PriceSystem.arch b s p
local notation "Raw" => Cell (b.env s p)

variable {X Y : ThermalReg b.climate}

lemma Printed.valid {x : Raw X} (h : Printed x) : AmbientLattice.Valid .good (label x) := h

lemma Printed.hall {x : Raw X} (h : Printed x) : ∃ a : Hall F (cooled X), a.toCell = x := by
  apply Zone.mem_range_toCell.mpr
  exact subset_closure h

lemma printed_origin (X : ThermalReg b.climate) : Printed (cellO (b.env s p) X) :=
  good_zeroPt F (cooled X)

lemma Printed.tensor {x : Raw X} {y : Raw Y} (hx : Printed x) (hy : Printed y) :
    Printed (x ⊠ y) := by
  obtain ⟨a,rfl⟩ := hx.hall
  obtain ⟨c,rfl⟩ := hy.hall
  rw [← Zone.toCell_pack]
  exact Hall.good_pack a c hx hy

lemma Printed.join {x y : Raw X} (hx : Printed x) (hy : Printed y) : Printed (x ⊔ y) :=
  hx.valid.sup hy.valid

variable {M : PMat Y X} {x : Cell (b.env s p) X} {y : Cell (b.env s p) Y}

lemma Printed.pushes (hx : Printed x) (h : Pushes x y M) : Printed y := by
  rw [Printed,label,← h.push]
  exact (hx.valid.rescale h.peer.fits).push _ M h.surj InMats.top

lemma Printed.spilled (hx : Printed x) (hy : Printed y) (hm : Easy X Y M) :
    Printed (spill x y M) := by
  rw [Printed,label,hm.spill_val]
  exact (hx.valid.rescale hm.peer.fits).merge hy.valid M InMats.top

lemma Printed.cropped (hx : Printed x) (hy : Printed y) (hm : Easy X Y M) :
    Printed (crop x y M) := by
  rw [Printed,label,hm.crop_val]
  exact hx.valid.guardAlong (hy.valid.rescale hm.peer.back) M InMats.top

variable {J : Type} [Fintype J]

section
variable {T : J → ThermalReg b.climate} {m : ∀ j, PMat Y (T j)}
  {u : ∀ j, Cell (b.env s p) (T j)}

lemma Splice.printed (h : Splice y u m) (hu : ∀ j, Printed (u j)) :
    Printed y := by
  obtain ⟨z,g,hz⟩ : ∃ z, Splice z u m ∧ Printed z := by
    refine alter (fun u => ∃ z, Splice z u m ∧ Printed z)
      ⟨_,h.cleave.origin,printed_origin _⟩ ?_
    rintro j a c e f k ⟨z,g,hz⟩
    have ha : Printed (a j) := e.symm ▸ printed_origin _
    have hc : Printed (c j) := f.symm ▸ hu j
    have up := g.rise (x' := fun i => a i ⊔ c i) j le_sup_left
      (fun i l => by rw [k i l,sup_idem])
    exact ⟨_,up.dip j le_sup_right (fun i l => by rw [k i l,sup_idem]),
      ((ha.join hc).spilled hz (h.cleave.easy j)).cropped hc (h.cleave.easy' j)⟩
  exact g.unique h ▸ hz

lemma Splice.read (h : Splice y u m) : SumPresentation s p h where
  printed := h.printed
  cut z := by
    constructor
    · rintro rfl j
      exact ⟨(h.left j).arrow,(h.right j).arrow'⟩
    intro g
    have compare {r t : Lat (b.env s p) Y.bulk Y.toFrame}
        (hs : ∀ j, r.Arrow t (fun i => m j i * (m j i)ᴴ)) : r ≤ t := by
      apply (Lat.arrow_one_iff r t).mp
      rw [← show ∑ j, (fun i => m j i * (m j i)ᴴ) = (1 : PMat Y Y) from
        funext fun i => by rw [Finset.sum_apply]; exact h.cleave.sum i]
      exact Finset.sum_induction _ (r.Arrow t)
        (fun _ _ => Lat.Arrow.add) (Lat.arrow_zero ..) (fun j _ => hs j)
    exact le_antisymm
      (compare fun j => Lat.Arrow.comp (g j).1 (h.right j).arrow')
      (compare fun j => Lat.Arrow.comp (h.left j).arrow (g j).2)

end

lemma printed_film [DecidableEq J] [Nonempty J] {u : J → Raw X}
    (hu : ∀ j, Printed (u j)) (D : ThermalReg b.climate) :
    Printed (film D u) :=
  (splice_film ..).printed fun j => (hu j).tensor (printed_origin _)

lemma lensRead : CellPresentationRules s p where
  basic _ :=
    { eqVal := fun _ => rfl
      printed := fun h => h.hall
      shift := fun _ _ => rfl
      order := fun _ _ => Iff.rfl
      height := fun x => x.liftH_vol.symm
      own := fun x => x.plate_self _
      atHeight := fun x _ k => x.vol_plate k }
  origin := printed_origin
  tensor := Printed.tensor
  easy hm x y := ⟨hm.spill_val x y, hm.crop_val x y,
    fun hx hy => ⟨hx.spilled hy hm,hx.cropped hy hm⟩⟩
  push h := ⟨h.push.symm,fun hx => hx.pushes h⟩
  splicing h := h.splicing
  spliced h := h.read
  striplets _ _ := cleave_striplet ..
  film := printed_film

omit [OperatorBounds] in
theorem Heads.of_prerequisites : OperatorBounds → Heads :=
  fun h => ⟨h,fun {_} {_} {_} _ _ => lensRead⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
