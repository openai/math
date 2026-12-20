module
-- OAI.NumberTheory.EllipticRank changes: Ukulele; sparse.

public import OAI.NumberTheory.RankCircuits.Bard.House
public import OAI.NumberTheory.RankCircuits.MW.Stage.Equivariant
public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Shell

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace Archive

open MW Arena ScaleSeq
variable [PlaceAPI] [SQ.Passage] (z : Archive)

open scoped Square.CastFees
local notation "ρ" => topS.res

theorem attic_steps : topS ≤ z.main.u ∧ z.main.u ≤ z.main.G := by trop

-- Reflexive Stage fine view
abbrev Loft := z.Z.refine z.attic_steps

abbrev stairs := z.Z.drop z.attic_steps

instance : Fact (Camp.main.u < Camp.main.G) := ⟨by trop⟩

abbrev ceiling : Loss z.Loft := z.harpStage.lens_u.loss

def house : Loss z.Z := z.ceiling.envelope.shell (V:=z.Z) (e:=z.attic_steps)

variable {z} {X : z.Z.Pt} {Y : z.Z.carrier.Flag} {x : z.Loft.Pt} {c : ℝˢ}

theorem shade_ceiling (p : z.Loft.Projects Y x) :
    Shade (z.harpStage.height Y) (z.ceiling x) := by
  rw [← p.eq]; exact z.harpStage.lens_u.shade p.fits

theorem tracks_house (p : x.Fits topS) :
    Tracks (z.ceiling.envelope.D x) (z.house (z.stairs x)) :=
  z.ceiling.envelope.tracks_shell (V:=z.Z) (e:=z.attic_steps) p

theorem ClearHarp.smul (h : z.ClearHarp X) (t : topS.R) : z.ClearHarp (t • X) := by
  obtain ⟨Y,p,h⟩ := h
  refine ⟨_,p.scale (t := t.val) (by rtrop) (by rtrop),?_⟩
  erw [Stage.height,z.harpStage.levy.scale]
  change (max (z.main.G.res t.val) 0 * z.harpStage.height Y).val ≤ₐ[_] 0
  rtrop only [h,z.harpStage.height_nn Y]

theorem ClearHarp.house (h : z.ClearHarp X) : z.house X = 0 := by
  obtain ⟨Y,p,h⟩ := h
  let x := z.Loft.project Y (p.fits.up (by trop))
  have r : z.Loft.Projects Y x := z.Loft.projects_project ..
  have f := z.Z.fits_refine z.attic_steps r p.fits
  rw [← show z.stairs x = X from (z.Z.drop_rep z.attic_steps r p.fits).uniq p]
  rtrop only [h,shade_ceiling r,z.ceiling.envelope_le_self x,tracks_house f]

private theorem rehoused (h : z.house X = 0)
    (b : X.box (ρ c)) (n : 0 ≤ c) (m : topS.Mod c) :
    ∃ Y, z.Z.Projects Y X ∧ Y.box c ∧ topS.Tiny (z.harpStage.height Y).val := by
  obtain ⟨R,p,w⟩ := b.lift_raw n (by rtrop)
  let x := z.Loft.project R (p.fits.up (by trop))
  have r : z.Loft.Projects R x := z.Loft.projects_project ..
  have fx := z.Z.fits_refine z.attic_steps r p.fits
  have eq : z.stairs x = X := (z.Z.drop_rep z.attic_steps r p.fits).uniq p
  let y := z.ceiling.envelope.P x
  have byy : y.box (z.main.u.res c) :=
    z.ceiling.envelope.box (r.box (by rtrop) w)
  have fy := byy.fits (g := topS) (by rtrop)
  have e : z.ceiling.envelope.D x = z.ceiling y + y.d x ^ 2/2 := z.ceiling.envelope_eq _
  rw [← eq] at h
  have cheap : topS.Tiny (z.ceiling y).val ∧ topS.Tiny (y.d x).val := by
    rtrop only [e,h,tracks_house fx]
  obtain ⟨Y,q,k⟩ := byy.lift_raw n (by rtrop)
  refine ⟨Y,?_,k,?_⟩
  · rw [← eq,← (z.stairs.eq_iff fy fx).mpr cheap.2]
    exact z.Z.drop_rep z.attic_steps q (k.fits m)
  · rtrop only [shade_ceiling q,cheap.1]

theorem ClearHarp.recover (h : z.ClearHarp X)
    (b : X.box (ρ c)) (n : 0 ≤ c) (m : topS.Mod c) :
    ∃ Y, z.Z.Projects Y X ∧ Y.box c ∧ topS.Tiny (z.harpStage.height Y).val :=
  rehoused h.house b n m

theorem clearHarp_house : z.ClearHarp X ↔ z.house X = 0 := by
  refine ⟨ClearHarp.house,fun h => ?_⟩
  obtain ⟨a,n,b⟩ := X.exists_box
  obtain ⟨Y,p,-,t⟩ := rehoused h (c := a.val) (by simpa) (by rtrop) (by rtrop)
  exact ⟨_,p,by rtrop only [t]⟩

private theorem house_le {i : z.Z.carrier.Aut} (f : z.harpStage.Free topS i) (X) :
    z.house (z.Z.act i X) ≤ z.house X := by
  obtain ⟨x,a,rfl⟩ := z.Z.drop_onto z.attic_steps X
  rw [← z.Z.drop_act z.attic_steps a]
  obtain ⟨b,m,c⟩ := a
  have p : (z.Loft.act i x).Fits topS := ⟨_,m, ((z.Loft.act i).box ..).mpr c⟩
  let y := z.ceiling.envelope.P x
  have h : y.box b := z.ceiling.envelope.box c
  have mb : y.box (z.main.u.res (max b.val 0)) := h.mono (by rtrop)
  obtain ⟨Y,r,k⟩ := mb.lift_raw (t := max b.val 0) (by rtrop) (by rtrop)
  have l := f.height k (by rtrop) (by rtrop)
  have d := z.ceiling.envelope_le (z.Loft.act i x) (z.Loft.act i y)
  rw [(z.Loft.act i).d] at d
  have e : z.ceiling.envelope.D x = _ := z.ceiling.envelope_eq x
  have j : (z.ceiling (z.Loft.act i y)).val ≤ₐ[topS.v] (z.ceiling y).val := by
    rtrop only [l,shade_ceiling r,shade_ceiling (r.act (V:=z.Loft) i)]
  have w : z.ceiling.envelope.D (z.Loft.act i x) ≤
      z.ceiling.envelope.D x + (z.ceiling (z.Loft.act i y) - z.ceiling y) := by
    cash only [d,e]
  rtrop only [w,j, tracks_house (x := x) ⟨_,m,c⟩,tracks_house p]

theorem house_invariant {i : z.Z.carrier.Aut} (f : z.harpStage.Free topS i) (X) :
    z.house (z.Z.act i X) = z.house X := by
  apply le_antisymm (house_le f X)
  have v := house_le (i:=i⁻¹) f.symm (z.Z.act i X)
  rw [Arena.Obj.act_inv (V:=z.Z), Arena.Obj.Iso.inv_apply_apply] at v; exact v

end Archive
end OAI.NumberTheory.RankCircuits
