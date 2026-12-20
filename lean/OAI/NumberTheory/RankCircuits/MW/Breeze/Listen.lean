/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Breeze.Hi

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW.Breeze
open NSA Growth ScaleSeq HX HX.Obj Square Igneous Freeze

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Assembly VF
open scoped Square.CastFees
variable [PlaceAPI] [SQ.Passage]

namespace Hi
variable {z : Archive} (C : Course z)


open Arena
abbrev lo (z : Archive) : (wharf z hiSlot).Drop z.High :=
  skim z hiSlot (by trop)

variable {F G : (z.main.X hiSlot).Flag} {x y : z.High.Pt}

theorem fits (p : z.High.Projects F x) : F.unitPt.Fits gS :=
  z.High.fits_refine ⟨by trop,le_rfl⟩
    ((wharf z hiSlot).projects_project F F.fits_same) p.1

theorem reduce (p : z.High.Projects F x) : lo z F.unitPt = x :=
  (z.High.drop_project ⟨by trop,le_rfl⟩ p.1).trans p.eq

theorem d (p : z.High.Projects F x) (q : z.High.Projects G y) :
    Tracks (F.nd G) (x.d y) := by
  rw [←reduce p,←reduce q]
  exact (lo z).d (fits p) (fits q)

/-- As Freeze/Tide. -/
theorem stamp (v t) {X} (f : X.Fits gS) :
    Tracks (current C.radio hiSlot C.eta le_rfl (test C.base (idir v) t) X)
      (C.stamping v t (lo z X)) := by
  rw [current,Course.stamping,Loss.smul_apply,max_eq_left (by rtrop),
    Loss.smul_apply,max_eq_left (by rtrop),
    Loss.owe_apply,min_self,Loss.owe_apply,min_self]
  unfold lo
  rw [← C.radio.skim_dock _ f]
  refine Mine.tracks_mul (by rtrop) ((lo z).owe_zero ?_ f)
  obtain ⟨a,h,g⟩ := f
  exact ⟨a,h,(Arena.Obj.Iso.box ..).mpr g⟩


theorem free (e : highCost z F =ₐ[2] 0) : Capped ((seat z).invoice F) 0 := by
  rw [fee,Capped,EmbedStd.zero]
  exact e.le

open Cabinet

theorem anchor {J} (p : z.High.Projects F x) (b : F.box amplitude)
    (e : highCost z F =ₐ[2] 0) (h : C.PlatesAt x J) :
    (chart C).Anchor amplitude F J := by
  refine ⟨b,free e,fun i a => ?_⟩
  let t := standardTest z.E (std a)
  have ht : Blue t := standard_blue ..
  have tks := stamp C (Pi.single i 1) t (fits p)
  rw [reduce p] at tks
  change Capped ((rod C).energy ((album C).fruit.loop (.single i)) t F) _
  rw [(album C).energy_loop _ ht]
  change Capped
    (current C.radio hiSlot C.eta le_rfl (test C.base (idir (Pi.single i 1)) t) F.unitPt)
    (J i)
  rtrop [h i t ht]

theorem lit {Y} (h : C.Album Y) :
    ∃ Z, (chart C).Lit amplitude Z ∧ ∀ p, z.High.Projects (Z p) (Y p) ∧
      Capped ((seat z).invoice (Z p)) 0 := by
  choose Z project box e using h.free
  refine ⟨Z,(album C).lit (cap C) box ?_ ?_,fun p => ⟨project p,free (e p)⟩⟩
  · intro p q
    rtrop [Mine.tracks_sq (d (project p) (project q)),h.mirror p q]
  · intro v n t b
    refine Mine.calibrated_pull (lo z) (by trop) (by trop)
      (fun p => fits (project p)) (fun _ f => stamp C v t f) ?_
    simpa only [reduce (project _)] using h.calibrates v n t b
