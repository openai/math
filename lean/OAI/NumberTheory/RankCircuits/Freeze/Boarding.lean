/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Freeze.Clearance

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Crystal.Deck Harp Square

set_option synthInstance.maxSize 4096

variable {E : Env} {z : Archive}

abbrev Course (z : Archive) : Type := Duet ×ᵢ Gamma z.E

namespace Course

@[internal] def pack (z : Archive) (a : Duet) (Γ : Gamma z.E) : Course z := ipair a Γ

variable (C : Course z)

@[internal] def duet := ifst C
@[internal] def gamma := isnd C

theorem duet_pack (z : Archive) (a) (Γ) : (pack z a Γ).duet = a := by standardize; rfl
theorem gamma_pack (z : Archive) (a) (Γ) : (pack z a Γ).gamma = Γ := by standardize; rfl

@[internal] def row := duetRow C.duet 0
@[internal] def tail := duetRow C.duet 1
@[internal] def level := ifst C.duet
@[internal] def y := labels z.E C.level

theorem stringed : Stringed C.y := labels_stringed _

def torch : Torch z := flame C.duet C.gamma

@[internal] def keys := strum C.row (belt C.gamma)

def radio : Torch z := spool C.level C.keys

theorem displays : Displays C.keys C.row C.gamma :=
  displays_strum _ _

@[internal] def landing : z.main.branch :=
  opack fun σ => sky (z.k.pm (mooring C.duet C.gamma C.y σ))

@[internal] def beltMat (c : ℕˢ) : z.main.mat :=
  sky (play (ribbon C.row C.gamma c C.y))

@[internal] def board (c : ℕˢ) : z.main.branch :=
  C.landing * z.main.vert (C.beltMat c)

theorem landing_apply (σ) :
    C.landing σ = sky (z.k.pm (mooring C.duet C.gamma C.y σ)) := by standardize; rfl

theorem board_apply (c σ) :
    C.board c σ = sky (dock C.duet C.gamma c C.y σ) := by
  have e : C.board c σ = C.landing σ * C.beltMat c := by standardize; rfl
  rw [e,landing_apply,dock_eq,sky_clone.mul]; rfl

@[internal] def marker (c : ℕˢ) : Vibe z := iconst _ (mark c C.y)

theorem belt_radio (c) :
    C.beltMat c = C.radio.vertical (C.marker c) := by
  rw [radio,marker,spool_vertical,← C.displays.ribbon]; rfl

theorem belt_branch (c) :
    z.main.vert (C.beltMat c) = C.radio.branch (uniform (C.marker c)) := by
  rw [Torch.branch_uniform,belt_radio]

theorem landing_pm : PMBranch C.landing := by
  intro σ
  rw [landing_apply,sky,Archive.mainLift,awaken,NF.strand_pm,NF.strand_pm,NF.ditto_pm]
  exact ⟨_,rfl⟩

@[internal] def cost (c : ℕˢ) : ℝˢ := ticket z.E C.level c 1

theorem signal {c} (hc : c ∣ masterN z.E) : Signal (C.cost c) (uniform (C.marker c)) := by
  apply signal_uniform; intro i
  rw [marker,iconst_apply]
  have h := watch_mark_ticket C.level hc 1
  have e : (1 : ℤˢ) • labels z.E C.level = C.y := by standardize; exact one_smul ..
  rwa [e] at h

@[internal] def Admits (c : ℕˢ) : Prop :=
  c ∣ masterN z.E ∧ C.cost c ≤ Q 100000000

variable {C} {c : ℕˢ}

theorem Admits.belt (h : C.Admits c) : Clearance (z.main.vert (C.beltMat c)) := by
  rw [belt_branch]
  exact ((C.signal h.1).safe h.2).clearance _

theorem Admits.clearance (h : C.Admits c) : Clearance (C.board c) :=
  C.landing_pm.clearance.mul h.belt

open HX

variable {s : Slot}

theorem Admits.belt_freight (h : C.Admits c) (hs : s.Mod z.main.u) :
    z.main.Freight s (z.main.pilot s (z.main.vert (C.beltMat c))).hom (C.cost c * s.nu) := by
  rw [belt_branch]
  exact (C.signal h.1).freight_uniform _ hs h.2

theorem Admits.freight [PlaceAPI] (h : C.Admits c) (hs : s.Mod z.main.u) :
    z.main.Freight s (z.main.pilot s (C.board c)).hom
      (C.cost c * s.nu + z.main.frostFee s) := by
  rw [board,C.landing_pm.clearance.pilot_mul h.belt (by trop)]
  exact (C.landing_pm.freight hs).mul (h.belt_freight hs)

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Course
