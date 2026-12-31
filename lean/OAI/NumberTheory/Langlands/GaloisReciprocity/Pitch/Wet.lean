module
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Aperture
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Deck
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotLaw
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Frames

import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps

/-! # Dry and wet board cuts -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open ArithmeticIntersections
open Filter

def cell (K : Sky) (F : Profile K.G) : Shape K := ⟨.low,F⟩

variable {g : Geo} {R : Arith} {S : Seat R g.K} {M : MountOp g.S R}

def dry (g : Geo) {S : Seat R g.K} {M : MountOp g.S R} (D : LowDeck S M g.F)
    {A : Alphabet} (v : ℝ) (F : Profile g.K.G) (Y : g.F.board.Cut A) :
    S.Ecut (M.r.tile A) v :=
  D.read ((g.F.reduce (cell g.K F)).cut Y) v

def wet (g : Geo) {S : Seat R g.K} {M : MountOp g.S R} (D : LowDeck S M g.F)
    {A : Alphabet} (v : ℝ) (w : Window) (F : Profile g.K.G) (Y : g.F.board.Cut A) :
    S.Acut (M.r.tile A) v w.p (-w.b) (-w.a) :=
  S.sp _ _ _ _ _ (dry g D v F Y)

lemma Window.len_eq (w : Window) : Arith.width (-w.b) (-w.a) = w.len := by
  unfold Arith.width
  rw [show -w.a - -w.b = w.len by unfold Window.len; ring]
  simp [w.pos.le]

variable {D : LowDeck S M g.F} {v : ℝ} {w : Window} {A : Alphabet}

lemma read_le (d : D.Good) {X} {x y : (g.F.slot X).Cut A} (h : x ≤ y) (v) :
    D.read x v ≤ D.read y v :=
  (le_of_inf_eq (d.read_inf x y |>.symm.trans (by rw [inf_eq_left.mpr h]))) v

variable (d : D.Good) (s : g.F.SlotLaw) (hp : S.Station w.p)
variable {F G : Profile g.K.G}
include d

lemma dry_le (hv : F.mass < v) (Y : g.F.board.Cut A) :
    dry g D v F Y ≤ S.slot _ v F :=
  (read_le d (X := cell g.K F) le_top _).trans_eq (d.read_top hv)

include s

lemma dry_rank (hv : F.mass < v) (Y : g.F.board.Cut A) :
    rk (dry g D v F Y) = F.mass * rk Y := by
  rw [dry,d.rk_read hv]
  exact (s.len_eq _).symm.trans (s.len_reduce (cell g.K F) Y)

lemma slot_rank (A : Alphabet) (hv : F.mass < v) :
    rk (S.slot (M.r.tile A) v F) = F.mass := by
  have h := dry_rank d s hv (⊤ : g.F.board.Cut A)
  rw [dry,Beam.cut_top,d.read_top hv,Rack.rk_top,s.board_rank,mul_one] at h
  exact h

lemma dry_mono (h : F.toFun ≤ᵐ[g.K.κ] G) (hv : G.mass < v) (Y : g.F.board.Cut A) :
    dry g D v F Y ≤ dry g D v G Y := by
  have hh : (cell g.K F).Starts (cell g.K G) := h
  rw [dry,dry,← d.read_into hh hv]
  apply read_le d
  apply (s.into_le ..).mpr
  rw [← s.crop_reduce hh]
  exact le_rfl

include hp

omit s in
lemma wet_le (hv : F.mass < v) (Y : g.F.board.Cut A) :
    wet g D v w F Y ≤ S.aper _ v w.p (-w.b) (-w.a) F :=
  hp.sp_mono _ _ _ _ (dry_le d hv Y)

lemma wet_rank (hv : F.mass < v) (Y : g.F.board.Cut A) :
    rk (wet g D v w F Y) = w.len * (F.mass * rk Y) := by
  rw [wet,hp.rk_sp,w.len_eq,dry_rank d s hv]

lemma aper_rank (A : Alphabet) (hv : F.mass < v) :
    rk (S.aper (M.r.tile A) v w.p (-w.b) (-w.a) F) = w.len * F.mass := by
  rw [Seat.aper,hp.rk_sp,w.len_eq,slot_rank d s A hv]

lemma wet_mono (h : F.toFun ≤ᵐ[g.K.κ] G) (hv : G.mass < v) (Y : g.F.board.Cut A) :
    wet g D v w F Y ≤ wet g D v w G Y :=
  hp.sp_mono _ _ _ _ (dry_mono d s h hv Y)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
