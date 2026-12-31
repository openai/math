module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Theater
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Tram
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Pantry.Attach

/-!
# Sweep boiler
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG


open Probe Pane CategoryTheory.Functor

variable {ι : Type} {d : ι → ℕ} {m : ℤ}

namespace Run

variable (r : Run ι m)

abbrev patch := Set.Icc r.floor r.ceiling

lemma center_mono : Monotone r.center :=
  fun _ _ h i => (r.center_strict i).monotone h

def timing : ShowTimes r.patch :=
  ⟨r.floor, r.center, r.floor_lt, fun n => Set.Icc_subset_Icc le_rfl (r.center_le n),
    r.center_mono, r.θ, r.θ_anti.antitone⟩

abbrev spot (d : ι → ℕ) (n : ℕ) : SubLine d r.patch :=
  r.timing.spot d n

/-- Tick n attaches the slot for n+1. -/
def Hot (n : ℕ) : Prop := r.degree (n+1) ≤ m

end Run

variable {A B D R M : DGCat.{0}} [Stable R] [Stable A]

namespace Pantry

variable (p : Pantry R.triCat)
variable (r : Run ι m) (Q : Price A.triCat)
variable (Ω : D.Obj ⥤ (Probe.cat ℚ d A).Obj)
variable (J : Enh A B)
variable (S : R.Obj ⥤ D.Obj)
variable (F : Enh R M) (G : M.Obj ⥤ (SubLine.cat d r.patch B).Obj)

/-- Comparison at raw input, modelled by the trial screen. -/
def Refund (Y : ℕ ⥤ R.Obj) : Prop :=
  ∀ {K : ℕ ⥤ R.Obj} (k : K ⟶ Y), p.Eats K →
    ∃ (X : ℕ ⥤ (SubLine.cat d r.patch B).Obj)
      (β : X ⟶ ((K ⋙ S) ⋙ Ω) ⋙ view d r.patch J),
      (∀ n, Sunny (r.center n) (β.app n)) ∧
      Echo (whiskerRight (whiskerRight k F.h) G)
        (β ≫ whiskerRight (whiskerRight (whiskerRight k S) Ω) (view d r.patch J))

/-- Fee is cost of the measured degree at this center. -/
def fee (n : ℕ) (E : M.Obj) : Prop :=
  r.Hot n → ∀ (X : A.triCat),
    Nonempty (J.h.obj X ≅
      (vert B (r.spot d (n+1))).h.obj (G.obj E)) →
    Q.r (bell (r.degree (n+1))) X ≤ r.err n

variable [Stable D] [Stable M]

/-- Degree certification needed in propagation. -/
def Fit : Prop :=
  ∀ n X, p.stock n X →
    RailSafe r Q Ω (n+1) (min m (r.degree (n+1))) (S.obj X)

variable {V : DGCat.{0}} [Stable V]
variable {r Q J} {P : Price D.triCat} {W : Price (Probe.cat ℚ d A).triCat}

/-- Center model for the attachment test. -/
def Heater (Q : Price A.triCat) (a : Theater r.patch P W J V)
    (Y : ℕ ⥤ R.Obj) : Prop :=
  ∃ (H : ℕ ⥤ M.Obj) (u : H ⟶ Y ⋙ F.h),
    a.Opening r.timing (Y ⋙ S) (whiskerRight u G) ∧ p.Attaches F H (fee r Q J G)

end Pantry

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
