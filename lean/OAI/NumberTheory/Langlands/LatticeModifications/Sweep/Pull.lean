module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Dial
public import OAI.NumberTheory.Langlands.ScaleDef
import OAI.NumberTheory.Langlands.Price.Rank
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.Price.Scale
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Relay

/-!
# Gate transfer along a scaled display
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

lemma miss_scale_zero {C : TriCat.{0}} (P : Price C) {s : ℝ} (h : 0 < s)
    (p : ℝ) {V W : C} (u : V ⟶ W) :
    miss (P.scale s 0) p u = s * miss P p u := by
  obtain ⟨_, _, t⟩ := C.cone u
  rw [miss, miss, Price.rk_cone _ _ t, P.rk_cone _ t]
  simp only [P.scale_r h, P.scale_D h, sub_zero]
  ring

lemma miss_shows {C D : DGCat.{0}} [Stable C] [Stable D]
    {P : Price C.triCat} {Q : Price D.triCat}
    {φ : C ⟶ D} {s : ℝ} (h : φ.Shows P Q s)
    (p : ℝ) {V W : C.Obj} (u : V ⟶ W) :
    miss Q p (φ.h.map u) = s * miss P p u := by
  rw [miss_display h.display, miss_scale_zero _ h.pos]

variable {X Y : Dial}

def Gate.pull (g : Gate Y) (φ : X.C ⟶ Y.C) (s : ℝ) : Gate X where
  E := g.E
  Q := g.Q.scale s⁻¹ 0
  G := φ ≫ g.G

variable {g : Gate Y} {φ : X.C ⟶ Y.C} {s η : ℝ} {z : ℍ}

lemma Gate.fee_iso {h : Gate X} {V W} (i : V ≅ W) : h.fee V = h.fee W :=
  h.Q.mass_iso (h.G.h.mapIso i)


lemma Gate.fee_nonneg (h : Gate X) (V) : 0 ≤ h.fee V := h.Q.mass_nonneg _

lemma Gate.pull_fee (hs : 0 < s) (V) : (g.pull φ s).fee V = s⁻¹ * g.fee (φ.obj V) := by
  simp only [pull, fee, g.Q.scale_mass (inv_pos.mpr hs),
    g.Q.mass_iso (φ.objComp g.G _)]

lemma Gate.Fits.pull (h : g.Fits z η) (d : φ.Shows (X.price z) (Y.price z) s) :
    (g.pull φ s).Fits z η where
  lower hp := by
    simp only [Gate.pull, Price.scale_ge, sub_zero]
    intro _ hh
    exact g.Q.high_iso (h.lower (d.ge_iff.mpr hp) hh) (φ.objComp g.G _).symm
  upper hp := by
    simp only [Gate.pull, Price.scale_low, sub_zero]
    exact g.Q.low_iso (h.upper (d.low hp)) (φ.objComp g.G _).symm
  mass V := by
    rw [Gate.pull_fee d.pos V, inv_mul_le_iff₀ d.pos, mul_left_comm,
      ← d.mass]
    exact h.mass _
  charge V := by
    simp only [Gate.pull, g.Q.scale_norm_Z (inv_pos.mpr d.pos), g.Q.Z_iso (φ.objComp g.G V)]
    rw [inv_mul_le_iff₀ d.pos, mul_left_comm, ← d.mass]
    exact h.charge _

def Stand.Sends (R : Stand X) (S : Stand Y) (φ : X.C ⟶ Y.C) (s : ℝ) : Prop :=
  ∀ {V m}, R V m → ∃ W, Nonempty (φ.obj V ≅ W) ∧ S W (s * m)

variable {R : Stand X} {S : Stand Y}

lemma Gate.Tiny.pull (h : g.Tiny S η) (f : R.Sends S φ s) (hs : 0 < s) :
    (g.pull φ s).Tiny R η := by

  intro V m hv
  obtain ⟨W, ⟨i⟩, hh⟩ := f hv
  rw [Gate.pull_fee hs, inv_mul_le_iff₀ hs, mul_left_comm,
    Gate.fee_iso i]
  exact h hh

variable {A B : X.C.Obj ⥤ X.C.Obj} {α : A ⟶ B}
  {A' B' : Y.C.Obj ⥤ Y.C.Obj} {β : A' ⟶ B'}
  {b r k : ℝ}

lemma Gate.Covers.pull (h : g.Covers β b r k) (d : X.Shows Y φ s)
    (hit : ∀ V, ∃ (i : φ.obj (A.obj V) ≅ A'.obj (φ.obj V))
      (j : φ.obj (B.obj V) ≅ B'.obj (φ.obj V)),
      φ.h.map (α.app V) ≫ j.hom = i.hom ≫ β.app (φ.obj V)) :
    (g.pull φ s).Covers α b r k := by
  intro w hp hw V p
  obtain ⟨_, _, sq⟩ := hit V
  rw [Gate.pull_fee (d w).pos, mul_left_comm k, le_inv_mul_iff₀ (d w).pos,
    mul_left_comm s, ← miss_shows (d w), ← miss_square _ _ sq]
  exact h w hp hw _ p

lemma Stand.Latches.pull (h : S.Latches β z b r k η)
    (d : X.Shows Y φ s) (f : R.Sends S φ s)
    (hit : ∀ V, ∃ (i : φ.obj (A.obj V) ≅ A'.obj (φ.obj V))
      (j : φ.obj (B.obj V) ≅ B'.obj (φ.obj V)),
      φ.h.map (α.app V) ≫ j.hom = i.hom ≫ β.app (φ.obj V)) :
    R.Latches α z b r k η := by
  obtain ⟨g,i,j,l⟩ := h
  exact ⟨_, i.pull (d z), j.pull d hit, l.pull f (d z).pos⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
