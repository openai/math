module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Meter
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Debit
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Clutch

/-!
# Smooth motion checked at sufficient heights
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

lemma Drift.pull
    {A B C D : TriCat.{0}}
    {P : Price A} {Q : Price B} {P' : Price C} {Q' : Price D}
    {f : A ⥤ C} {g : B ⥤ D}
    (d : P.Display P' f) (k : Q.Display Q' g)
    {v : A} {w : B} {r δ : ℝ}
    (h : Drift P' Q' r δ (f.obj v) (g.obj w)) :
    Drift P Q r δ v w where
  lower hv := k.ge_iff.mp (h.lower (d.ge_iff.mpr hv))
  upper hv := k.low_iff.mp (h.upper (d.low hv))
  mass := by rw [← k.mass, ← d.mass]; exact h.mass
  charge := by rw [← k.charge, ← d.charge, ← d.mass]; exact h.charge

/-- Base-and-gaps motion, in particular the phases-only bound. -/
def Smooth (G : Grid) {X Y : RatSlot}
    (S : X.Act ⥤ Y.Act) (δ : ℝ) : Prop :=
  ∀ n v, Drift (X.P (G.gap n)) (Y.P (G.gap n)) 1 δ v (S.obj v)

/-- Threshold movement sufficient to glide. -/
def margin (n : ℕ) : ℝ := sway n - sway (n+1)

lemma margin_pos (n : ℕ) : 0 < margin n :=
  sub_pos.mpr (sway_step n)

lemma margin_le (n : ℕ) : margin n ≤ 1/16 := by
  unfold margin
  linarith [le_sway (n+1), sway_le n]

variable {G : Grid} {X Y : RatSlot} {S : X.Act ⥤ Y.Act} {δ : ℝ}


lemma Smooth.glides (smooth : Smooth G S δ)
    (e : TriCat.Exact S) {n : ℕ} (hn : δ ≤ margin n)
    {K : ℝ} (kk : 2 ≤ K) :
    Glides G n S K where
  exact := e
  base := (Drift.sends (smooth 0)).mono hn
  gap := (Drift.sends (smooth _)).mono (hn.trans (margin_le _))
  mass v := by
    have h := (smooth 0 v).mass
    rw [one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (by linarith [margin_le n]) ((X.P _).mass_nonneg v))

lemma Smooth.pull
    {X' Y' : RatSlot} {S' : X'.Act ⥤ Y'.Act}
    (smooth : Smooth G S' δ)
    {f : X.Act ⥤ X'.Act} {g : Y.Act ⥤ Y'.Act}
    (x : ∀ n, (X.P (G.gap n)).Display (X'.P (G.gap n)) f)
    (y : ∀ n, (Y.P (G.gap n)).Display (Y'.P (G.gap n)) g)
    (sq : ∀ v, Nonempty (g.obj (S.obj v) ≅ S'.obj (f.obj v))) :
    Smooth G S δ :=
  fun n v => Drift.pull (x n) (y n)
    ((smooth n _).iso (Iso.refl _) (sq v).some.symm)

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
