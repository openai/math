module

public import OAI.NumberTheory.Transcendence.Geo.PD.PairPull
public import OAI.NumberTheory.Transcendence.Geo.PD.Equations
import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed

/-! # Local equations as coordinates -/

public section
open CategoryTheory

namespace AlgebraicGeometry.SFT

open Scheme IdealSheafData

universe u
variable {S : Scheme.{u}} {X D U : SFT S}
  {i : D ⟶ X} {j : U ⟶ X} {a : ℕ}

lemma ThomPair.coord (h : ThomPair i j a)
    {z : Fin a → X.X.Raw} {V : Set X.X} (hc : i.hom.ker.CutsOn z V)
    (x : D.X) (hx : i.hom x ∈ V) :
    X.π.Coord (i.hom x) (fun m => z m (i.hom x)) := by
  have := h.closed
  have := h.smooth
  have : Smooth (i.hom ≫ X.π) := i.over.symm ▸ h.smooth_closed
  apply Scheme.Hom.coord_of_closed (Scheme.Hom.smoothAt _ _) (X.π.smoothAt _) (hc.cuts _ hx)
  rw [i.over, h.codim, Nat.card_fin]

lemma ThomPair.exists_eqns (h : ThomPair i j a) (x : D.X) :
    ∃ (V : X.X.Opens) (z : Fin a → X.X.Raw), i.hom x ∈ V ∧ i.hom.ker.CutsOn z V := by
  have := h.closed
  have := h.smooth
  have : Smooth (i.hom ≫ X.π) := i.over.symm ▸ h.smooth_closed
  have hf := X.π.smoothAt (i.hom x)
  have hs := Scheme.Hom.smoothAt (i.hom ≫ X.π) x
  have := hs.exists_coord_closed hf

  rw [i.over, h.codim, Nat.add_sub_cancel_left] at this
  obtain ⟨t, -, ht⟩ := this
  obtain ⟨z, V, hx, -, hz⟩ := exists_cutsOn t
    (Scheme.Hom.fpAt_iff_fgAt_ker.mp (hs.fpAt.of_comp hf.fpAt)) ht
  exact ⟨V, z, hx, hz⟩

end AlgebraicGeometry.SFT
