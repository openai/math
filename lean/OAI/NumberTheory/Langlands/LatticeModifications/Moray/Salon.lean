module

public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Pantry
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Flare.Tour
public import OAI.NumberTheory.Langlands.LatticeModifications.Surf

/-!
# Adorning a pantry with a flare
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Moray

open Filigree Wall Supply KH Filter
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}
  {g : Rise l Unit} {y : ℕ → S.QuakeShape}
  {K : Set S.clock.Color} {t : Terrain l y} {f : Face} {j : ℕ}

/-- A flare plus the geometric window data needed to buy.

Through `Stock` remains TC-light; full awards also require Festival on `flare`.
-/
structure Salon (g : Rise l Unit) where
  flare : (g.shape g.base).Flare
  W : ℝ → Set (stage g).Strings
  Y : Set (Root g)

namespace Salon

variable (s : Salon g)

abbrev L : Lounge g := ⟨s.flare.toBrocade,s.W⟩

abbrev pantry : Pantry g := ⟨s.L,s.Y⟩

structure Stock (r : Reservoir) : Prop where
  mist : (stage g).Mist s.W
  valid : s.pantry.Valid r
  tour : s.flare.Tour

variable {s}

lemma stock {r : Reservoir} (mist : (stage g).Mist s.W) (ord : g.Ordinary)
    (tour : s.flare.Tour)
    (weave : s.flare.toBrocade.Ready r) (ready : s.L.Ready)
    (fin : s.Y.Finite) (adm : s.L.Admits s.Y) : s.Stock r where
  mist := mist
  tour := tour
  valid := ⟨ord,ready,weave,fun x => by
    have lo : s.flare.m < (g.shape g.base).dim := by
      have h := s.flare.dim
      have p := s.flare.pos
      omega
    have h := tour.warp.2.2.1
      (List.replicate (g.shape g.base).dim (g.cloth x)) (by simpa using lo) []
    change s.flare.form.vol (g.cloth x, 0) = _
    simp only [List.map_replicate, List.append_nil] at h
    rw [StencilForm.vol,h,zero_div],fin,adm⟩

end Salon
end OAI.NumberTheory.Langlands.LatticeModifications.Moray
