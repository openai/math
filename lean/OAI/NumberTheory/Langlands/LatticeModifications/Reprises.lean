module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Rail
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Sleeve
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Slab

/-!
# Returning sleeves across cartage
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Rail

open _root_.CategoryTheory DG Filter

variable {ι κ I : Type} {L : Lab ι} {M : Lab κ}
  {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
  {V : L.Venue} {W : M.Venue}

/-- An admitted fee returning via its own sleeve. -/
structure Reprises (a : V.Rail N) (U : UFrame I)
    (r : V.C ⟶ (mix U fun _ => V).C) (p : V.C.Obj → ℂ) : Prop where
  warm : a.Warm
  ribbon : p ∈ a.ribbon
  sleeve : Sleeve U (fun _ => V) r p (fun _ => p)

/-- Interchange of return stations over an equivalence arrow. -/
structure Cartage (a : V.Rail N) (b : W.Rail N) (U : UFrame I)
    (r : V.C ⟶ (mix U fun _ => V).C) (s : W.C ⟶ (mix U fun _ => W).C)
    (f : V.C ⟶ W.C) : Prop where
  slab : Slab U (fun _ => V) (fun _ => W) f r s (fun _ => f)
  iso : IsIso f
  out : a.Ride b f
  back : letI := iso; b.Ride a (inv f)

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Rail
namespace OAI.NumberTheory.Langlands.LatticeModifications


open Lab

class Fabric (N : Ac.{0}) [Tensor N] [Abel N] [Measured N] : Prop where
  through {ι : Type} {L : Lab ι} {V : Venue L}
    {a : V.Rail N} {p : V.C.Obj → ℂ} :
    a.Warm → p ∈ a.ribbon → V.Through L.base p

end OAI.NumberTheory.Langlands.LatticeModifications
