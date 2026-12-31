module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Locomotive
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Crossing

/-!
# Mileage through bare zones
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open DG _root_.CategoryTheory Lab
open Supply
variable {K : Ac.{0}} [Tensor K]
    {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    {I J : Type} {S : Theme I} {T : Theme J}
    {U : UFrame I} {V : UFrame J}
    {x : Years K S} {y : Years K T} {k : TFun N K}
    [Serre.Available.{0}]

open Travel
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
    [DriveLaw N] [U.CI]

lemma Depot.Step.cruise {c g m n u f}
    (r : (bareDepot K c).Step U x p s g m n u f) (h : x.Hum k) :
    (h.rail U c g m).Cruise (h.rail U c g n) f := by
  have := r.iso
  rw [← Category.comp_id f, ← IsIso.hom_inv_id ((bareDepot K c).incl U x g n u),
    ← Category.assoc, r.eq]
  exact ((h.drives U c).incl r.left).trans ((h.drives U c).incl r.right).inv

variable [BareLaw] [Theme.GrowLaw]
    {β : TempoBand U} {γ : TempoBand V}
    {A : S.Patch} {B : T.Patch} {g F : Face}

lemma Years.Ground.cruise (r : x.Ground β p s A g F)
    (h : x.Hum k) (c : Seal.Mode) {i j : S.Pad U}
    (u : A.Fits β g F i) (v : A.Fits β g F j)
    (a : i.tempo ≤ j.tempo) :
    (h.pad c g i).Cruise (h.pad c g j) ((bareDepot K c).walk x A g F i j) := by
  have l := (bareLaw K c).toBasicLaw
  refine Tram.Road.rec
    (motive := fun i j f _ => (h.pad c g i).Cruise (h.pad c g j) f)
    (edge := ?_)
    (refl := fun t => (h.drives U c).here (r.grown t))
    (symm := ?_) (trans := ?_) ((r.tracks l).road u v a)
  · intro i j _ t
    rw [← (r.tracks l).edge t]
    exact (r.step l t).cruise h
  · intro i j f _ _ _ e
    exact e.inv
  · intro i j k f e _ _ s t
    exact s.trans t

variable [CableKit] [V.CI]
  {b : U.Branch V} {f : Shift x b y} {r : Face → ℝ}

lemma Shift.Crossing.cruise (t : f.Crossing β γ p q s A B g F r)
    (h : x.Hum k) (z : y.Hum k) (c : Seal.Mode) {i : S.Pad U} {j : T.Pad V}
    (u : OnRamp b β γ A g F i) (v : B.Fits γ g F j)
    (a : i.tempo.roll b ≤ j.tempo) :
    (h.pad c g i).Cruise (z.pad c g j) ((bareDepot K c).dispatch f B g F i j) := by
  have d := t.board u.fits
  exact (DriveLaw.air h z c (t.air u d)).trans
    (t.right.cruise z c (d.fits u) v a)

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
