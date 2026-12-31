module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Torch
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Row
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Calendar

/-! # Lens compatibility at a torch -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

open Supply PIT Emission

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
  {S : Script} {T : Theme J}

section
variable {x : Year K S} {y : Years K T} {m : S.Record} {n : T.Records}

/-- Spark and coupon compatibility on plain words. -/
structure Twinkle (f : Foot (x.rod m) V (y.rod n)) (F : Face)
    (t : Torch x x.lamp) (u : Narrow y) : Prop where
  spark (c A) : A ⊆ m.tray.kit.tokens → A.Fits F → A.Plain →
    ∀ v, t.punch m c A v → x.bench.rank v.carrier = 1 →
      ∃ v', f.grade.MoverRel v v' ∧ ∀ᶠ j in V.f,
        (u j).punch (n j) c A (v' j) ∧ (y j).bench.rank (v' j).carrier = 1
  coupon (c k A) : A ⊆ m.tray.kit.tokens → A.Fits F → A.Plain →
    Row x.lamp V (fun j => (y j).lamp) f.lens (f.grade.v (deg A))
      (t.cut m c k A) (fun j => (u j).cut (n j) c k A)

end

variable {S₀ : Theme I} {x : Years K S₀} {y : Years K T} {b : U.Branch V}

/-- Over a branch. -/
def Twinkles (h : Calendar x b y) (F : Face)
    (t : Narrow x) (u : Narrow y) (m : S₀.Records) (n : T.Records) :=
  ∀ᶠ i in U.f, ∀ ok, Twinkle ((h.day i).foot (m i) n ok) F (t i) u

end OAI.NumberTheory.Langlands.LatticeModifications.XP
