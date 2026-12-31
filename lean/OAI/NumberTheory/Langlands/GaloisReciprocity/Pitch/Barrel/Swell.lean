module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Barrel
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Mill.Road
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Mill.Price
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Mill.Static

/-!
Scripts travel; static backing and price.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open Gr ArithmeticIntersections

variable {R : Arith} [R.Coherent] {E : Base} [E.Valid]
  {I : Type} {U : UFrame I} {g : I → Geo} {κ : ∀ i, Skyview (g i)}
  {r : Recipe U g κ} {s : Frame U}
  {w : ℝ} {X : Crumb} {W : Window}

namespace Barrel

variable (b : Barrel R E s r)


lemma grow_cross {Y : Crumb} {p j c d} (h : Cross p j Y X c d) :
    Cross p j (grow Y) (grow X) c d :=
  have hl := congrArg FBand.lo h.band
  have hu := congrArg FBand.hi h.band
  ⟨FBand.ext hl hu, h.age,h.le,h.bound⟩

lemma travel (m z) : b.sponge.Travel m z where
  larger {_ X Y} _ hy h := Eventually.of_forall fun i =>
    (b.h i).line_larger (X := grow X) (Y := grow Y) (m i) z h hy
  rad p _ _ X hx h := Eventually.of_forall fun i =>
    ((b.h i).line_rad (X := grow X) (m i) z p hx h).le
  largerWet {_ X Y} W j hp hx hy h := hp.mono fun i hi =>
    (b.h i).reel_larger (W := W) (X := grow X) (Y := grow Y) (m i) z j hx hy h hi
  cross W j _ hp hx hy h := hp.mono fun i hi =>
    (b.h i).reel_cross (W := W) (m i) z j hx hy (grow_cross h) hi
  away {q _ _ X} W j hp hx h _ := hp.mono fun i hi =>
    (b.h i).reel_rad (X := grow X) (W := W) (m i) z j q hx h hi
  slide {_ X _ _ _ _ _} h k j hp hx hu hv := hp.mono fun i hi =>
    (b.h i).reel_slide (X := grow X) (m i) z j hx hi h k hu hv
  move {_ X _ _ _ _ _} h k j e hp hx := hp.mono fun i hi =>
    ((b.h i).reel_move (X := grow X) (m i) z j hx hi h k e).le

lemma cheap {m z ε C} (hx : X.mass < w) (hc : 0 < C) (hs : r.Stub X m z ε C) :
    ∃ y, b.sponge.Cheap w X m z ε C y := by
  classical
  let ok (i) := (g i).Stub (r.box X i) ((r.dRead X m i).ge z) ε C
  let y (i) : r.dCut X i := if h : ok i then h.choose else ⊥
  have hy : ∀ᶠ i in U.f, rdist ((r.dRead X m i).ge z) (y i) ≤ ε := by
    filter_upwards [show ∀ᶠ i in U.f, ok i from hs] with i hi
    rw [show y i = hi.choose from dite_eq_left hi]
    exact hi.choose_spec.1
  refine ⟨y, ?_, hy, ?_⟩
  · intro t ht
    filter_upwards [show ∀ᶠ i in U.f, ok i from hs] with i hi
    refine le_trans ?_ (EReal.coe_le_coe ht.le)
    apply (b.h i).charge (X := grow X) hx hc (y i)
    rw [show y i = hi.choose from dite_eq_left hi]
    exact hi.choose_spec.2
  · intro W hp
    filter_upwards [hp,hy] with i hi h
    exact (b.h i).reel_near (X := grow X) (W := W) (m i) z hx hi h

lemma backs (d) : ∃ h, b.sponge.Backs d h := by
  refine ⟨fun w i => (b.o i).st w (d i), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw t ht
    exact Eventually.of_forall fun i =>
      ((b.h i).cost_st hw (d i)).trans_le (EReal.coe_le_coe ht.le)
  · intro w hw
    exact Eventually.of_forall fun i => (b.h i).rank_st hw (d i)
  · intro p u w hu huw
    exact Eventually.of_forall fun i => (b.h i).rad_st p hu huw (d i)
  · intro w X hx
    refine ⟨(b.C + 2)*Mill.price w (grow X), ?_⟩
    intro t ht
    exact Eventually.of_forall fun i =>
      ((b.h i).static_charge (X := grow X) hx b.pos (d i)).trans (EReal.coe_le_coe ht.le)
  · intro w X hx
    exact Eventually.of_forall fun i => (b.h i).dry_st (X := grow X) hx (d i)
  · intro w X W hx hp
    exact hp.mono fun i hi => (b.h i).wet_st (X := grow X) (W := W) hx hi (d i)

end Barrel
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
