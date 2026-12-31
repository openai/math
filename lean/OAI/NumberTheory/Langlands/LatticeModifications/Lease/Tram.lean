module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Cab
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Depot
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Routes

/-!
# Scalar train through a paid hop or stair
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lease

open Cuisine Primetime Stereo Tide PIT Supply Emission
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {T : Theme I} {U : UFrame I} {T' : Theme J} {V : UFrame J}
variable {x : Years K T} {y : Years K T'} {t : Twin}
variable {m : T.Records} {n : T'.Records}

open Cuisine.Terminus

def plan (z : Zoom t Z) : Cuisine.Terminus.Map Bool where
  twin := shape t
  wide := z.σ.Wide
  S := z.lane
  T i := z.lane (!i)
  slots i := by
    cases i
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
  pose := z.lease
  width _ _ _ h := h.wide

omit [Serre.Available] in
lemma plan_subface {z : Zoom t Z} (sound : z.σ.Sound) (i) :
    t.face.onSlots ((plan z).S i) = subface t i :=
  (bay_avenue sound i).fx

def car (t : Twin) (r : Recipe U (x.lamp m) Z) (k : Bool → XP.Narrow x) :
    Cart x U t.face m Z Bool :=
  ⟨r,k⟩

lemma car_wage (z : Zoom t Z) (r : Recipe U (x.lamp m) Z) (k : Bool → XP.Narrow x) (i) :
    (car t r k).wage (plan z) i = Lease.salary z r k i := rfl

variable {z : Zoom t Z}
variable [GeneralizedBooleanAlgebra Z]
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {r : Recipe U (x.lamp m) Z} {v : Recipe V (y.lamp n) Z}
variable {k : Bool → XP.Narrow x} {e : Bool → XP.Narrow y}

lemma PairRoom.permit (a : PairRoom z p s r k) (i) :
    Permit (k i) U t.face m p s (z.lane i) (z.lease i) := by
  have pair := bay_avenue a.sound i
  have eq : t.face.onSlots (z.lane i) = _ := pair.fx
  refine ⟨z.aperture i,?_,?_⟩
  · rw [eq]
    exact a.backed i
  · intro w b pose
    rw [opening,eq]
    exact (pose.project pair).live pair.run (a.pos i)

variable [Coast] (law : Whistle)
include law

lemma PairRoom.stop (a : PairRoom z p s r k) :
    Stop (plan z) (car t r k) :=
  depot law rfl a.ready (fun _ w => w.1) a.live a.switching a.permit

lemma PairHop.along {b : U.Branch V} {f : Shift x b y} {c}
    (a : PairRoom z p s r k) (a' : PairRoom z q s v e)
    (h : PairHop z f c p q s r v k e) :
    Along (plan z) (car t r k) (car t v e) (Bight.lens h.plug) c := by
  apply Along.lens a.ready.xy (a.stop law) a'.ready.xy (a'.stop law)
    h.positional h.stable h.air.rate h.cross
  intro i
  rw [plan_subface a.sound]
  exact h.tw i

lemma PairStair.along {n : T.Records} {v : Recipe U (x.lamp n) Z}
    (a : PairRoom z p s r k) (a' : PairRoom z p s v k)
    (h : PairStair z p s r v k) :
    Along (plan z) (car t r k) (car t v k) (Bight.rise x U t.face m t.face n) 1 := by
  apply Along.rise a.ready.xy (a.stop law) a'.ready.xy (a'.stop law)
    h.toStair.rise h.incl.aug.rate h.cross rfl
  intro i
  rw [plan_subface a.sound]
  exact h.aligns i

end OAI.NumberTheory.Langlands.LatticeModifications.Lease
