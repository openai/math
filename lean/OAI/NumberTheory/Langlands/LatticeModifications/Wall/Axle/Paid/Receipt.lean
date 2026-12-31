module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Color

/-!
# Global readings of a paid height
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

set_option autoImplicit false

open AG Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R}


variable {D : Setting R} {a : Axle D S} {b : a.Float} {Z : Screen D S}
variable {L : ℕ} {T : Trait S} {Y : Space R.k}

open Heat VHeight

def Paid (b : a.Float) (L : ℕ) (h : VHeight (Z.param T)) : Prop :=
  ∀ {F : FieldOver R.toGround} {C : Scene S F} {t N s} {g : Tariff D C}
    (x : Z.space F.ring) (hx) {p},
    Watches b T L s t N g →
    (Z.param T).val x = (t : F.ring) →
    Fare a Z s L g x p →
    h F.naturalEnv ⟨x,hx⟩ = p

variable {h : VHeight (Z.param T)}
variable [GreenLaw R.k] [AnchorAPI R.k] [NeZero Z.level] [CabinLaw S] [FlightLaw S]

lemma Paid.receipt (cz : Charted Z.space)
    (LAND : Painted (land S)) (LAYER : Painted Z.space)
    (ch : Charted (heat b Z)) (good : a.Good)
    (setup : SetUp a Z L) (ab : Abundant S Z.level) (seen : Seen b T L)
    (p : Paid b L h) (green : h.Verdant) (nn : 0 ≤ h) :
    Ledger b L T h := by
  obtain ⟨F,C,g,s,t,N,w⟩ := seen
  have fare (x : Z.space F.ring) (hx) (now : (Z.param T).val x = (t : F.ring)) :
      Fare a Z s L g x (h F.naturalEnv ⟨x,hx⟩) := by
    obtain ⟨_,f⟩ := fare_exists (s := s) (g := g) (a := a) (x := x)
      setup.high ab w.small now
    rwa [p _ _ w now f]
  refine ⟨green,nn,?_,?_,?_,p⟩
  · intro A x hx ne
    by_contra hn
    apply ne
    refine scope_eq cz green (GreenLaw.zero _) w.ne w.small
      ((closed_shade a.b Z.level).isOpen_compl.preimage
        (continuous_ptMap Z.base)).isLocallyClosed ?_ A x hx hn
    intro y hy now off
    erw [Set.mem_preimage,center_red,spot_map] at off
    exact (fare _ _ now).off w off
  · intro A x hx d port dry
    refine scope_eq cz green (GreenLaw.zero _) w.ne w.small
      (LAYER.closed (gate Z a.b d)).isLocallyClosed ?_ A x hx port
    intro y hy now mem
    erw [center_red] at mem
    exact (fare _ _ now).dry setup w (LAYER.distinct mem) dry
  · intro A x hx d u z port wet zero time eq
    let x' : heat b Z A.R := ⟨(x,u,z,loft.zero), Prod.ext time eq⟩
    refine scope_eq ch (green_over ch green left) (green_sip ch good T left coord)
      w.ne w.small
      (((LAYER.closed (gate Z a.b d)).preimage (continuous_ptMap left)).inter
       ((LAND.closed (Axle.zero S)).preimage (continuous_ptMap coord))).isLocallyClosed
      ?_ A x' hx ?_
    · rintro y hy now ⟨gate,center⟩
      erw [Set.mem_preimage,center_red,spot_map] at gate center
      erw [left.naturality] at gate
      erw [coord.naturality] at center
      exact (fare _ _ now).wet setup w now (LAYER.distinct gate) (LAND.distinct center)
        wet _ hy rfl
    · constructor
      · rw [Set.mem_preimage,ValEnv.center,ptMap_point]
        exact port
      · rw [Set.mem_preimage,ValEnv.center,ptMap_point]
        exact zero

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle
