module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.SquareLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Gait

/-!
# Dispatch square
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply Travel _root_.CategoryTheory
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
variable {S : Theme I} {T : Theme J}
variable {x : Years K S} {b : U.Branch V} {y : Years K T}

variable [Serre.Available.{0}]
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {β : TempoBand U} {γ : TempoBand V}
variable {A : S.Patch} {B : T.Patch} {g F : Face}
variable {u u' : x.Layouts} {v v' : y.Layouts}
variable {i : S.Pad U} {j : T.Pad V}

theorem Shift.board_resize (k : Shift x b y) (u : x.Layouts) (v : y.Layouts)
    (B : T.Patch) (i : S.Pad U) :
    (k.resize u v).board B i = k.board B i := by
  refine congrArg Classical.epsilon ?_
  funext n
  apply propext
  exact ⟨fun h => ⟨h.ok, h.links.resize x.asWorn y.asWorn⟩,
    fun h => ⟨h.ok, h.links.resize u v⟩⟩

variable [SealLaw] [Lab.BookLaw] [EnlargeLaw] [DayLaw]
    [BareLaw] [Theme.GrowLaw] [CableKit] [EnlargeSquareLaw]

theorem Years.Growth.dispatch (wx : x.Growth U u u') (wy : y.Growth V v v')
    (k : Shift x b y) {r : Face → ℝ}
    (h : (k.resize u v).Crossing β γ p q s A B g F r)
    (h' : (k.resize u' v').Crossing β γ p q s A B g F r)
    (hi : OnRamp b β γ A g F i) (hj : B.Fits γ g F j)
    (le : i.tempo.roll b ≤ j.tempo) (c : Seal.Mode) :
    CommSq ((bareDepot K c).dispatch (k.resize u v) B g F i j)
      (x.enlarge U u u' c g i.data)
      (y.enlarge V v v' c g j.data)
      ((bareDepot K c).dispatch (k.resize u' v') B g F i j) := by
  have n := h.board hi.fits
  have n' := h'.board hi.fits
  unfold Depot.dispatch
  rw [Shift.board_resize] at n n'
  rw [Shift.board_resize, Shift.board_resize]
  exact (wx.emit wy k (h.air hi n) (h'.air hi n') c).horiz_comp
    (wy.walk h.right h'.right (n.fits hi) hj le c)

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
