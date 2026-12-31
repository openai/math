module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Stride
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Toss

/-!
# Square for sending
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

variable [SealLaw] [Lab.BookLaw] [EnlargeLaw] [DayLaw]
    [BareLaw] [Theme.GrowLaw] [CableKit] [EnlargeSquareLaw]
variable {r r' : ℝ}

namespace Years.Growth

theorem delivery (wx : x.Growth U u u') (wy : y.Growth V v v') (k : Shift x b y)
    (h : (k.resize u v).Delivers p q s B g F i j r)
    (h' : (k.resize u' v').Delivers p q s B g F i j r')
    (c : Seal.Mode) :
    CommSq ((bareDepot K c).dispatch (k.resize u v) B g F i j)
      (x.enlarge U u u' c g i.data)
      (y.enlarge V v v' c g j.data)
      ((bareDepot K c).dispatch (k.resize u' v') B g F i j) := by
  obtain ⟨β,γ,A,w,d,hi,hj,e,_⟩ := h
  obtain ⟨_,_,_,_,d',hi',hj',_⟩ := h'
  exact wx.dispatch wy k d
    ⟨d.left.replant u' (d'.left.grown hi'.fits),
      d.right.replant v' (d'.right.grown hj'),
      d'.ignited,d.lets.resize u' v'⟩ hi hj e c

variable {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ l, UFrame (H l)}
    {π : (W.bind Z).Reindex V}

theorem sendOff (wx : x.Growth U u u') (wy : y.Growth V v v') (k : Shift x b y)
    (h : (k.resize u v).Fires p q s B π g F i j r)
    (h' : (k.resize u' v').Fires p q s B π g F i j r')
    (c : Seal.Mode) :
    Lab.Slab W
      ((bareDepot K c).crowd (y.resize v) π g j.data).A
      ((bareDepot K c).crowd (y.resize v') π g j.data).A
      (x.enlarge U u u' c g i.data)
      ((bareDepot K c).sendOff (k.resize u v) B π g F i j)
      ((bareDepot K c).sendOff (k.resize u' v') B π g F i j)
      (fun l => (y.pull (π.piece l)).enlarge (Z l)
        (v.pull (π.piece l)) (v'.pull (π.piece l)) c g (j.data.pull (π.piece l))) := by
  have t := wy.scan h.choir h'.choir c
  have z := wx.delivery wy k h.delivers h'.delivers c
  exact ⟨t.cheap,(z.horiz_comp (.mk' t.eq)).w'⟩

end Years.Growth
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
