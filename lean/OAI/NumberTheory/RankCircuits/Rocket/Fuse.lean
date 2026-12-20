module
public import OAI.NumberTheory.RankCircuits.Mac.Takeoff

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth Igneous ScaleSeq Arena Hearth Dynamo
set_option synthInstance.maxSize 4096

variable {A : Arena topS} {V : A.Obj} {E : EC.Env}
variable (D : Instrument E V)

/-- Sparse emission sufficient to trigger macro launch.
Minimal version; the witness is meant to be the mock optimizer. -/
def Injector (S : V.Pt) : Prop :=
  ∀ {f : Fuel}, f.OK →
    ∃ b, Sparse b ∧ ∃ Y,
      ∀ Z, 2 * D.fire f Y + Y.d S ^ 2 + Y.d Z ^ 2 / 2 ≤
        2 * D.band (topAudible b) (f.mock E) Z + Z.d S ^ 2 + 20

def FitsIgnition (S : V.Pt) (f : Fuel) (X : V.Pt) : Prop :=
  (∀ b, Sparse b → D.band (topAudible b) (f.mock E) X ≤ 1) ∧
  debt E f S X ≤ topS.res (U^1601)

def Tank (S : V.Pt) : Prop :=
  ∀ {f g : Fuel}, f.Swing g →
    ∃ X Y, D.FitsIgnition S f X ∧ D.FitsIgnition S g Y ∧
      X.d Y ≤ topS.res (f.sigma g) + topS.res (f.sigma g/U^59 + U^531) ∧
      ∀ a, |a| ≤ topS.res (U^930) →
        X.tail Y a ≤ Normal.rtail (topS.res (f.sigma g)) a +
          topS.res (f.sigma g/U^59 + U^531)

variable [A.BoxCompact] {D} {S : V.Pt} {f : Fuel}


omit [A.BoxCompact] in
/-- Approximate variant of unary fidelity gap. -/
lemma repulsor (X Y : V.Pt) (L : Loss V)
    (near : ∀ Z, L Y + Y.d X ^ 2 / 2 ≤ L Z + Z.d X ^ 2 / 2 + 3)
    {r} (lr : r ≤ L Y + 3) (Z : V.Pt) :
    2 * r + Y.d X ^ 2 + Y.d Z ^ 2 / 2 ≤ 2 * L Z + Z.d X ^ 2 + 20 := by
  have p : 0 ≤ (1/2 : topS.R) := by cash
  have q : (1/2 : topS.R) ≤ 1 := by cash
  cash [near (Y.seg Z (1/2)), L.convex Y Z p q, Y.d_seg_sq Z X p q]

lemma Injector.cheaper (i : D.Injector S) (t : D.Trade S)
    (ok : f.OK) {X} (h : D.FitsIgnition S f X) :
    ∃ Y, D.CheapSpark f S Y ∧ Y.d X ≤ topS.res (U^810) := by
  obtain ⟨b,s,Y,e⟩ := i ok
  refine ⟨Y,?_⟩
  have up := h.2
  let p := Permit.mk (★(fun _ => False)) 0
  have fr : p.Fresh f := by standardize; intro; simp
  have lo := t.spark_vs (Trail.self D p S) fr ok Y
  unfold debt at up lo
  have a : topS.res (U^1601) + 30 ≤ topS.res (U^1620) := by xrtrop only

  have c : topS.res (U^1601) + 30 ≤ topS.res (U^810)^2 / 2 := by xrtrop only
  unfold CheapSpark debt
  constructor
  · cash [e X, h.1 b s]
  · cash [e X, h.1 b s, show 0 ≤ topS.res (U^810) by rtrop only]

theorem liftOff (t : D.Trade S) (i : D.Injector S) (h : D.Tank S) :
    D.LiftOff S := by
  intro f g sg a ha
  obtain ⟨X,Y,x,y,d,l⟩ := h sg
  obtain ⟨X',x',e⟩ := i.cheaper t sg.left x
  obtain ⟨Y',y',k⟩ := i.cheaper t sg.right y
  refine ⟨X',Y',x',y',?_,?_⟩
  · have m : topS.res (f.sigma g/U^59 + U^531) + 2*topS.res (U^810) ≤
        topS.res (f.sigma g) / topS.res (U^55) + topS.res (U^820) := by
      xrtrop only [sg.sigma_bound, f.sigma_nonneg g]
    cash [X'.d_triangle X Y', X.d_triangle Y Y', Y.d_comm Y']
  · have m : topS.res (f.sigma g/U^59 + U^531) + 2*topS.res (U^810) ≤
        topS.res (U^868) := by
      xrtrop only [sg.sigma_bound, f.sigma_nonneg g]
    cash [X'.abs_tail_sub Y' X Y a,l a ha]

end OAI.NumberTheory.RankCircuits.Harp.Instrument
