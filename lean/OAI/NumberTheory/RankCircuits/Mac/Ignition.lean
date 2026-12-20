module
public import OAI.NumberTheory.RankCircuits.Hearth.Play
public import OAI.NumberTheory.RankCircuits.Mac.Base
public import OAI.NumberTheory.RankCircuits.Mac.Swing
public import OAI.NumberTheory.RankCircuits.Leaf.NormalResidue

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Igneous Growth ScaleSeq Hearth Arena Dynamo
set_option synthInstance.maxSize 4096

variable {A : Arena topS} {E : EC.Env} {V : A.Obj} [A.BoxCompact]

variable (D : Instrument E V)

def spark (f : Fuel) (X : V.Pt) :=
  (D.fire f).prox Weights.unary (fun _ => X)

@[legal] theorem legal_spark : Legal (@spark A E V _) := by unfold spark; legal

theorem spark_gap (f) (X Y) :
    D.fire f (D.spark f X) + (D.spark f X).d X ^ 2/2 +
      (D.spark f X).d Y ^ 2/2 ≤ D.fire f Y + Y.d X ^ 2/2 := by
  simpa only [fid,Weights.E_const,spark] using
    (D.fire f).gap Weights.unary (fun _ => X) Y

theorem Trail.fired_spark {D : Instrument E V} {p S X}
    (h : D.Trail p S X) {f} (e : p.Allows (.burn f 1)) :
    D.Fired p S (.burn f 1) (D.spark f X) :=
  ⟨Weights.unary,fun _ => X,e,fun _ => h, by rw [cost_burn_one]; rfl⟩

/-- Macro launch from passive prefix. Half the nominal d² is
`f.base E`. Fired outputs are allowed arbitrary prior history.
`motion` and `normal` include unary and mixed-sign pairs. -/
structure Launch (S : V.Pt) : Prop where
  lower {p X} : D.Trail p S X → ∀ {f}, p.Fresh f →
    ∀ {q Y c}, D.Fired q S (.burn f c) Y →
      f.base E ≤ Y.d X ^ 2 / 2 + topS.res (3 * W^5)
  upper {p X} : D.Trail p S X → ∀ {f}, p.Fresh f → f.OK →
    D.fire f (D.spark f X) + (D.spark f X).d X ^ 2 / 2 ≤
      f.base E + topS.res (3 * W^5)
  hot {p X} : D.Trail p S X → ∀ {r t}, r ∉ p.rows → |t| ≤ clockCap →
    ∀ {u}, 0 ≤ u → u ≤ 4*T → ∀ {q Y c},
      D.Fired q S (.burn (.one r (t-u)) c) Y →
        topS.res u ≤ (D.spark (.one r t) X).d Y + topS.res (u/U^50 + U^840)
  motion {p X} : D.Trail p S X → ∀ {f g}, p.Fresh f → f.Swing g →
    |(D.spark f X).d (D.spark g X) - topS.res (f.sigma g)| ≤
      topS.res (f.sigma g/U^50 + U^840)
  normal {p X} : D.Trail p S X → ∀ {f g}, p.Fresh f → f.Swing g →
    ∀ {a}, |a| ≤ topS.res (U^930) →
      |(D.spark f X).tail (D.spark g X) a - Normal.rtail (topS.res (f.sigma g)) a| ≤
        topS.res (U^905)

end OAI.NumberTheory.RankCircuits.Harp.Instrument
