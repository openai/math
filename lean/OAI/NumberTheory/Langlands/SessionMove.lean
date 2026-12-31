module

public import OAI.NumberTheory.Langlands.Panel.Session
public import OAI.NumberTheory.Langlands.SplitGate
public import OAI.NumberTheory.Langlands.ConeDefs

/-!
# Moving macroscopic flags

* `Ray` bundles raw cut maps and their limit action on cuts and flags.
* Turns: gates (permutations) allowed to vary by layout block.
* Split flags: levels split over layout.
* Grading and conveyance: changing root object by grading or relation.
-/

@[expose] public section
noncomputable section
open Filter Topology

namespace OAI.NumberTheory.Langlands.CutSeq

variable {τ : Type*} {U : UFrame τ}

/-- Family of maps on cuts. -/
structure Ray (X Y : CutSeq U) where
  atIndex (i : τ) : X.L i → Y.L i

namespace Ray

variable {X Y : CutSeq U} (r : Ray X Y)

/-- Limit action, if well-defined. -/
def cut (x : X.lat) : Y.lat :=
  Y.lim fun i => r.atIndex i ((X.lim_surjective x).choose i)

/-- Action on flags, if well-defined. -/
def act (x : Score2 X.lat) : Score2 Y.lat := by
  letI : Nonempty (Score2 Y.lat) := ⟨0⟩
  exact Classical.epsilon fun y => ∀ t, y.ge t = r.cut (x.ge t)

instance : CoeFun (Ray X Y) (fun _ => Score2 X.lat → Score2 Y.lat) := ⟨act⟩

/-- Well-defined rank-preserving monotone cut map, acting on flags. -/
structure Sound : Prop where
  cut_lim (x : ∀ i, X.L i) : r.cut (X.lim x) = Y.lim fun i => r.atIndex i (x i)
  monotone : Monotone r.cut
  rk (x) : rk (r.cut x) = rk x
  top : r.cut ⊤ = ⊤
  bot : r.cut ⊥ = ⊥
  ge (x t) : (r x).ge t = r.cut (x.ge t)
  contraction : ConeContraction (fun x => r x)
  zero : r 0 = 0
  norm (x) : dist (r x) 0 = dist x 0

/-- It also acts by isometries. -/
structure Rigid : Prop extends r.Sound where
  sup (x y) : r.cut (x ⊔ y) = r.cut x ⊔ r.cut y
  inf (x y) : r.cut (x ⊓ y) = r.cut x ⊓ r.cut y
  isometry : Isometry (fun x => r x)

end Ray
end OAI.NumberTheory.Langlands.CutSeq

namespace OAI.NumberTheory.Langlands.Panel.Session

variable {τ : Type} {U : UFrame τ} {Ω : τ → Type} (S : Session U Ω)
  {ι κ : τ → Type}

/-- Global gate sequence. -/
def gate (e : ∀ i, Equiv.Perm (Ω i)) : CutSeq.Ray S.cuts S.cuts where
  atIndex i := (((S.P i).gate (e i)).app (S.X i)).hom.push

/-- Turn: layout-dependent gates, by conjugation. -/
def turn [∀ i, Finite (ι i)] (L : S.Layouts ι) (e : ∀ i, ι i → Equiv.Perm (Ω i)) :
    CutSeq.Ray S.cuts S.cuts where
  atIndex i := ((S.P i).turnRel (L i) (e i)).push

/-- Split cuts: closure of packed stable cuts. -/
def splitCuts (L : S.Layouts ι) : Set S.cuts.lat :=
  letI := Ranked.metricSpace S.cuts.lat
  closure {a | ∃ x : ∀ i, Sb ((S.P i).J (L i).obj),
    (∀ i, ((S.P i).J.splitMap (L i).split).Stable (x i)) ∧
    (S.cuts.lim fun i => ((S.P i).J.relMap (L i).pack).push (x i)) = a}

/-- Flag split over the layout. -/
def SplitScore (L : S.Layouts ι) (x : S.Flag) : Prop :=
  ∀ t, x.ge t ∈ S.splitCuts L

variable {Y : ∀ i, S.C i}

/-- Change root by a relation, intended of vanishing defect. -/
def convey (hY : S.Suitable Y) (R : ∀ i, RelA (S.X i) (Y i)) :
    CutSeq.Ray S.cuts (S.focus Y hY).cuts where
  atIndex i := ((S.P i).J.relMap (R i)).push

/-- Vanishing defect. -/
def Good (R : ∀ i, RelA (S.X i) (Y i)) : Prop :=
  Tendsto (fun i => (R i).defect (len _)) U.f (𝓝 0)

variable [∀ i, Fintype (κ i)] [∀ i, LinearOrder (κ i)]

/-- Change root by a grading. -/
def grade (hY : S.Suitable Y) (G : ∀ i, Grading (S.X i) (Y i) (κ i)) :
    CutSeq.Ray S.cuts (S.focus Y hY).cuts where
  atIndex i := ((S.P i).exactJ.gradingMap (G i)).grSub

/-- Copying a layout through the grading. -/
def Copies (G : ∀ i, Grading (S.X i) (Y i) (κ i)) (L : S.Layouts ι)
    (M : ∀ i, Layout (Y i) (ι i)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, (G i).Copies (len _) (L i) (M i) ε

end OAI.NumberTheory.Langlands.Panel.Session
