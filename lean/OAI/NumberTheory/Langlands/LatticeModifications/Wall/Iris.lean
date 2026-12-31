module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Siren
public import OAI.NumberTheory.Langlands.AG.Equiv
public import OAI.NumberTheory.Langlands.AG.SchemeFpqc
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ReelBake
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tar
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Light
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Years
public import OAI.NumberTheory.Langlands.AG.GD.Temple
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Truncate
import OAI.NumberTheory.Langlands.AG.CoreAffine
import OAI.NumberTheory.Langlands.AG.Affine

/-! # Agreement testing with universal badge covers -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

section
variable {k : Type} [CommRing k] (p : ℕ)
  [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  {X Y Z : Space k} [PerfectLocal p X] [FpqcSheaf Y]

set_option backward.isDefEq.respectTransparency.types false in
lemma desc_perfect {ι : Type*} {A : ι → CommAlgCat.{0} k} [∀ i, PerfectRing (A i) p]
    (x : ∀ i, X (A i))
    (h : FpqcJoint fun i => ofPoint (x i)) (y : ∀ i, Y (A i))
    (a : ∀ i j {B : CommAlgCat.{0} k} [PerfectRing B p] (f : A i ⟶ B) (g : A j ⟶ B),
        X.map f (x i) = X.map g (x j) → Y.map f (y i) = Y.map g (y j)) :
    ∃ t : X ⟶ Y, ∀ i, t.app (x i) = y i := by
  refine (h.exists_desc (fun i => ofPoint (y i)) ?_).imp ?_
  · intro i j _ f g e
    have k : pb.fst (ofPoint (x i)) (ofPoint (x j)) ≫ ofPoint (y i) =
        pb.snd .. ≫ ofPoint (y j) :=
      PerfectLocal.hom_ext p (fun _ _ z => a _ _ _ _ z.property)
    exact congrArg (·.app ⟨⟨f,g⟩,e⟩) k
  · intro t e i
    simpa using congrArg (·.app (𝟙 _)) (e i)


end

namespace Eon.Valid

variable {R : Roster} {S : Shape R} {a : ℕ} {q : Eon}

structure Footing (h : q.Valid S a) (i : R.I) where
  A : R.Alg
  [perfect : PerfectRing A R.p]
  z : h.piece i A
  b : Badge S A
  w : h.Named i b z

attribute [instance] Footing.perfect

def Footing.Universal {h : q.Valid S a} {i : R.I} (k : h.Footing i) :=
  FpqcSurj (ofPoint k.z)

end Eon.Valid
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

end

/-! # Universal badge covers -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {a : ℕ} {q : Eon}

/-- Ability to lift raw matrices. -/
lemma Shape.forget_full (l : ℕ) {A : R.Alg} :
    Function.Surjective ((S.forget (m:=l) le_top).app (A:=A)) := by
  cases l with
  | zero =>
    have : Subsingleton (R.Jet ((0 : ℕ) : ℕ∞) A) := inferInstanceAs (Subsingleton (R.Jet 0 A))
    intro _
    refine ⟨fun _ => (1,1), funext fun _ => Prod.ext (funext fun _ => ?_) ?_⟩ <;>
      exact funext fun _ => Units.ext (Matrix.ext fun _ _ => Subsingleton.elim ..)
  | succ l =>
    exact fun x => ⟨_, Shape.forget_pad (by positivity) le_top x⟩

namespace Eon.Valid
variable [ChartedAPI R.k] [ReelBase R] [WrapAPI R.k] [CourtyardAPI R.k]
  (h : q.Valid S a) (i : R.I)

omit [ChartedAPI R.k] [WrapAPI R.k] [CourtyardAPI R.k] in
lemma piece_affine : IsAffine (h.piece i) :=
  (ReelBase.branch h i).finiteMap.affine.isAffine (S.atlas_affine _)

lemma piece_perfectLocal : PerfectLocal R.p (h.piece i) := by
  have := (h.piece_affine i).scheme
  have := (h.piece_charted i).isPerfect R.p
  infer_instance

lemma piece_arr_perfectLocal : PerfectLocal R.p (h.ppAct i).gd.arr :=
  have := h.piece_perfectLocal i
  perfectLocal_pb ..

variable [S.SirenLaw] [Subsingleton R.I]


omit [ChartedAPI R.k] [ReelBase R] [WrapAPI R.k] [CourtyardAPI R.k] in
lemma names {A : R.Alg} [PerfectRing A R.p] (z : h.piece i A) :
    ∃ (B : R.Alg) (_ : PerfectRing B R.p) (φ : A ⟶ B), FpqcSurj (Spec.map φ) ∧
      ∃ b, h.Named i b ((h.piece i).map φ z) := by
  obtain ⟨x,e⟩ := Shape.forget_full _ ((pb.snd ..).app z)
  obtain ⟨B,t,φ,f,s,b,w,_⟩ := (h.detector i).lift x z e
  refine ⟨B,t,φ,?_,b,w⟩
  let c : FlatCover A := {
    I := Unit
    B := fun _ => B
    f := fun _ => φ
    flat := fun _ => f
    cover := fun p => ⟨(),s p⟩
  }
  exact fun _ y => (c.joint y).mono fun _ v => v.choose_spec

lemma footing : ∃ k : h.Footing i, k.Universal := by
  have := (h.piece_charted i).isPerfect R.p
  obtain ⟨A,⟨j⟩⟩ := h.piece_affine i
  have := (isPerfect_spec ..).mp ((OpenImm.of_isIso j.hom).isPerfect R.p)
  obtain ⟨B,s,φ,f,b,w⟩ := h.names i (j.hom.app (𝟙 A))
  refine ⟨⟨B,_,b,w⟩,?_⟩
  change FpqcSurj (ofPoint ((h.piece i).map φ _))
  erw [← j.hom.naturality]
  convert f.comp (show FpqcSurj j.hom from ?_)
  · exact hom_ext fun _ ψ => (j.hom.naturality ψ φ).symm
  exact fun _ y => .of_forall fun _ => ⟨_, hom_inv_app j _⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid

end

/-! # Temple probes on a branch -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O : Layer S} {D : Setting R} {q : Eon} {a : ℕ}

structure Eon.Valid.Iris (h : q.Valid S a) (i : R.I) (p : Reading D O) where
  J : Type
  [finite : Finite J]
  le : (O.level : ℕ∞) ≤ q.l
  y : J → D.Dye Unit
  clear (j) : h.Clear (y j)
  cover : ∀ δ ∈ R.band a, ∀ d, ∃ j, (y j).mass = δ ∧ d ∈ (y j).hit ()
  f : J → (h.piece i ⟶ O.sp)
  map (j) : GD.Map (h.ppAct i).gd O.spAct.gd (f j)
  temple (j) : (map j).Temple
  actor (j) {A} (u : (h.ppAct i).gd.arr A) :
    ((map j).arr.app u).actor = Actor.lower le u.val.1.actor
  pick (j) {A : R.Alg} [PerfectRing A R.p] (b : Badge S A) (z) :
    h.Named i b z → ∀ d ∈ (y j).hit (), (f j).app z = p.pick b.inspector d

attribute [instance] Eon.Valid.Iris.finite

class Shape.IrisAPI (S : Shape R) : Prop where
  prism {O : Layer S} {D : Setting R} (ho : O.Valid) (hl : 1 ≤ O.level) (hp : D.Portrait)
    (p : Reading D O) (i : R.I) (a l : ℕ) :
    ∃ x : Years S a l, Nonempty (x.2.1.Iris i p)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

end
