module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.OrbitLaw
public import OAI.NumberTheory.Langlands.AG.Cup.Stage
import OAI.NumberTheory.Langlands.AG.GD.Composition

/-! Full crossing on cartesian stages. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open Langlands

open Langlands.AG _root_.CategoryTheory Space
variable {R : Roster} (S : Shape R)
  {X : Space R.k} {G : GD X}

/-- Lift the fitting action on a cartesian stage. -/
public lemma action_cart {l : ℕ∞} {f : X ⟶ S.atlas l} {F : G.Map (S.gd l) f}
    (h : Cup.Cart F) :
    ∃ P : Reframe l (S.zeroInput X), P.Equivariant (S.atlasAct l) f ∧
      ∀ {A : R.Alg} (x : X A) (a : S.Actor l A) (ha : a.Fits 0),
        ∃ b : G.arr A, G.src.app b = x ∧ (F.arr.app b).actor = a ∧
          G.tgt.app b = P.act a x ha := by
  have exist {A : R.Alg} (a : S.Actor l A) (x : X A) (ha : a.Fits 0) :
      ∃ b, F.arr.app b = ⟨f.app x,a,ha⟩ ∧ G.src.app b = x :=
    h.pb.exists_app ⟨_,a,ha⟩ x rfl
  choose lift eq src using @exist
  have actor {A} (a : S.Actor l A) (x : X A) (ha : a.Fits 0) :
      (F.arr.app (lift a x ha)).actor = a := congrArg _ (eq a x ha)
  have only {A} {a : S.Actor l A} {x : X A} {ha : a.Fits 0} {b}
      (u : G.src.app b = x) (v : (F.arr.app b).actor = a) : lift a x ha = b := by
    apply h.pb.app_ext
    · rw [eq]
      exact Reframe.Arrow.ext ((F.src b).trans (congrArg _ u)).symm v.symm
    · rw [src,u]
  let P : Reframe l (S.zeroInput X) := {
    act := fun a x ha => G.tgt.app (lift a x ha)
    app_act := fun _ _ _ => rfl
    map_act := by
      intro A B φ a x ha
      rw [← G.tgt.naturality]
      apply congrArg
      symm
      apply only
      · erw [G.src.naturality,src]
      · erw [F.arr.naturality,eq]
        rfl
    act_one := by
      intro A x
      have e : lift 1 x (Actor.fits_one _) = G.id.app x := by
        apply only (by simp)
        rw [F.map_id]
        rfl
      rw [e,G.tgt_id]
    act_mul := by
      intro A a b x ha hb
      let p := lift b x hb
      let q := lift a (G.tgt.app p) ha
      have c : G.tgt.app p = G.src.app q := (src ..).symm
      have e : lift (a*b) x (ha.mul hb) = G.comp p q c := by
        apply only
        · rw [G.src_comp]
          exact src ..
        · rw [F.comp]
          exact congrArg₂ (·*·) (actor ..) (actor ..)
      rw [e,G.tgt_comp]
  }
  refine ⟨P, Reframe.equivariant_mk (fun _ => rfl) ?_, fun x a ha => ⟨_,src ..,actor ..,rfl⟩⟩
  intro A a x ha
  change f.app (G.tgt.app _) = _
  erw [← F.tgt,eq]
  rfl

public lemma crossing_cart [S.CrossingLaw] {l : ℕ} [NeZero l]
    {f : X ⟶ S.atlas l} {F : G.Map (S.gd l) f}
    (h : Cup.Cart F) (hx : Charted X) (hd : DimLE X (S.overhead l))
    (hi : IrreducibleSpace X.Pt)
    (x x' : X (baseAlg R.k)) (y y' : S.atlas ⊤ (baseAlg R.k))
    (e : (S.forget le_top).app y = f.app x)
    (e' : (S.forget le_top).app y' = f.app x') :
    ∃ (a : S.Actor ⊤ (baseAlg R.k)) (ha : a.Fits 0) (b : G.arr (baseAlg R.k)),
      G.src.app b = x ∧ G.tgt.app b = x' ∧
      (F.arr.app b).actor = Actor.lower le_top a ∧ ha.act y = y' := by
  obtain ⟨P,k,v⟩ := S.action_cart h
  obtain ⟨a,ha,hy,e⟩ := CrossingLaw.transitive hx hd hi k x x' y y' e e'
  obtain ⟨b,h₁,h₂,h₃⟩ := v x _ (ha.lower le_top)
  exact ⟨a,ha,b,h₁,h₃.trans e,h₂,hy⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
