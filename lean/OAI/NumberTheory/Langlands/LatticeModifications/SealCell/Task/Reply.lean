module

public import OAI.NumberTheory.Langlands.DG.Cable
public import OAI.NumberTheory.Langlands.LatticeModifications.SealCell.Layer
import OAI.NumberTheory.Langlands.DG.ShapeDiagram.Cable

/-! # Cochain lifting through built maps -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SealCell

open CategoryTheory DG Cable

variable {C D : DGCat.{0}} {K L : Shape} {n : ℤ}

/-- An equation d(u)=a. -/
structure Task (C : DGCat.{0}) (L : Shape) (n : ℤ) where
  a : Cable (L ⤇ C)
  cycle : a.cycle
  degA : a.degree (n+1)

namespace Task

def restrict (t : Task C L n) (f : K ⟶ L) : Task C K n where
  a := pull f t.a
  cycle := cycle.map _ t.cycle
  degA := (f.pull C).map.deg t.degA

structure Reply (t : Task C L n) (u : Cable (L ⤇ C)) : Prop where
  degree : u.degree n
  eqn : u.d = t.a

def Fills (f : K ⟶ L) (t : Task C L n) : Prop :=
  ∀ u, (t.restrict f).Reply u → ∃ v, t.Reply v ∧ pull f v = u

theorem res_id (t : Task C L n) : t.restrict (𝟙 L) = t := by
  cases t; simp [restrict,pull_id]

theorem res_comp (t : Task C L n) {A} (f : A ⟶ K) (g : K ⟶ L) :
    t.restrict (f ≫ g) = (t.restrict g).restrict f := by simp [restrict,pull_comp]

theorem Reply.pullback (f : K ⟶ L) {t : Task C L n} {u} (h : t.Reply u) :
    (t.restrict f).Reply (pull f u) where
  degree := (f.pull C).map.deg h.degree
  eqn := (map_d ..).symm.trans (congrArg (pull f) h.eqn)

variable (t : Task C L n)

def layer : Layer L where
  obj b := {u // (t.restrict b).Reply u}
  pull f u := ⟨pull f u.1, by rw [res_comp]; exact u.2.pullback f⟩
  id _ := Subtype.ext (pull_id _)
  comp _ _ _ := Subtype.ext (pull_comp ..)

theorem fills_iff {A} (f : A ⟶ K) (b : K ⟶ L) :
    Function.Surjective (t.layer.pull (b := b) f) ↔ Fills f (t.restrict b) := by
  constructor
  · intro h u hu
    obtain ⟨v,e⟩ := h ⟨u, by rw [res_comp]; exact hu⟩
    exact ⟨_,v.2, congrArg Subtype.val e⟩
  · intro h u
    obtain ⟨v,hv,e⟩ := h u.1 (by rw [← res_comp]; exact u.2)
    exact ⟨⟨_,hv⟩,Subtype.ext e⟩

open ShapeDiagram

variable {J : Type} [SmallCategory J] (F : J ⥤ Shape)

private theorem inj : t.layer.Injects (cocone F) := by
  intro _ x y h
  apply Subtype.ext
  have e := x.2.eqn.trans y.2.eqn.symm
  exact cable_unique (by have := congrArg Cable.x e; exact this)
    (by have := congrArg Cable.y e; exact this) (fun i => congrArg Subtype.val (h i))

lemma eq_heq {a b : K ⟶ L} (e : a = b)
    {x : t.layer.obj a} {y : t.layer.obj b} (h : x ≍ y) : x.1 = y.1 := by
  subst b
  rw [eq_of_heq h]

private theorem glue : t.layer.Glues (cocone F) := by
  intro b x h
  let s := t.restrict b
  let r := (cocone F).ι.app
  have h' i : (s.restrict (r i)).Reply (x i).1 := by
    dsimp only [s]
    rw [← res_comp]
    exact (x i).2
  have xa i : (x i).1.x = ((r i).pull C).obj s.a.x := congrArg Cable.x (h' i).eqn
  have ya i : (x i).1.y = ((r i).pull C).obj s.a.y := congrArg Cable.y (h' i).eqn
  obtain ⟨v,dv,vx,vy,e⟩ := cable_glue (fun i => (x i).1)
    (fun i j f => t.eq_heq ((cocone F).w_assoc f b) (h i j f))
    xa ya (fun i => (h' i).degree)
  refine ⟨⟨v, dv, cable_unique vx vy (fun i => ?_)⟩,fun i => Subtype.ext (e i)⟩
  · exact (map_d ..).trans ((congrArg d (e i)).trans (h' i).eqn)

theorem cartesian : t.layer.Cartesian :=
  fun _ _ F _ hc => Layer.Descends.transfer (isColimit F) hc
    (Layer.descends _ (isColimit F) (inj t F) (glue t F))

theorem built_fills {T : Shape} {s : Site T} {k : K ⟶ L} {z : L ⟶ T}
    (hb : s.Built k z)
    (hf : ∀ ⦃A B⦄ (f : A ⟶ B), s.free f → ∀ b, Fills f (t.restrict b))
    (hl : ∀ i (u : s.B i ⟶ L), s.ok i (u ≫ z) → Fills (s.tile i) (t.restrict u)) :
    Fills k t := by
  rw [← res_id t, ← fills_iff]
  exact t.layer.built_surjective hb t.cartesian
    (fun _ _ f h b => (t.fills_iff ..).mpr (hf f h b))
    (fun i u h => (t.fills_iff ..).mpr (hl i u h))

end Task
end OAI.NumberTheory.Langlands.LatticeModifications.SealCell
