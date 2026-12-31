module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Rudder
public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Tilt

/-!
# Translation of handles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

open _root_.CategoryTheory DG Graph Rep

variable {Q G : Graph} {C : Type*} [Category* C]
open PIT

variable {D : Type} [AddCommGroup D] {eff : D → Prop}
local notation "V" => relief eff


def Rudder.rear (eff : D → Prop) (r : Rudder Q G) : Rudder (Q.box (relief eff)) G where
  turn a := (r.turn a).box (.id _)
  push e i := .horizontal (r.push e i.1) i.2

abbrev roll (Q : Graph) (s : (V).Map V) : (Q.box V).Map (Q.box V) := (Map.id _).box s

namespace Handle

variable {r : Rudder Q G} {α : G.Rep (C ⥤ C)} {X Y Z : (Q.box (relief eff)).Rep C}
local notation "Knob" => Handle (r.rear eff) α

def slip (d : Knob X) (s : (V).Map V) : Knob (X.pre (roll Q s)) where
  grip a := isoMk (fun i => d.key a ((roll Q s).obj i)) <| by
    intro i j g
    have p := (d.grip a).hom.naturality ((roll Q s).map g)
    cases g <;> exact p
  lift g i := d.lift g ((roll Q s).obj i)

def Peg (d : Knob X) (s : (V).Map V) (e : Knob Y) : Prop :=
  ∃ i, e.Locks (d.slip s) (Iso.hom i)

theorem Peg.iso {d : Knob X} {s} {e : Knob Y} {k : Knob Z}
    (p : d.Peg s e) (q : d.Peg s k) : ∃ i, e.Locks k (Iso.hom i) := by
  obtain ⟨i, f⟩ := p
  obtain ⟨j, g⟩ := q
  exact ⟨i ≪≫ j.symm, f.comp g.inv⟩

theorem Peg.id (d : Knob X) : d.Peg (.id _) d := by
  refine ⟨isoMk (fun _ => Iso.refl _) ?_, ⟨fun a => ?_⟩⟩
  · intro i j g
    cases g <;> exact (Category.comp_id _).trans (Category.id_comp _).symm
  · ext i
    change (α.obj a).map (𝟙 _) ≫ (d.key a i).hom = (d.key a i).hom ≫ 𝟙 _
    simp

variable (d : Handle (r.rear eff) α X)

def Peg.pull (d : Knob X) (s : (V).Map V) (i : Y ≅ X.pre (roll Q s)) : Knob Y :=
  (d.slip s).pull i

theorem peg_pull (s : (V).Map V) (i : Y ≅ X.pre (roll Q s)) :
    d.Peg s (Peg.pull d s i) :=
  ⟨i, pull_lock _ i⟩

theorem peg_shift {s t : (V).Map V}
    (δ : ∀ v, (V).edge (s.obj v) (t.obj v))
    (i : Y ≅ X.pre (roll Q s)) (j : Z ≅ X.pre (roll Q t))
    (f : Y ⟶ Z)
    (square : ∀ v, f.app v ≫ j.hom.app v =
      i.hom.app v ≫ X.map (.vertical v.1 (δ v.2))) :
    (Peg.pull d s i).Locks (Peg.pull d t j) f := by
  let k := i.inv ≫ f ≫ j.hom
  have p (v) : k.app v = X.map (.vertical v.1 (δ v.2)) := by
    change i.inv.app v ≫ f.app v ≫ j.hom.app v = _
    rw [square]
    exact (isoAt i v).inv_hom_id_assoc _
  have l : (d.slip s).Locks (d.slip t) k := by
    constructor
    intro a
    ext v
    change (α.obj a).map (k.app v) ≫ _ = _ ≫ k.app _
    rw [p, p]
    exact (d.grip a).hom.naturality (.vertical v.1 (δ v.2))
  have id : f = i.hom ≫ k ≫ j.inv := by simp [k]
  rw [id]
  exact (pull_lock _ i).comp (l.comp (pull_lock _ j).inv)

def Courses {Y : Ray ((Q.box (relief eff)).Rep C)} (d : Knob X)
    (s : I → (V).Map V) (f : ∀ t, Knob (Y.obj t)) : Prop :=
  (∀ t, d.Peg (s t) (f t)) ∧ ∀ i : Seg, (f i.l).Locks (f i.r) (Y.seg i)

private theorem assoc_twice {a b c e f g : C} {l : a ⟶ b} {m : b ⟶ c} {n : c ⟶ g}
    {i : a ⟶ e} {j : e ⟶ f} {k : f ⟶ g} {p : e ⟶ c}
    (x : l ≫ m = i ≫ p) (y : p ≫ n = j ≫ k) : l ≫ m ≫ n = (i ≫ j) ≫ k := by
  rw [← Category.assoc, x, Category.assoc, y, Category.assoc]

theorem courses {u : Tilt eff} {Y Z : Ray ((Q.box V).Rep C)}
    (h : u.Coaches X Y) (s : (V).Map V) (z : Z.Tracks (Y.map (preF (roll Q s)))) :
    ∃ f, d.Courses (Y := Z) (fun t => s.comp (relief.add eff (u.off t))) f := by
  obtain ⟨c⟩ := h
  obtain ⟨k⟩ := z
  let i (t) : Z.obj t ≅ X.pre (roll Q (s.comp (relief.add eff (u.off t)))) := by
    refine (k.app t) ≪≫ isoMk (fun v => isoAt (c.app t) _) ?_
    intro v w g
    have e := (c.app t).hom.naturality ((roll Q s).map g)
    cases g <;> exact e
  refine ⟨_, fun t => d.peg_pull _ (i t), fun σ => d.peg_shift ?_ _ _ _ ?_⟩
  · intro v
    exact ⟨by change eff ((s.obj v + _) - (s.obj v + _)); rw [add_sub_add_left_eq_sub]; exact u.goes σ⟩
  · intro v
    exact assoc_twice
      (congrArg (fun p => p.app v) (k.nat σ))
      (c.nat σ ((roll Q s).obj v))

private theorem add_ext {s t : (V).Map V} (h : ∀ v, s.obj v = t.obj v) : s = t := by
  obtain ⟨s, m⟩ := s
  obtain ⟨t, n⟩ := t
  have : s = t := funext h
  subst t
  have : @m = @n := by
    funext x y e
    cases m e; cases n e; rfl
  rw [this]

abbrev Bearing (d : Knob X) (v : D) (e : Knob Y) :=
  d.Peg (relief.add eff v) e

theorem here : d.Bearing 0 d := by
  have h : relief.add eff 0 = .id _ := add_ext (fun v => add_zero _)
  unfold Bearing
  rw [h]
  exact Peg.id _

theorem bearings {u : Tilt eff} {Y Z : Ray ((Q.box V).Rep C)}
    (h : u.Coaches X Y) (v : D)
    (z : Z.Tracks (Y.map (preF (roll Q (relief.add eff v))))) :
    ∃ f : ∀ t, Knob (Z.obj t), (∀ t, d.Bearing (v + u.off t) (f t)) ∧
      ∀ i : Seg, (f i.l).Locks (f i.r) (Z.seg i) := by
  obtain ⟨f, a, b⟩ := d.courses h _ z
  refine ⟨f, fun t => ?_, b⟩
  have k : (relief.add eff v).comp (relief.add eff (u.off t)) =
      relief.add eff (v + u.off t) := add_ext (fun _ => add_assoc ..)
  unfold Bearing
  rw [← k]
  exact a t

end Handle
end OAI.NumberTheory.Langlands.LatticeModifications.Chord
