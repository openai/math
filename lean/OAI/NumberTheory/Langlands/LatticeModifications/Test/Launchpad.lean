module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Push
public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Streak
import OAI.NumberTheory.Langlands.DG.Pointwise

/-! # Tester streak from packet transitions -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test
open Chord _root_.CategoryTheory DG

-- Control projection reductions
set_option backward.isDefEq.lazyProjDelta false

variable {ι : Type} (S : Test ι)

/-- Natural transformations of pushes also lift to the enhanced category. -/
structure Launchpad where
  map {m n : S.Push} (α : m.move.f ⟶ n.move.f) : m.core.T ⟶ n.core.T
  comp {m n p} (α : m.move.f ⟶ n.move.f) (β : n.move.f ⟶ p.move.f) :
    @map m p (α ≫ β) = @map m n α ≫ @map n p β
  gen (m : S.Push) : S.gen ⋙ m.core.T.h ≅ m.move.f ⋙ S.gen
  app {m n : S.Push} (α : m.move.f ⟶ n.move.f) (x) :
    atV (@map m n α) (S.gen.obj x) ≫ (gen n).hom.app x =
      (gen m).hom.app x ≫ S.gen.map (α.app x)
  value {m n : S.Push} (α : m.move.f ⟶ n.move.f) :
    m.s ≫ α = n.s → m.core.s ≫ @map m n α = n.core.s
  unit (m : S.Push) : IsIso m.s → IsIso m.core.s

structure Pulse where
  push (t : I) : S.Push
  seg (s : Seg) : (push s.l).move.f ⟶ (push s.r).move.f
  half (s) : seg s.L ≫ seg s.R = seg s
  unit : IsIso (push all.l).s
  span : (push all.l).s ≫ seg all = (push all.r).s

variable [PushLaw] {S}

namespace Pulse

variable (p : S.Pulse) (l : S.Launchpad) (C : DGCat.{0})

open Collapse

structure Span {A : Type} [Category.{0} A] {x : A} (f : I → A) (a : ∀ t, x ⟶ f t) where
  seg (s : Seg) : f s.l ⟶ f s.r
  half (s) : seg s.L ≫ seg s.R = seg s
  unit : IsIso (a all.l)
  eq : a all.l ≫ seg all = a all.r

abbrev Across {D : DGCat.{0}} (a : I → Mark D) :=
  Span (fun t => (a t).T) (fun t => (a t).s)

namespace Across
variable {D : DGCat.{0}} {a : I → Mark D} (z : Across a)

def streak : Streak D where
  obj t := (a t).T
  seg := z.seg
  half := z.half
  base := let _ := z.unit; ⟨(asIso (a all.l).s).symm⟩

omit [PushLaw] in
theorem hits : z.streak.Hits (a all.r) := by
  intro X
  have := z.unit
  refine ⟨(underlyingIso (asIso (a all.l).s)).app X, Iso.refl _, ?_⟩
  change atV (a all.r).s X = atV (a all.l).s X ≫ atV (z.seg all) X ≫ 𝟙 _
  rw [Category.comp_id, ← atV_comp, z.eq]

end Across

omit [PushLaw] in
def Span.post {A B : Type} [Category.{0} A] [Category.{0} B] {x : A}
    {f : I → A} {a : ∀ t, x ⟶ f t} (z : Span f a) (F : A → B)
    (g : ∀ {i j}, (i ⟶ j) → (F i ⟶ F j))
    (gc : ∀ {i j k} (a : i ⟶ j) (b : j ⟶ k), g (a ≫ b) = g a ≫ g b)
    {y} (u : y ⟶ F x) (h : IsIso (u ≫ g (a all.l))) :
    Span (fun t => F (f t)) (fun t => u ≫ g (a t)) where
  seg s := g (z.seg s)
  half s := by erw [← gc,z.half]
  unit := h
  eq := by rw [Category.assoc, ← gc, z.eq]

omit [PushLaw] in
def launch : Across (fun t => (p.push t).core) where
  seg s := l.map (p.seg s)
  half s := (l.comp (m := p.push s.L.l) (n := p.push s.L.r) (p := p.push s.R.r)
    (p.seg s.L) (p.seg s.R)).symm.trans
    (congrArg (l.map (m := p.push s.l) (n := p.push s.r)) (p.half s))
  unit := l.unit _ p.unit
  eq := l.value _ p.span

omit [PushLaw] in
def Across.map {A B : DGCat.{0}} {a : I → Mark A} (z : Across a)
    (F : Enh A A → Enh B B) (g : ∀ {i j}, (i ⟶ j) → (F i ⟶ F j))
    (gc : ∀ {i j k} (a : i ⟶ j) (b : j ⟶ k), g (a ≫ b) = g a ≫ g b)
    (u : B.eta ⟶ F A.eta) (hu : IsIso u)
    (h : ∀ {i j} (f : i ⟶ j), IsIso f → IsIso (g f)) :
    Across (fun t => (⟨_, u ≫ g (a t).s⟩ : Mark B)) :=
  z.post F g gc u (let _ := h _ z.unit; by infer_instance)

def flight : Across (fun t => (p.push t).mark C) :=
  Across.map (B := S.Rep C) (p.launch l) (fun f => (f.pre C).enh) (S.answer C).map
    (PushLaw.reply S C).comp
    (eqToHom (by rw [DGCat.Obj.eta_pre, Strict.id_enh])) (by infer_instance)
    (fun f hf => isIso_of_atV _ fun X => by
      rw [(PushLaw.reply S C).onV]; infer_instance)

end Pulse
end OAI.NumberTheory.Langlands.LatticeModifications.Test
