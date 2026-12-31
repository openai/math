module

public import OAI.NumberTheory.Langlands.AG.Limits
public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Interval
import OAI.NumberTheory.Langlands.SpacePullback

/-!
# Rigidity along perfect intervals
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open Langlands

open Langlands.AG Space _root_.CategoryTheory

variable {k K : Type} [CommRing k] [Field K] [Algebra k K]
variable {S T : Type*}

def Steady (I : Interval (k := k) K) (read : T → K → S) : Prop :=
  ∀ h : S → K, (∀ w, ∃ a, ∀ t, I.atK t a = h (read w t)) → ∀ x y, h x = h y

theorem Steady.of_surjection {I : Interval (k := k) K}
    {S' T' : Type*} {read : T → K → S} (hs : Steady I read)
    {read' : T' → K → S'} (f : S → S') (hf : Function.Surjective f)
    (lift : ∀ a, ∃ b, ∀ t, read' b t = f (read a t)) : Steady I read' := by
  intro h e x y
  obtain ⟨x,rfl⟩ := hf x
  obtain ⟨y,rfl⟩ := hf y
  refine hs (fun a => h (f a)) ?_ x y
  intro a
  obtain ⟨b,hb⟩ := lift a
  obtain ⟨v,hv⟩ := e b
  exact ⟨v, fun t => (hv t).trans (congrArg _ (hb t))⟩

variable {X Y : Space k}

abbrev Fiber {A} (f : X ⟶ Y) (y : Y A) := { x : X A // f.app x = y }

def readFiber (I : Interval (k := k) K) (f : X ⟶ Y) (y : Y (CommAlgCat.of k K))
    (w : Fiber f (Y.map I.ofK y)) (t : K) : Fiber f y :=
  ⟨X.map (I.atK t) w.val, by rw [f.naturality, w.property, ← Y.map_comp, I.base, Y.map_id]⟩

/-- Rigidity on fibers: a function regular along paths is constant. -/
def Still (I : Interval (k := k) K) (f : X ⟶ Y) : Prop :=
  ∀ y, Steady I (readFiber I f y)

variable {I : Interval (k := k) K}

theorem Still.pull {f : X ⟶ Y} (h : Still I f)
    {X' Y' : Space k} {p : X' ⟶ X} {q : Y' ⟶ Y} {f' : X' ⟶ Y'}
    (sq : IsPullback p f' f q) : Still I f' := by
  intro y
  let z := q.app y
  have lift (x : Fiber f z) : ∃ a : Fiber f' y, p.app a.val = x.val := by
    obtain ⟨a,ha,hy⟩ := sq.exists_app x.val y x.property
    exact ⟨⟨a,hy⟩, ha⟩
  choose g hg using lift
  refine (h z).of_surjection g ?_ ?_
  · rintro ⟨a,hy⟩
    have e : f.app (p.app a) = z := (sq.w_app a).trans (congrArg _ hy)
    exact ⟨⟨_, e⟩, Subtype.ext (sq.app_ext (hg _) ((g _).property.trans hy.symm))⟩
  · intro a
    have e : f.app a.val = q.app (Y'.map I.ofK y) :=
      a.property.trans (q.naturality _ _).symm
    obtain ⟨b,hb,hc⟩ := sq.exists_app _ _ e
    refine ⟨⟨b,hc⟩, fun t => Subtype.ext (sq.app_ext ?_ ?_)⟩
    · rw [hg]
      simp [readFiber,p.naturality,hb]
    · exact (readFiber ..).property.trans (g _).property.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
