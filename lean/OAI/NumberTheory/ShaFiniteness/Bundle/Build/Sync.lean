module
public import OAI.NumberTheory.ShaFiniteness.Bundle.Build.Closure
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Spec

/-!
# Synchronization calculus
-/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower
namespace WC

variable {V : Type} {wt : V → ℝ}
namespace Anchor
variable {W : WC wt} (R : Anchor W) [R.Law] {A B C D E : W.Bundle}

variable {f : A.obj ⟶ₒ B.obj} {v : V} {g : A.loc v ⟶ₜ B.loc v}
include R


theorem rank_loc (A : W.Bundle) (v) : (A.loc v).rank = A.obj.vol := by
  simpa [R.red_top] using R.rank_red A v ⊤

theorem sync_of_all (h : ∀ x, (x,g x) ∈ (A.prod B).red v f.graph) :
    A.Sync B f v g := by
  apply Bundle.sync_iff.mpr
  symm
  apply Tower.Sub.eq_of_rank
  · rintro ⟨x,y⟩ hxy
    obtain rfl : g x = y := (Tower.Hom.mem_graph _).mp hxy
    exact h x
  · rw [R.rank_red, Obj.Hom.len_graph, Tower.Hom.rank_graph, R.rank_loc]

variable {R}

theorem Wire.spec {g} (h : R.Wire A B f g) (v) :
    A.Spec B f v (g v) := by
  refine ⟨R.sync_of_all ?_, h.sends v⟩
  have p : (A.obj.id.prod f).map ⊤ ≤ f.graph :=
    Obj.Hom.map_le.mpr fun _ _ => rfl
  intro x
  have hx : x ∈ A.red v ⊤ := by rw [R.red_top]; trivial
  exact ((R.id A).prod h).carries v p hx

/-- Reduction commutes with adjoining output on a synchronized graph,
even with spectators. -/
theorem attachSync (h : A.Sync B f v g) {w w'} (hw : R.Wire C A w w')
    (X x y) :
    (x,y) ∈ (C.prod B).red v ((f.comp w).graphOn X) ↔
    x ∈ C.red v X ∧ g (w' v x) = y := by
  let U := (C.prod B).red v ((f.comp w).graphOn X)
  let T := (g.comp (w' v)).shear.sub ((C.prod B).red v (X.prod ⊥))
  have m a b : (a,b) ∈ T ↔ a ∈ C.red v X ∧ g (w' v a) = b := by
    dsimp only [T]
    rw [R.red_prod, R.red_bot]
    change _ ∧ b - g (w' v a) = 0 ↔ _
    rw [sub_eq_zero]
    exact and_congr Iff.rfl eq_comm
  suffices e : U = T by exact (show (x,y) ∈ U ↔ _ from e.symm ▸ m x y)
  apply Tower.Sub.eq_of_rank
  · rintro ⟨a,b⟩ hab
    rw [m]
    have p : ((w.comp (C.obj.fst B.obj)).prod (C.obj.snd B.obj)).map
        ((f.comp w).graphOn X) ≤ f.graph :=
      Obj.Hom.map_le.mpr fun _ hx => hx.2
    exact ⟨(R.fst C B).carries v ((f.comp w).fst_map_graphOn _).le hab,
      (h _ _).mp (((hw.comp (R.fst C B)).prod (R.snd C B)).carries v p hab)⟩
  · unfold T U
    rw [Tower.Iso.rank_sub, R.rank_red, R.rank_red, Cut.len_prod, Cut.len_bot,
      add_zero, Obj.Hom.len_graphOn]

private theorem combineSync {u u' w w' z z'} {r : C.obj ⟶ₒ E.obj}
    {s : C.loc v ⟶ₜ E.loc v}
    (h : A.Sync B f v g) (hu : C.Sync D u v u')
    (hw : R.Wire (C.prod D) A w w')
    (hz : R.Wire ((C.prod D).prod B) E z z')
    (hr : ∀ x, z ((x,u x),f (w (x,u x))) = r x)
    (hs : ∀ x, z' v ((x,u' x),g (w' v (x,u' x))) = s x) :
    C.Sync E r v s := by
  apply R.sync_of_all
  intro x
  have hp := ((R.fst C D).comp (R.fst (C.prod D) B)).prod hz
  rw [← hs x]
  refine hp.carries v ?_ ((attachSync h hw _ _ _).mpr
    ⟨(hu _ _).mpr rfl,rfl⟩)
  apply Obj.Hom.map_le.mpr
  rintro ⟨⟨x,y⟩,b⟩ hx
  obtain ⟨rfl,rfl⟩ : u x = y ∧ (f.comp w) (x,y) = b := Obj.Hom.mem_graphOn.mp hx
  exact (hr x).symm

variable (R)

theorem red_graphOn (h : A.Sync B f v g) (X x y) :
    (x,y) ∈ (A.prod B).red v (f.graphOn X) ↔
    x ∈ A.red v X ∧ g x = y := attachSync h (R.id A) _ _ _

theorem carries (h : A.Sync B f v g) {X Y} (hl : f.map X ≤ Y) :
    g.Carries (A.red v X) (B.red v Y) := by
  intro x hx
  exact (R.snd A B).carries v ((f.snd_map_graphOn X).trans_le hl)
    ((R.red_graphOn h X _ _).mpr ⟨hx,rfl⟩)

theorem compSync (h : A.Sync B f v g) {u u'} (hu : C.Sync A u v u') :
    C.Sync B (f.comp u) v (g.comp u') :=
  combineSync h hu (R.snd C A) (R.snd (C.prod A) B) (fun _ => rfl) (fun _ => rfl)

theorem addSync (h : A.Sync B f v g) {u u'} (hu : A.Sync B u v u') :
    A.Sync B (f+u) v (g+u') :=
  combineSync h hu (R.fst A B)
    ((R.snd (A.prod B) B).add ((R.snd A B).comp (R.fst (A.prod B) B)))
    (fun _ => rfl) (fun _ => rfl)

theorem negSync (h : A.Sync B f v g) : A.Sync B (-f) v (-g) :=
  R.compSync ((R.id B).neg.spec v).sync h

end Anchor
end WC

end OAI.NumberTheory.ShaFiniteness
