module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Beat
public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Shuttle
public import OAI.NumberTheory.Langlands.DG.PostH
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.Price.Display.DisplayReflect
import OAI.NumberTheory.Langlands.Cuts.LayerCut
import OAI.NumberTheory.Langlands.DG.Pointwise

/-!
# Lift a displayed family of cuts along a chord
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

set_option backward.isDefEq.lazyProjDelta false
open CategoryTheory DG Lab

/-- Upper-cut arrow. -/
structure Razor {C : TriCat.{0}} (P : Price C) (c : ℝ) {X Y : C} (u : X ⟶ Y) : Prop where
  high : P.High c X
  short : ∃ Z, ∃ g : Y ⟶ Z, C.tri u g ∧ P.Low c Z

def Follows {C : Type*} [Category* C] {A B X Y : C} (u : A ⟶ X) (v : B ⟶ Y)
    (f : X ⟶ Y) : Prop := ∃ a, u ≫ f = a ≫ v

lemma Follows.comp {C : Type*} [Category* C] {A B D X Y Z : C}
    {u : A ⟶ X} {v : B ⟶ Y} {w : D ⟶ Z} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : Follows u v f) (k : Follows v w g) : Follows u w (f ≫ g) := by
  obtain ⟨a, e⟩ := h
  obtain ⟨b, p⟩ := k
  exact ⟨a ≫ b, by rw [← Category.assoc, e, Category.assoc, p, Category.assoc]⟩

variable {c : ℝ}

namespace Razor
variable {C : TriCat.{0}} {P : Price C} {A X B Y : C} {u : A ⟶ X} {v : B ⟶ Y}

lemma low (r : Razor P c u) {Z} {g : X ⟶ Z} (t : C.tri u g) :
    P.Low c Z := by
  obtain ⟨_, _, s, b⟩ := r.short
  obtain ⟨i, -⟩ := s.cone_iso t
  exact P.low_iso b i

lemma follows (r : Razor P c u) (s : Razor P c v) (f : X ⟶ Y) :
    Follows u v f := by
  obtain ⟨_, _, t, b⟩ := s.short
  obtain ⟨a, e⟩ := P.lift t b r.high (u ≫ f)
  exact ⟨a, e.symm⟩

lemma iso (r : Razor P c u) (s : Razor P c v) (e : X ≅ Y)
    {a : A ⟶ B} (h : a ≫ v = u ≫ e.hom) : IsIso a := by
  obtain ⟨_, _, t, b⟩ := r.short
  obtain ⟨_, _, t', b'⟩ := s.short
  obtain ⟨i, g⟩ := P.compareLift t r.high b t' s.high b' e
  rw [P.lift_ext t' (P.low_mono b' (by linarith)) r.high (h.trans g)]
  infer_instance

lemma cut (P : Price C) (c : ℝ) (X) : ∃ A, ∃ u : A ⟶ X, Razor P c u := by
  obtain ⟨_, _, h, l, u, g, t⟩ := P.exists_cut c X
  exact ⟨_, u, h, _, g, t, l⟩
end Razor

variable {D E : DGCat.{0}} [Stable D] [Stable E]
  {p : D ⟶ E} {P R : Price D.triCat} {Q : Price E.triCat} {a : ℝ}

section short
variable {A X B Y : D.Obj} {u : A ⟶ X} {v : B ⟶ Y}

lemma Razor.showMap (u' : Razor P c u) (pass : p.Shows P Q a) :
    Razor Q c (p.h.map u) := by
  obtain ⟨_, _, t, b⟩ := u'.short
  exact ⟨pass.high u'.high, _, _, p.exact t, pass.low b⟩

lemma Razor.gap (close : R.Disp P (1/2)) (r : Razor P c u) (s : Razor R c v)
    {Z} {g : Y ⟶ Z} (t : D.Tri v g) : D.NoNeg A Z :=
  P.noNeg r.high (P.low_mono (close.low (s.low t)) (by linarith))

lemma Razor.reflect (close : R.Disp P (1/2)) (r : Razor P c u) (s : Razor R c v)
    (pass : p.Shows P Q a) {f : X ⟶ Y}
    (h : Follows (p.h.map u) (p.h.map v) (p.h.map f)) : Follows u v f := by
  obtain ⟨_, g, t, b⟩ := s.short
  have z : (u ≫ f) ≫ g = 0 := by
    obtain ⟨w, e⟩ := h
    apply pass.display'.short_zero r.high (P.low_mono (close.low b) (by linarith))
    rw [p.h.map_comp, p.h.map_comp, e, Category.assoc]
    rw [TriCat.tri.comp (C := E.triCat) (p.exact t)]
    exact Limits.comp_zero
  obtain ⟨w, e⟩ := t.lift z
  exact ⟨w, e.symm⟩

end short

variable {ι : Type} {L : Lab ι} {m : Seal.Mode} {z : ι → ℂ}

def Sharp (q : I → Prices ι D) (z : ι → ℂ) (c : ℝ) {x y : Diag shape D} (f : x ⟶ y) :=
  ∀ t, Razor (q t z) c (atV f t)

namespace Sharp

variable {q : I → Prices ι D} {r : I → Prices ι E}
  {x y : Diag shape D} {f : x ⟶ y}

lemma compare (beat : Beat L m q) (hz : z ∈ L.tube)
    {x' y' : Diag shape D} {f' : x' ⟶ y'}
    (u : Sharp q z c f) (v : Sharp q z c f') (e : y ≅ y') :
    ∃ d : x ≅ x', f ≫ e.hom = d.hom ≫ f' := by
  obtain ⟨_, g, t⟩ := (shape ⤇ D).triCat.cone f'
  have h : (f ≫ e.hom) ≫ g = 0 :=
    beat.orth hz (fun i => (u i).high) (fun i =>
      (v i).low ((vert D (K := shape) i).exact t)) _
  obtain ⟨a, w⟩ := t.lift h
  have : IsIso a := by
    refine isIso_of_atV a (fun i => (u i).iso (v i) ((vert D (K := shape) i).h.mapIso e) ?_)
    exact (atV_comp a f' i).symm.trans
      ((congrArg (fun b => atV b i) w).trans (atV_comp f e.hom i))
  exact ⟨asIso a, w.symm⟩

variable (pass : ∀ t, p.Shows (q t z) (r t z) a)
include pass

lemma post (u : Sharp q z c f) :
    Sharp r z c ((p.rep.post shape).h.map f) := by
  intro t
  rw [atV_post_enh]
  exact (u t).showMap (pass t)

omit pass in
lemma step_follows (u : Sharp q z c f) {w} (e : w ≅ y)
    (s : Seg) {A B}
    {g : A ⟶ w.ob s.l} {h : B ⟶ w.ob s.r}
    (l : Razor (q s.l z) c g) (r : Razor (q s.r z) c h) :
    Follows g h (step w s) := by
  have k : Follows (atV f s.l) (atV f s.r) (step y s) :=
    ⟨step x s, (atV_naturality f (edge_arrow s)).symm⟩
  have k' := ((l.follows (u _) (atV e.hom s.l)).comp k).comp
    ((u _).follows r (atV e.inv s.r))
  have n : step w s ≫ atV e.hom s.r = atV e.hom s.l ≫ step y s :=
    atV_naturality e.hom (edge_arrow s)
  rwa [← n, Category.assoc, atV_hom_inv_id, Category.comp_id] at k'

/-- Lift a chord's upper-cut arrow. -/
lemma lift (b : Beat L m q) (d : Beat L m r) (hz : z ∈ L.tube)
    {x' y' : Diag shape E} {f' : x' ⟶ y'} (v : Sharp r z c f')
    (e : p.rep.comp y ≅ y') :
    ∃ x, ∃ f : x ⟶ y, ∃ i : p.rep.comp x ≅ x',
      (p.rep.post shape).h.map f ≫ e.hom = i.hom ≫ f' := by
  obtain ⟨δ, close⟩ := b.close hz
  choose A g h using fun t => Razor.cut (q t z) c (y.ob t)
  have sq (s) (k : δ.near s) : Follows (g s.l) (g s.r) (step y s) := by
    apply Razor.reflect (close s k) (h _) (h _) (pass s.l)
    have n : step (p.rep.comp y) s = p.h.map (step y s) :=
      p.rep.comp_arm y (edge_arrow s)
    rw [← n]
    exact v.step_follows e s ((h _).showMap (pass _)) ((h _).showMap (pass _))
  obtain ⟨x, f, u⟩ := shuttle (fun t _ _ => Razor (q t z) c) y δ g sq
    (fun s k _ _ t => Razor.gap (close s k) (h _) (h _) t _ (by decide)) h
  exact ⟨x, f, compare d hz (post pass u) v e⟩

end Sharp
end OAI.NumberTheory.Langlands.LatticeModifications.Chord
