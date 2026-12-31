module

public import OAI.NumberTheory.Langlands.AG.EQC.Basic

/-!
# Single arrows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space CategoryTheory

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
  {A B : CommAlgCat.{0} k}

/-- An action without unit or composition axioms. -/
structure Stroke (G : GD X) (M : QC X) where
  run {A : _} {x y : X A} {a} (h : G.Edge a x y) : M.obj x →ₗ[A] M.obj y
  natural {A B : _} {x y : X A} {x' y' : X B} {a a'} (φ : A ⟶ B)
    (h : G.Edge a x y) (h' : G.Edge a' x' y')
    (hx : X.map φ x = x') (hy : X.map φ y = y') (e : G.arr.map φ a = a')
    (v : M.obj x) :
      M.map φ hy (run h v) = run h' (M.map φ hx v)

abbrev sub (f : Y ⟶ X) (M : QC X) := (QC.pull f).obj M

namespace Stroke

def of (M : EQC G) : Stroke G M.val :=
  ⟨M.act, M.map_act⟩

variable {M : QC X}

abbrev Mark (G : GD X) (M : QC X) :=
  sub G.src M ⟶ sub G.tgt M

variable (s : Stroke G M)

def probe {a : Y ⟶ G.arr} {x y : Y ⟶ X}
    (h : ∀ {A} (t : Y A), G.Edge (a.app t) (x.app t) (y.app t)) :
    sub x M ⟶ sub y M where
  app t := s.run (h t)
  app_add t := map_add (s.run (h t))
  app_smul t := map_smul (s.run (h t))
  naturality φ e v := (s.natural φ _ _ _ _ (by rw [← a.naturality,e]) v).symm

def mark : Mark G M :=
  s.probe (a := 𝟙 G.arr) (fun _ => ⟨rfl,rfl⟩)

private def kick (m : Mark G M) {x y : X A} {a} (h : G.Edge a x y) :
    M.obj x →ₗ[A] M.obj y := by
  obtain ⟨rfl,rfl⟩ := h
  exact m.appL a

private def stroked (m : Mark G M) : Stroke G M where
  run h := kick m h
  natural φ h h' _ _ e v := by
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨rfl,rfl⟩ := h'
    exact (m.naturality φ e v).symm

lemma interpolate {I : Type*} {Z : I → Space k} {a : ∀ i, Z i ⟶ G.arr}
    (full : Function.Surjective fun m : Mark G M => fun i => (QC.pull (a i)).map m)
    (x y : ∀ i, Z i ⟶ X)
    (h : ∀ i {A} (t : Z i A), G.Edge ((a i).app t) ((x i).app t) ((y i).app t))
    (g : ∀ i, sub (x i) M ⟶ sub (y i) M) :
    ∃ s : Stroke G M, ∀ i, s.probe (h i) = g i := by
  have ex : (fun i => a i ≫ G.src) = x := funext fun i => hom_ext (fun _ t => (h i t).src)
  have ey : (fun i => a i ≫ G.tgt) = y := funext fun i => hom_ext (fun _ t => (h i t).tgt)
  subst x y
  obtain ⟨m,e⟩ := full g
  subst g
  refine ⟨stroked m, fun i => QC.hom_ext (fun _ t v => ?_)⟩
  change kick m (h i t) v = _
  rw [show h i t = ⟨rfl,rfl⟩ from Subsingleton.elim _ _]
  rfl

def LawsAt (x : X A) : Prop :=
  (∀ v, s.run (G.edge_id x) v = v) ∧
    ∀ ⦃y z : X A⦄ ⦃a b c⦄ (h : G.Edge a x y) (i : G.Edge b y z) (j : G.Edge c x z),
      G.comp a b (h.link i) = c → ∀ v, s.run i (s.run h v) = s.run j v

def Laws : Prop := ∀ {A} (x : X A), s.LawsAt x

def system (hs : s.Laws) : EQC G where
  val := M
  act := s.run
  act_bij {A x y a} h := by
    apply Function.bijective_iff_has_inverse.mpr
    refine ⟨s.run h.inv, fun v => ?_, fun v => ?_⟩
    · rw [(hs x).2 h h.inv (G.edge_id x) (by rw [G.comp_inv,h.src]), (hs x).1]
    · rw [(hs y).2 h.inv h (G.edge_id y) (by rw [G.inv_comp,h.tgt]), (hs y).1]
  act_act h := (hs _).2 h
  map_act := s.natural

end Stroke

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
