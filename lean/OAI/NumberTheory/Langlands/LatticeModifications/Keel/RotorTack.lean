module

public import OAI.NumberTheory.Langlands.LatticeModifications.Keel.RotorFan
public import OAI.NumberTheory.Langlands.DG.Graph.QuiverBox

/-!
# An unassembled steady part
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Keel

open CategoryTheory DG

variable {C T A B : Type*} [Category* C] [Category* T] [Category* A] [Category* B]
variable {G : Graph}

inductive YardEdge : ℕ → ℕ → Type
| step (n) : YardEdge n n.succ

abbrev yard : Graph where
  Obj := ℕ
  edge := YardEdge

variable (R : Roll G T A) (S : Roll (yard.box G) T A)

structure Tack where
  live (n) {x t} : R.live x t → S.live (n,x) t
  i (n x t) : R.live x t → (R.obj x t ⟶ S.obj (n,x) t)
  p (n x t) : R.live x t → (S.obj (n,x) t ⟶ R.obj x t)
  retract (n x t) (h) : i n x t h ≫ p n x t h = 𝟙 _
  step (n : ℕ) (x t) (h) :
    S.stroke (.horizontal (G := yard) (.step n) x) t = p n x t h ≫ i n.succ x t h
  i_test (n x) {t u} (k : t ⟶ u) (ht hu) :
    R.map x k ≫ i n x u hu = i n x t ht ≫ S.map (n,x) k
  p_test (n x) {t u} (k : t ⟶ u) (ht hu) :
    S.map (n,x) k ≫ p n x u hu = p n x t ht ≫ R.map x k
  p_edge (n) {x y} (e : G.edge x y) (t) (hx hy) :
    S.stroke (.vertical n e) t ≫ p n y t hy = p n x t hx ≫ R.stroke e t

variable {R S}

def Tack.post (w : Tack R S) (F : A ⥤ B) : Tack (R.post F) (S.post F) where
  live n := w.live n
  i n x t h := F.map (w.i n x t h)
  p n x t h := F.map (w.p n x t h)
  retract n x t h := by simpa using! congrArg F.map (w.retract n x t h)
  step n x t h := by simpa using! congrArg F.map (w.step n x t h)
  i_test n x _ _ k h g := by simpa using! congrArg F.map (w.i_test n x k h g)
  p_test n x _ _ k h g := by simpa using! congrArg F.map (w.p_test n x k h g)
  p_edge n _ _ e t h g := by simpa using! congrArg F.map (w.p_edge n e t h g)

def Fan.fromBox {y : (yard.box G).Rep C} (q : y.Quiet) : Fan G C where
  rep n := y.col n
  step n := (y.curry q).map (.step n)

variable {j : C ⥤ T ⥤ A} {y : (yard.box G).Rep C}

def Tack.wind (w : Tack R S) (q : y.Quiet) (b : S.Frame (y.post j)) :
    Wind (Fan.fromBox q) R j where
  i n x t h := w.i n x t h ≫ ((b.vertex (n,x)).iso t (w.live n h)).inv
  p n x t h := ((b.vertex (n,x)).iso t (w.live n h)).hom ≫ w.p n x t h
  retract n x t h := by erw [Category.assoc, Iso.inv_hom_id_assoc, w.retract]
  step n x t h := by
    erw [← Category.assoc]
    refine (Iso.eq_comp_inv ((b.vertex (n+1,x)).iso t (w.live _ h))).mpr ?_
    exact (b.naturality (.horizontal (G := yard) (.step n) x) t (w.live _ h) (w.live _ h)).trans
      (by rw [w.step n x t h, ← Category.assoc]; rfl)

  i_test n x t u k h g := by
    erw [← Category.assoc, w.i_test n x k h g]
    have s := (b.vertex (n,x)).naturality k (w.live _ h) (w.live _ g)
    have s' := congrArg (fun f =>
        ((b.vertex (n,x)).iso _ (w.live _ h)).inv ≫ f ≫ ((b.vertex (n,x)).iso _ (w.live _ g)).inv) s
    simp only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Category.comp_id] at s'
    have s'' := congrArg (fun f => w.i n x t h ≫ f) s'.symm
    exact (Category.assoc _ _ _).trans (s''.trans (Category.assoc _ _ _).symm)
  p_test n x t u k h g :=
    ((b.vertex (n,x)).naturality_assoc k (w.live _ h) (w.live _ g) _).trans
      (by rw [w.p_test n x k h g, ← Category.assoc]; rfl)
  p_edge n _ _ e t h g :=
    (b.naturality_assoc (.vertical n e) t (w.live _ h) (w.live _ g) _).trans
      (by rw [w.p_edge n e t h g, ← Category.assoc]; rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.Keel
