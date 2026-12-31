module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Clear
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Reception

/-! # Receive through a chosen carrier -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open _root_.CategoryTheory DG Emission

section
variable {A B C Q T : Type} [SmallCategory A] [SmallCategory B]
  [SmallCategory C] [SmallCategory T]
variable {F : A ⥤ B} {x : A ⥤ T ⥤ C} {y : B ⥤ T ⥤ C}
variable {s : Q → B ⥤ C} {q : Q → T} {β : B ⥤ B}

private abbrev leg (i : β ≅ 𝟭 B) (F : A ⥤ B) : F ≅ F ⋙ β :=
  Functor.isoWhiskerLeft F i.symm

private lemma tuned_square (i : β ≅ 𝟭 B) (e : x ≅ F ⋙ y)
    (r : Reception s q β y)
    (t : Q) {a b} (f : F.obj a ⟶ b) {l m : C}
    {u : (x.obj a).obj (q t) ⟶ l} {v : (y.obj b).obj (q t) ⟶ m} {g : l ⟶ m}
    (h : (e.hom.app a).app (q t) ≫ (y.map f).app (q t) ≫ v = u ≫ g) :
    (s t).map (f ≫ i.inv.app b) ≫ (r t).hom.app b ≫ v =
      ((listen (leg i F) r e t).hom.app a ≫ u) ≫ g := by
  have w : f ≫ i.inv.app b = _ := i.inv.naturality f
  erw [w,Functor.map_comp]
  change _ = ((((s t).map (i.inv.app _) ≫ (r t).hom.app _ ≫
    (e.inv.app _).app _) ≫ _) ≫ _)
  simp only [Category.assoc]
  erw [NatTrans.naturality_assoc (r t).hom f, ← h, Iso.inv_hom_id_app_assoc (e.app a)]
  rfl

end

open Probe

variable {A B : DGCat.{0}} [Stable A] [Stable B]
variable {P : Price A.triCat} {Q : Price B.triCat} {F : A ⟶ B}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {M : Metal}
variable {G H G' H' : Graph} {X : G.Rep A.Obj} {Y : H.Rep B.Obj}
variable {x : A.Obj ⥤ Line ℚ d ⥤ M.C.Obj} {y : B.Obj ⥤ Line ℚ d ⥤ M.C.Obj}
variable {R : Roll G (Line ℚ d) M.C.Obj} {S : Roll H (Line ℚ d) M.C.Obj}
variable {r : ℝ} {w : σ → ℂ}
variable [PricingAPI]

variable {u : G'.Map G} {v : H'.Map H} {s : Signal G' H'}

variable {I : Type} {q : I → Line ℚ d}
variable {wires : I → B.Obj ⥤ M.C.Obj} {β : B.Obj ⥤ B.Obj}

theorem Clear.channel [PrismLaw] {m : M.Good}
    (cx : Clear m P w x R) (cy : Clear m Q w y S)
    (f : F.Shows P Q r) (dP : Cord P (X.pre u))
    (full : s.Full) (z : s.Yoke (R.pre u) (S.pre v))
    (c : s.Carry ((X.pre u).post F.h) (Y.pre v))
    (a : R.Frame (X.post x)) (b : S.Frame (Y.post y))
    (i : β ≅ 𝟭 _) (k : Reception wires q β y) :
    ∃ l : Reception wires q F.h x, ∀ p,
      (pin l a (u.obj p)).Tuned (pin k b (v.obj (s.v p)))
        ((c.iso p).hom ≫ i.inv.app _)
        (fun t h h' => (z.iso p (q t) h h').hom) := by
  obtain ⟨j,x',⟨t⟩⟩ := cx.source
  obtain ⟨_,y',⟨h⟩⟩ := cy.source
  obtain ⟨e,g⟩ := dP.stretch m f x' y' (positive_pre cx.pos u) (positive_pre cy.pos v)
    t h (a.pre u) (b.pre v) full z c
  exact ⟨listen (leg i F.h) k (retie t h e), fun p t' a b =>
    tuned_square i (retie t h e) k t' (c.iso p).hom (g p _ a b)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
