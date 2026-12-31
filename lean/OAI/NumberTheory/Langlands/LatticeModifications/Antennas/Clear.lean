module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Contact
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Stretch

/-! # One-price clarity and sparse detection -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

open Probe Emission

lemma positive_pre {G H : Graph} {T D : Type} [SmallCategory T] [SmallCategory D]
    {R : Roll G T D} {l : Filter T} {ok : D → Prop} (h : R.Positive l ok) (u : H.Map G) :
    (R.pre u).Positive l ok :=
  ⟨fun _ => h.live _, h.ok⟩

variable {A B : DGCat.{0}} [Stable A] [Stable B]
variable {P : Price A.triCat} {Q : Price B.triCat} {F : A ⟶ B}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {M : Metal}
variable {G H G' H' : Graph} {X : G.Rep A.Obj} {Y : H.Rep B.Obj}
variable {x : A.Obj ⥤ Line ℚ d ⥤ M.C.Obj} {y : B.Obj ⥤ Line ℚ d ⥤ M.C.Obj}
variable {R : Roll G (Line ℚ d) M.C.Obj} {S : Roll H (Line ℚ d) M.C.Obj}
variable {r : ℝ} {w : σ → ℂ}
variable [PricingAPI]

/-- The endpoint roll and tick observations are clear at a price.
Positive roll and a realizing probe (for this price);
price variables not required to range over a cover. -/
structure Clear (m : M.Good) (P : Price A.triCat) (w : σ → ℂ)
    (x : A.Obj ⥤ Line ℚ d ⥤ M.C.Obj) (R : Roll G (Line ℚ d) M.C.Obj) : Prop where
  pos : (M.portrait d).Positive R
  source : ∃ j : Light A M d, j.Shows P (M.tariff m d w) 1 ∧
    Nonempty (j.h ⋙ (M.portrait d).view ≅ x)

variable {u : G'.Map G} {v : H'.Map H} {s : Signal G' H'}

theorem Clear.hear [PrismLaw] {m : M.Good}
    (cx : Clear m P w x R) (cy : Clear m Q w y S)
    (f : F.Shows P Q r) (dP : Cord P (X.pre u))
    (full : s.Full) (z : s.Yoke (R.pre u) (S.pre v))
    (c : s.Carry ((X.pre u).post F.h) (Y.pre v))
    (a : R.Frame (X.post x)) (b : S.Frame (Y.post y)) :
    (Contact.yoke u v z).Heard F.h a b := by
  obtain ⟨j,x',⟨t⟩⟩ := cx.source
  obtain ⟨k,y',⟨h⟩⟩ := cy.source
  obtain ⟨e,g⟩ := dP.stretch m f x' y' (positive_pre cx.pos u) (positive_pre cy.pos v)
    t h (a.pre u) (b.pre v) full z c
  exact ⟨retie t h e, fun p => ⟨c.iso p, g p⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
