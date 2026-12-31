module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.RollCall
public import OAI.NumberTheory.Langlands.LatticeModifications.Narrow
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneWitness
import OAI.NumberTheory.Langlands.PriceCuts

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

/-!
## Comparison on cube totals
-/

@[expose] public section

open DG Cube _root_.CategoryTheory

namespace LanternTot

variable {A B : Type} [SmallCategory A] [Preadditive A] [Linear ℚ A]
  [SmallCategory B] [Preadditive B] [Linear ℚ B]
  {D : DGCat.{0}} {n : ℕ}

local notation "ι" => QFree.inclusion (C := Vtx n)

lemma incl (X : Vtx n ⥤ A) : ι ⋙ QFree.lift X = X :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ f => by
    exact (QFree.lift_gen X (x := ⟨_⟩) (y := ⟨_⟩) f).trans
      ((Category.comp_id _).symm.trans (Category.id_comp (X.map f ≫ 𝟙 _)).symm))

abbrev prolong (F : Enh (cpx A) D) (X : Vtx n ⥤ A) :
    Enh (cpx (QFree (Vtx n))) D :=
  F.comp (cpx.map (QFree.lift X)).enh

lemma restrict (F : Enh (cpx A) D) (X : Vtx n ⥤ A) :
    ι ⋙ cpx.ι _ ⋙ (prolong F X).h = X ⋙ cpx.ι _ ⋙ F.h := by
  unfold prolong
  rw [DGCat.Obj.comp_h]
  have t : cpx.ι _ ⋙ (cpx.map (QFree.lift X)).enh.h = QFree.lift X ⋙ cpx.ι _ :=
    by rw [Strict.enh_h, cpx.ι_map]
  rw [← Functor.assoc (cpx.ι _), t, Functor.assoc, ← Functor.assoc, incl]

lemma total (F : Enh (cpx A) D) (X : Vtx n ⥤ A) :
    (prolong F X).ob (tot ι) = F.ob (tot X) := by
  change F.ob ((cpx.map (QFree.lift X)).obj (tot ι)) = _
  rw [map_tot, incl]

variable [Stable D] [MoritaLaw]

omit [Stable D] [MoritaLaw] in
lemma liftNat {F G : QFree (Vtx n) ⥤ B} [F.Additive] [G.Additive]
    (e : ι ⋙ F ≅ ι ⋙ G) : Nonempty (F ≅ G) := by
  exact ⟨NatIso.ofComponents (fun x => e.app x.obj)
    (fun {x y} => QFree.naturality F G (fun v => e.hom.app v.obj)
      (fun _ _ f => e.hom.naturality f) x y)⟩

lemma sufficient {F G : Enh (cpx (QFree (Vtx n))) D}
    (e : ι ⋙ cpx.ι _ ⋙ F.h ≅ ι ⋙ cpx.ι _ ⋙ G.h)
    (neg : ∀ x y, D.NoNeg ((ι ⋙ cpx.ι _ ⋙ F.h).obj x) ((ι ⋙ cpx.ι _ ⋙ G.h).obj y)) :
    Nonempty (F ≅ G) := by
  obtain ⟨u⟩ := liftNat e
  obtain ⟨i,_⟩ := (cpx.control D).lift_iso (F := F) (G := G) (fun x y => neg x.obj y.obj) u
  exact ⟨i⟩

/-- Cube totals agree for realizations agreeing on vertices and arrows, under NoNeg. -/
theorem compare (F : Enh (cpx A) D) (G : Enh (cpx B) D)
    (X : Vtx n ⥤ A) (Y : Vtx n ⥤ B)
    (e : X ⋙ cpx.ι _ ⋙ F.h ≅ Y ⋙ cpx.ι _ ⋙ G.h)
    (neg : ∀ x y, D.NoNeg ((X ⋙ cpx.ι _ ⋙ F.h).obj x) ((Y ⋙ cpx.ι _ ⋙ G.h).obj y)) :
    Nonempty (F.ob (tot X) ≅ G.ob (tot Y)) := by
  obtain ⟨i⟩ : Nonempty (prolong F X ≅ prolong G Y) :=
    sufficient (by rw [restrict, restrict]; exact e) (by rw [restrict, restrict]; exact neg)
  rw [← total, ← total G]
  exact ⟨isoV i _⟩

end LanternTot

end

/-!
## Frame detection for cube totals
-/

@[expose] public section

open _root_.CategoryTheory Limits DG Cube Filter

namespace Crow

variable {G : Graph} {T A : Type} [SmallCategory T] [SmallCategory A]
    [Preadditive A] [Linear ℚ A] {D : DGCat.{0}} {x : G.Rep D.Obj}
    {R : Roll G T A} {n : ℕ}

variable {E : Type} [SmallCategory E]

lemma seam {d₁ d₂ y₁ y₂ x₁ x₂ z₁ z₂ : E}
    {c : d₁ ≅ x₁} {c' : d₂ ≅ x₂} {b : y₁ ≅ z₁} {b' : y₂ ≅ z₂}
    {a : d₁ ≅ y₁} {a' : d₂ ≅ y₂} {f : d₁ ⟶ d₂} {g : y₁ ⟶ y₂}
    {F : x₁ ⟶ x₂} {G : z₁ ⟶ z₂}
    (hf : f ≫ c'.hom = c.hom ≫ F) (hg : g ≫ b'.hom = b.hom ≫ G)
    (he : f ≫ a'.hom = a.hom ≫ g) :
    F ≫ (c'.symm ≪≫ a' ≪≫ b').hom = (c.symm ≪≫ a ≪≫ b).hom ≫ G := by
  change F ≫ c'.inv ≫ a'.hom ≫ b'.hom = (c.inv ≫ a.hom ≫ b.hom) ≫ G
  rw [← cancel_epi c.hom, ← Category.assoc, ← hf, Category.assoc,
    Iso.hom_inv_id_assoc, ← Category.assoc, he, Category.assoc, hg]
  rw [Category.assoc c.inv, Iso.hom_inv_id_assoc, Category.assoc]

lemma viewer {F : A ⥤ E} {V : D.Obj ⥤ (T ⥤ E)}
    {a : (R.post F).Frame (x.post V)} {X : Vtx n ⥤ D.Obj}
    {t i} (h : Flash a.scan t i X) :
    ∃ Y : Vtx n ⥤ A, cpx.Acyclic (tot Y) ∧
      Nonempty (X ⋙ V ⋙ (evaluation _ _).obj t ≅ Y ⋙ F) := by
  obtain ⟨live,Y,good,c,b,see⟩ := h
  let L := V ⋙ (evaluation _ _).obj t
  refine ⟨Y,good, ⟨NatIso.ofComponents
    (fun v => (L.mapIso (c v)).symm ≪≫ a.leg _ t (live v) ≪≫ F.mapIso (b v)) ?_⟩⟩
  intro v w e
  obtain ⟨f,g,⟨_,_,he⟩,hf,hg⟩ := see e
  refine seam (f := L.map f) (g := F.map g) ?_ ?_ he
  · exact (L.map_comp ..).symm.trans ((congrArg L.map hf).trans (L.map_comp ..))
  · exact (F.map_comp ..).symm.trans ((congrArg F.map hg).trans (F.map_comp ..))

open Probe

variable {H : Heart} {Y : Mint H}
  {σ : Type} [Fintype σ] {d : σ → ℕ}
  {S : Roll G (Line ℚ d) H.C}
  {k : Light D Y.metal d}

variable [CoinLaw] [MoritaLaw]

lemma coin (y : Y.Good 1) (F : Enh (cpx A) Y.metal.C) (X : Vtx n ⥤ A)
    (Z : Vtx n ⥤ H.C) (good : cpx.Acyclic (tot Z))
    (e : X ⋙ cpx.ι _ ⋙ F.h ≅ Z ⋙ Y.up) :
    IsZero (F.ob (tot X)) := by
  obtain ⟨q,qe,qz⟩ := CoinLaw.realize y
  obtain ⟨g⟩ := LanternTot.compare F q X Z (by rw [qe]; exact e) (by
    rw [qe]
    intro v w
    have u (v) : Y.metal.ok ((Z ⋙ Y.up).obj v) := (Y.lift (Z.obj v)).2
    exact (u v |>.iso (e.app v)).noNeg (u w))
  exact (qz _ good).of_iso g

omit [Fintype σ] in
lemma sees (y : Y.Good 1) (j : Enh (cpx A) D) (X : Vtx n ⥤ A)
    {a : (S.post Y.up).Frame (x.post k.view)}
    {t i} (h : Flash a.scan (bundle d t) i (X ⋙ cpx.ι _ ⋙ j.h)) :
    IsZero ((k.eval t).obj (j.h.obj (tot X))) := by
  obtain ⟨Z,good,⟨e⟩⟩ := viewer h
  let w := vert Y.metal.C (corner d t)
  let F : Enh (cpx A) Y.metal.C := w.enh.comp (k.rep.comp j)
  have i₀ : F.h = j.h ⋙ k.eval t := by
    unfold F
    rw [DGCat.Obj.comp_h, DGCat.Obj.comp_h, Strict.enh_h, Functor.assoc]
    rfl
  change IsZero ((j.h ⋙ k.eval t).obj (tot X))
  rw [← i₀]
  exact coin y F X Z good (by rw [i₀]; exact e)

theorem shows {ι : Type} [Stable D] [PricingAPI] [PrismLaw]
    (a : (S.post Y.up).Frame (x.post k.view))
    (high : ∀ i, ∀ᶠ t in probeHigh d, S.live i t)
    {L : Lab ι} {s : Lab.Stencil σ ι} {p r}
    (shine : Light.Shines k L s p r)
    (c : s.Covers L) (y : Y.Good 1) :
    Shows a.scan (probeHigh d) where
  toDetects := shine.scan a y.metal c high
  null j X _ see := by
    have zero : ∀ᶠ t in atTop, IsZero ((k.eval t).obj (j.h.obj (tot X))) := by
      apply Filter.Eventually.mono (Filter.eventually_map.mp see)
      exact fun t h => sees y j X h
    have lit : Light.Lit k (j.h.obj (tot X)) := zero.mono fun _ h =>
      ⟨Y.metal.price.high_zero _ h, Y.metal.price.low_zero _ h⟩
    rw [IsZero.iff_id_eq_zero]
    apply shine.detect y.metal c lit lit
    filter_upwards [zero] with _ ht using ht.eq_of_src ..

end Crow

end

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
