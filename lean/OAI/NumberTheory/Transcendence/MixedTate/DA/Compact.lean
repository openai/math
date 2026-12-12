module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.AffineSpan
import OAI.NumberTheory.Transcendence.MixedTate.DA.MV
import OAI.NumberTheory.Transcendence.MixedTate.Tri.CellClasses
import OAI.NumberTheory.Transcendence.MixedTate.BG.Ordered

/-!
# Refinement theorem for étale motives

The small quotient detects étale descent on smooth affines.

Key argument: maps in a "mini" quotient (imposing finite étale
relations only) to a locally acyclic presheaf complex are étale-locally
zero. Indeed, even the denominator of a representing fraction has
locally acyclic cone, so the map is locally given (up to rational
multiple) by a raw cohomology class, which in turn vanishes locally.
The affine vanishing criterion then says such maps from smooth affines
are zero.

We put this together with affine generation and general refinement
machinery to prove the full refinement result, in each form (on
affine test cells, only refining with affine relations; or with
arbitrary test cells and relations).
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.DA

open Cell MixedTate.BG


variable {k : Type} [Field k] {X : SmFT k} {P : PSh k}

local notation "F" => cellY (SmFT k)
local notation "M" => Functor.obj (cellY (SmFT k))
local notation "S" => Cell (SmFT k)

lemma aff_through (p : X.X) : ∃ (A : Aff k) (f : A.sp ⟶ X) (q : A.sp.X),
    Etale f.base.hom ∧ f.base.hom q = p := by
  let i := X.X.affineCover.idx p
  let j := X.X.affineCover.f i
  obtain ⟨q,hq⟩ := X.X.affineCover.covers p
  let U : Scheme := X.X.affineCover.X i
  let R : CommRingCat := U.presheaf.obj (.op ⊤)
  let e : U ≅ Sp R := U.isoSpec
  let a : Sp R ⟶ Sp (CommRingCat.of k) := e.inv ≫ j ≫ X.π
  let b : k →+* R := Sp.pre a
  have hb : Sp.map b = e.inv ≫ j ≫ X.π := Sp.map_pre a
  have hs : Smooth (e.inv ≫ j ≫ X.π) := by infer_instance
  let A : Aff k := Aff.of R b ((Aff.smooth_sp _).mp (by rw [hb]; exact hs))
  let f : A.sp ⟶ X := ⟨⟨e.inv ≫ j,(Category.assoc ..).trans hb.symm⟩⟩
  refine ⟨A,f,e.hom q, inferInstanceAs (Etale (e.inv ≫ j)), ?_⟩
  change (e.hom ≫ e.inv ≫ j) q = _
  rw [Iso.hom_inv_id_assoc]
  exact hq

lemma locally_raw {i : ℤ} (h : DAgm.IsEtaleZero P)
    (x : M (single X) ⟶ ((K k).obj P)⟦i⟧) (p : X.X) :
    ∃ (A : Aff k) (f : A.sp ⟶ X) (q : A.sp.X) (n : ℕ),
      Etale f.base.hom ∧ f.base.hom q = p ∧ n ≠ 0 ∧
        n • ((F).map (singleMap f) ≫ x) = 0 := by
  obtain ⟨Y,g,r,n,eg,w,ne,a⟩ := h X i (hoSection P X i x) p
  rw [← hoSection_pre, ← map_nsmul, AddEquiv.map_eq_zero_iff] at a
  obtain ⟨A,t,q,et,v⟩ := aff_through r
  refine ⟨A,t ≫ g,q,n,?_,?_,ne,?_⟩
  · simp; infer_instance
  · simp [v,w]
  · rw [singleMap_comp, Functor.map_comp, Category.assoc, ← Preadditive.comp_nsmul, a,
      comp_zero]

lemma locally_lift {D : S} {s : D ⟶ single X} (w : weak EtRel s) (p : X.X) :
    ∃ (A : Aff k) (f : A.sp ⟶ X) (q : A.sp.X) (n : ℕ)
      (u : M (single A.sp) ⟶ M D),
      Etale f.base.hom ∧ f.base.hom q = p ∧ n ≠ 0 ∧
        n • (F).map (singleMap f) = u ≫ (F).map s := by
  let i : _ ≅ M (cone s) := (shiftFunctorZero (HoP k) ℤ).app (M (cone s))
  obtain ⟨A,f,q,n,e,v,ne,a⟩ := locally_raw (etale_zero w) ((F).map (inCone s) ≫ i.inv) p
  have z : (n • (F).map (singleMap f)) ≫ (F).map (inCone s) = 0 := by
    rw [← cancel_mono i.inv, zero_comp, Category.assoc, Preadditive.nsmul_comp]
    exact a
  obtain ⟨u,h⟩ := Triangle.coyoneda_exact₂ _ (cellY_triangle s)
    (n • (F).map (singleMap f)) z
  exact ⟨A,f,q,n,u,e,v,ne,h⟩

variable {G : Cell (SmFT k) → Prop}

lemma cancel_nat (g : Supported G AffEt)
    {A : Aff k} {Z : Mini G} {x : (V G).obj (single A.sp) ⟶ Z} {n : ℕ}
    (ne : n ≠ 0) (h : n • x = 0) : x = 0 := by
  have := iso_V (G := G) (f := n • 𝟙 (single A.sp)) (g _ (.rat _ _ ne))
  rw [← cancel_epi ((V G).map (n • 𝟙 _)), comp_zero, Functor.map_nsmul, (V G).map_id,
    Preadditive.nsmul_comp, Category.id_comp, h]

lemma locally_mini (g : Supported G AffEt) (e : Supported EtRel G)
    (h : DAgm.IsEtaleZero P) {i : ℤ}
    (x : (V G).obj (single X) ⟶ (R G).obj (((K k).obj P)⟦i⟧)) (p : X.X) :
    ∃ (B : Aff k) (u : B.sp ⟶ X) (r : B.sp.X),
      Etale u.base.hom ∧ u.base.hom r = p ∧ (V G).map (singleMap u) ≫ x = 0 := by
  obtain ⟨D,s,a,w,xa⟩ := mini_roof x
  obtain ⟨A,f,q,n,b,ef,vf,ne,l⟩ := locally_lift (s := s) (e.thick w) p
  obtain ⟨B,t,r,m,et,vt,me,z⟩ := locally_raw h (b ≫ a) q
  have raw : n • ((V G).map (singleMap f) ≫ x) = (R G).map (b ≫ a) := by
    rw [← Preadditive.nsmul_comp]
    change (n • (R G).map ((F).map (singleMap f))) ≫ x = _
    rw [← Functor.map_nsmul, l, Functor.map_comp, Category.assoc, Functor.map_comp]
    exact congrArg (_ ≫ ·) xa
  refine ⟨B,t ≫ f,r,?_,?_,?_⟩
  · simp; infer_instance
  · simp [vt,vf]
  apply cancel_nat g ne
  rw [singleMap_comp, Functor.map_comp, Category.assoc, ← Preadditive.comp_nsmul, raw]
  apply cancel_nat g me
  simpa only [Functor.map_nsmul, Functor.map_comp, Functor.map_zero] using!
    congrArg (R G).map z

/-- Maps vanish from affine cells. -/
lemma mini_vanish (g : Supported G AffEt) (e : Supported EtRel G)
    (h : DAgm.IsEtaleZero P) {i : ℤ} (A : Aff k)
    (x : (V G).obj (single A.sp) ⟶ (R G).obj (((K k).obj P)⟦i⟧)) : x = 0 := by
  let Z := (K k).obj P
  let c (n : ℤ) : (R G).obj (Z⟦n⟧) ≅ ((R G).obj Z)⟦n⟧ :=
    ((R G).commShiftIso n).app Z
  have good : Good (theory (V G) ((R G).obj Z)) := by
    refine good_theory _ (exactCell_V _) (fun _ y => zero_V (g _ y)) ?_
    intro n B x p
    obtain ⟨D,f,q,ef,w,z⟩ := locally_mini g e h (x ≫ (c n).inv) p
    obtain ⟨u,rfl⟩ := Aff.sp_full f
    refine ⟨D,u,q,(Aff.etale_sp _).mp ef,?_,w⟩
    rw [← cancel_mono (c n).inv, zero_comp, Category.assoc]
    exact z
  rw [← cancel_mono (c i).hom, zero_comp]
  let : Vanishing.{1} := Vanishing.assemblyStep
  exact Vanishing.kill _ good (n := i) (A := A) (x ≫ (c i).hom)

lemma etale_negligible_aff (h : DAgm.IsEtaleZero P) :
    negligible AffProbe AffEt ((K k).obj P) := by
  refine negligible_of_generators ?_
  rintro _ ⟨A⟩ i
  exact mini_vanish (fun _ y => .of y) (fun _ y => .of y.rel) h A

lemma affine_refines (k : Type) [Field k] :
    Refines AffProbe AffTest (acyclic k) := by
  let T := negligible (k := k) AffProbe AffTest
  have : Verdier.Localizing T := negligible_localizing supported_affTest
  refine refines_of_le_negligible _ (fun _ y => acyclic_of_test y.test) ?_
  have et (P : PSh k) (h : DAgm.IsEtaleZero P) : T ((K k).obj P) :=
    negligible_mono supported_affTest (fun _ y => .of (.et y)) _ (etale_negligible_aff h)
  refine Verdier.localHull_le _ (P := T) ?_
  intro Z z
  cases z with
  | etale P h => exact et P h
  | line X =>
    refine exactCell_cellY.thick T ?_ (test_span (.line X))
    rintro A (a|a)
    · exact negligible_small ((mini_refines AffProbe AffTest).sub (.of a))
    · exact et A.yoneda (etale_zero (.of a))

lemma etale_negligible (h : DAgm.IsEtaleZero P) :
    negligible AllProbe EtRel ((K k).obj P) := by
  have r : negligible etProbes EtRel ((K k).obj P) := by
    refine negligible_of_generators ?_
    rintro B (⟨⟨A⟩⟩|a) i x
    · exact mini_vanish (fun _ y => .of y.rel) (fun _ y => .of y) h A x
    · exact (zero_V (.of a)).eq_of_src ..
  exact negligible_iff.mpr (fun A _ => negligible_iff.mp r A (thick_etProbes A))

lemma refines (k : Type) [Field k] :
    Refines AllProbe DAgm.Test (acyclic k) := by
  have s : Supported (k := k) AllProbe DAgm.Test := fun _ _ => thick_all _
  have := negligible_localizing s
  refine refines_of_le_negligible _ (fun _ => acyclic_of_test) (Verdier.localHull_le _ ?_)
  intro Z z
  cases z with
  | etale P h =>
    exact negligible_mono s (fun _ (y : EtRel _) => .of y.test) _ (etale_negligible h)
  | line X =>
    exact negligible_small ((mini_refines AllProbe DAgm.Test).sub (.of (.line X)))

end OAI.NumberTheory.Transcendence.DA
