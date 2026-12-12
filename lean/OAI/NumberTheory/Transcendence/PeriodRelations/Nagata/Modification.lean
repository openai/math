module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Denominators
public import OAI.NumberTheory.Transcendence.Geo.Point.Density

/-!
# Opening up a morphism

An elementary special case of flattening; `prepare` makes a modification
an open immersion after blowing up. No noetherian or finite presentation
assumption is needed.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits Filter Topology
open AlgebraicGeometry.Scheme IdealSheafData

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Gluing

noncomputable section

variable {X Y Z T : Scheme.{0}}

lemma LocalLift.restrict {f : Y ⟶ X} {p : T ⟶ X} {t : T} {A : T.Opens}
    (h : LocalLift f p t) (ht : t ∈ A) :
    ∃ V : T.Opens, t ∈ V ∧ V ≤ A ∧ ∃ s : (V : Scheme) ⟶ Y, s ≫ f = V.ι ≫ p := by
  obtain ⟨W,i,_,hi,s,e⟩ := h
  let V := i.opensRange ⊓ A
  obtain ⟨j,r⟩ := factor V.ι i (fun v => v.2.1)
  exact ⟨V, ⟨hi,ht⟩, inf_le_right, j ≫ s, by rw [Category.assoc, e, ← Category.assoc, r]⟩

lemma GoodAt.mul {f : Y ⟶ X} {K : X.IdealSheafData} {y : Y}
    (h : GoodAt f K y) (fg : K.FG) (L : X.IdealSheafData) :
    GoodAt f (K * L) y := by
  intro T Z p v q e h₁ h₂
  rw [IdealSheafData.comap_mul] at h₁ h₂
  exact h p v q e (factor_cartier (fg.comap _) h₁) (factor_cartier (fg.comap _) h₂)

lemma GoodAt.of_chart {f : Y ⟶ X} {K : X.IdealSheafData} {A : X.Opens} {B : Y.Opens}
    (g : (B : Scheme) ⟶ A) (e : g ≫ A.ι = B.ι ≫ f)
    (h : ∀ b, GoodAt g (K.comap A.ι) b) (y : Y) (hy : y ∈ B) :
    GoodAt f K y := by
  intro T Z p v q w hc hc' z hz
  let W := q ⁻¹ᵁ B
  let V := p ⁻¹ᵁ A
  obtain ⟨q',eq⟩ := factor_open (W.ι ≫ q) B (fun b => b.2)
  have e₁ : (W.ι ≫ v) ≫ p = (q' ≫ g) ≫ A.ι := by
    rw [Category.assoc, w, Category.assoc, e, ← Category.assoc q', eq, Category.assoc]
  obtain ⟨v',ev⟩ := factor_open (W.ι ≫ v) V (fun b => by
    change p _ ∈ A
    rw [← Hom.comp_apply, e₁, Hom.comp_apply]
    exact ((q' ≫ g) b).2)
  let z' : (W : Scheme) := ⟨z, show q z ∈ B by rwa [hz]⟩
  have w' : v' ≫ (p ∣_ A) = q' ≫ g := by
    rw [← cancel_mono A.ι, Category.assoc, morphismRestrict_ι, ← e₁,
      ← Category.assoc, ev]
  obtain ⟨S,i,_,⟨s,hs⟩,r,er⟩ := h _ _ _ _ w' (by
    rw [← IdealSheafData.comap_comp, morphismRestrict_ι, IdealSheafData.comap_comp]
    exact hc.comap _) (by
    rw [← IdealSheafData.comap_comp, Category.assoc, morphismRestrict_ι,
      ← Category.assoc, ev, Category.assoc, IdealSheafData.comap_comp]
    exact hc'.comap _) z' rfl
  refine ⟨S,i ≫ V.ι,inferInstance,⟨s,?_⟩,r ≫ B.ι,?_⟩
  · rw [Hom.comp_apply, hs, ← Hom.comp_apply, ev]; rfl
  · rw [Category.assoc, ← e, ← Category.assoc, er, Category.assoc,
      morphismRestrict_ι, Category.assoc]

lemma good_chart [CompactSpace X] [QuasiSeparatedSpace X]
    (f : Y ⟶ X) [LocallyOfFiniteType f] {U C : X.Opens}
    (hu : IsCompact (U : Set X)) (h : OpenOver f (U ⊓ C)) (y : Y) (hy : f y ∈ C) :
    ∃ K : X.IdealSheafData, K.FG ∧ U ≤ D K ∧ ∀ᶠ z in 𝓝 y, GoodAt f K z := by
  obtain ⟨A,hy',le⟩ := IdealSheafData.exists_affine_nhds (C.isOpen.eventually_mem hy)
  obtain ⟨B,hy'',lb⟩ := IdealSheafData.exists_affine_nhds ((f ⁻¹ᵁ A.1).isOpen.eventually_mem
    (show y ∈ f ⁻¹ᵁ A.1 from hy'))
  obtain ⟨g,e⟩ := factor_open (B.1.ι ≫ f) A.1 (fun z => lb _ z.2)
  have : LocallyOfFiniteType (g ≫ A.1.ι) := by rw [e]; infer_instance
  have := locallyOfFiniteType_of_comp g A.1.ι
  have hg : OpenOver g (A.1.ι ⁻¹ᵁ U) := by
    apply oi _ A.1.ι
    rw [Category.assoc, e, ← Category.assoc]
    apply h.apply
    intro z
    rw [Hom.comp_apply, ← Hom.comp_apply B.1.ι f, ← e, Hom.comp_apply]
    exact ⟨z.2, le _ (g z.1).2⟩
  obtain ⟨J,fg,l,hJ⟩ := good_affine g (A.1.ι.isCompact_preimage hu) hg
  obtain ⟨K,hK,lK,rfl⟩ := extend hu A.1.ι fg l
  exact ⟨K,hK,lK,(B.1.isOpen.eventually_mem hy'').mono (GoodAt.of_chart g e hJ)⟩

lemma good [CompactSpace X] [QuasiSeparatedSpace X]
    (f : Y ⟶ X) [LocallyOfFiniteType f] [QuasiCompact f] {U C : X.Opens}
    (hu : IsCompact (U : Set X)) (hc : IsCompact (C : Set X))
    (h : OpenOver f (U ⊓ C)) :
    ∃ K : X.IdealSheafData, K.FG ∧ D K = U ∧ ∀ y, f y ∈ C → GoodAt f K y := by
  obtain ⟨K,fg,e⟩ := cut hu
  let L := {I : X.IdealSheafData // I.FG ∧ D I = U}
  have : Nonempty L := ⟨⟨K,fg,e⟩⟩
  refine (compact_directed (f.isCompact_preimage hc) (fun i : L => GoodAt f i.val)
    ?_ ?_).elim fun i h => ⟨i,i.2.1,i.2.2,h⟩
  · rintro ⟨I,hi,ei⟩ ⟨J,hj,ej⟩
    refine ⟨⟨I*J,hi.mul hj, by rw [D_mul,ei,ej,inf_idem]⟩, fun y h => h.mul hi _,
      fun y h => ?_⟩
    change GoodAt f (I*J) y
    rw [mul_comm]; exact h.mul hj _
  · intro y hy
    obtain ⟨I,hi,l,hi'⟩ := good_chart f hu h y hy
    exact ⟨⟨I*K, hi.mul fg, by rw [D_mul,e,inf_eq_right.mpr l]⟩, hi'.mono fun _ hg => hg.mul hi _⟩

lemma OpenOver.ext {f : Y ⟶ X} {U : X.Opens} (h : OpenOver f U)
    {a b : Z ⟶ Y} (e : a ≫ f = b ≫ f) (ha : ∀ z, (a ≫ f) z ∈ U) : a = b := by
  obtain ⟨a',rfl⟩ := factor_open a (f ⁻¹ᵁ U) ha
  rw [e] at ha
  obtain ⟨b',rfl⟩ := factor_open b (f ⁻¹ᵁ U) ha
  unfold OpenOver at h
  rw [Category.assoc, Category.assoc, cancel_mono] at e
  rw [e]

lemma OpenOver.cart_ext {f : Y ⟶ X} [IsSeparated f] {K : X.IdealSheafData} {C : X.Opens}
    (h : OpenOver f (D K ⊓ C)) {p : Z ⟶ X}
    (hc : (K.comap p).IsCartier) (hp : ∀ z, p z ∈ C)
    {a b : Z ⟶ Y} (ha : a ≫ f = p) (hb : b ≫ f = p) : a = b := by
  have hd := dense_D hc
  rw [D_comap] at hd
  refine IsSchemeTheoreticallyDominant.ext f (ha.trans hb.symm) (p ⁻¹ᵁ D K).ι
    (h.ext (by rw [Category.assoc, Category.assoc, ha, hb]) (fun z => ?_))
  rw [Category.assoc, ha]
  exact ⟨z.2, hp _⟩

lemma iso_restrict {f : Y ⟶ X} {V : X.Opens} (s : (V : Scheme) ⟶ Y)
    (l : s ≫ f = V.ι) (r : (f ∣_ V) ≫ s = (f ⁻¹ᵁ V).ι) : IsIso (f ∣_ V) := by
  obtain ⟨j,e⟩ := factor_open s (f ⁻¹ᵁ V) (fun z => by
    change f (s z) ∈ V; rw [← Hom.comp_apply,l]; exact z.2)
  exact ⟨j, by rw [← cancel_mono (f ⁻¹ᵁ V).ι, Category.assoc, e, r, Category.id_comp],
    by rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, e, l,
      Category.id_comp]⟩

lemma OpenOver.of_iso {f : Y ⟶ X} {V : X.Opens} (h : IsIso (f ∣_ V)) :
    OpenOver f V := by
  unfold OpenOver; rw [← morphismRestrict_ι]; infer_instance

lemma OpenOver.of_local {f : Y ⟶ X} {U : X.Opens}
    (h : ∀ y, f y ∈ U → ∃ V, f y ∈ V ∧ OpenOver f V) : OpenOver f U := by
  apply IsZariskiLocalAtTarget.of_forall_source_exists_preimage
  intro y
  obtain ⟨V,hv,h⟩ := h _ y.2
  refine ⟨V,hv,?_⟩
  rw [← Category.assoc]
  exact h.apply _ (fun z => z.2)

lemma bl_map {f : Y ⟶ X} {K : X.IdealSheafData} {p : T ⟶ X} {q : Z ⟶ Y}
    (bp : K.IsBlowup p) (bq : (K.comap f).IsBlowup q) :
    ∃ g : Z ⟶ T, g ≫ p = q ≫ f :=
  ⟨_, bp.lift_fac (q ≫ f) (by rw [IdealSheafData.comap_comp]; exact bq.isCartier)⟩

lemma open_blow {f : Y ⟶ X} [IsSeparated f] {C : X.Opens} {K : X.IdealSheafData}
    (h : OpenOver f (D K ⊓ C)) (good : ∀ y, f y ∈ C → GoodAt f K y)
    {p : T ⟶ X} {q : Z ⟶ Y} {g : Z ⟶ T}
    (bp : K.IsBlowup p) (bq : (K.comap f).IsBlowup q) (w : g ≫ p = q ≫ f) :
    OpenOver g (p ⁻¹ᵁ C) := by
  refine OpenOver.of_local fun z hz => ?_
  have hc : (K.comap (g ≫ p)).IsCartier := by
    rw [w, IdealSheafData.comap_comp]; exact bq.isCartier
  have hy : f (q z) ∈ C := by rw [← Hom.comp_apply, ← w]; exact hz
  obtain ⟨V,hv,l,s,e⟩ := (good _ hy p g q w bp.isCartier hc z rfl).restrict hz
  have hi : (K.comap (V.ι ≫ p)).IsCartier := by
    rw [IdealSheafData.comap_comp]; exact bp.isCartier.comap _
  let s' := bq.lift s (by rw [← IdealSheafData.comap_comp, e]; exact hi)
  have es : s' ≫ q = s := bq.lift_fac ..
  refine ⟨V,hv,.of_iso (iso_restrict s' ?_ ?_)⟩
  · refine bp.unique hi ?_ rfl
    rw [Category.assoc,w, ← Category.assoc, es, e]
  · have hj : ((K.comap f).comap ((g ⁻¹ᵁ V).ι ≫ q)).IsCartier := by
      rw [IdealSheafData.comap_comp]; exact bq.isCartier.comap _
    refine bq.unique hj ?_ rfl
    rw [Category.assoc, es]
    rw [← IdealSheafData.comap_comp] at hj
    refine h.cart_ext hj (fun t => ?_) ?_ rfl
    · rw [Category.assoc, ← w]
      exact l t.2
    rw [Category.assoc, e, morphismRestrict_ι_assoc, w, Category.assoc]

/-- Elementary preparation. The induced map on blowups for a suitable
center (with prescribed vanishing set) is an open immersion on C. -/
theorem prepare [CompactSpace X] [QuasiSeparatedSpace X]
    (f : Y ⟶ X) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] {U C : X.Opens}
    (hu : IsCompact (U : Set X)) (hc : IsCompact (C : Set X))
    (h : OpenOver f (U ⊓ C)) :
    ∃ K : X.IdealSheafData, K.FG ∧ D K = U ∧
      ∀ {T Z : Scheme} {p : T ⟶ X} {q : Z ⟶ Y}, K.IsBlowup p →
        (K.comap f).IsBlowup q →
        ∃ g : Z ⟶ T, g ≫ p = q ≫ f ∧ OpenOver g (p ⁻¹ᵁ C) := by
  obtain ⟨K,fg,rfl,hg⟩ := good f hu hc h
  refine ⟨K,fg,rfl,?_⟩
  intro T Z p q bp bq
  obtain ⟨g,e⟩ := bl_map bp bq
  exact ⟨g,e,open_blow h hg bp bq e⟩

lemma OpenOver.top {f : Y ⟶ X} {U : X.Opens} (h : OpenOver f U)
    (hu : ∀ y, f y ∈ U) : IsOpenImmersion f := by
  rw [← Category.id_comp f]
  exact h.apply _ hu

lemma fibers_interior {K : X.IdealSheafData} {p : T ⟶ X} (bp : K.IsBlowup p)
    (x : X) (hx : x ∈ D K) :
    ∃! t : T, p t = x := by
  obtain ⟨j,_,e,r⟩ := lift_interior bp (D K).ι (by rw [Opens.opensRange_ι])
  have eq (z) : p (j z) = z.val := by rw [← Hom.comp_apply,e]; rfl
  refine ⟨j ⟨x,hx⟩, eq _, fun t ht => ?_⟩
  change p t = x at ht
  rw [Opens.opensRange_ι] at r
  obtain ⟨z,rfl⟩ := r.le (show t ∈ p ⁻¹ᵁ D K from show p t ∈ D K by rwa [ht])
  exact congrArg j (Subtype.ext ((eq z).symm.trans ht))

theorem prepare_proper [CompactSpace X] [QuasiSeparatedSpace X]
    (f : Y ⟶ X) [IsProper f] {U C : X.Opens}
    (hu : IsCompact (U : Set X)) (hc : IsCompact (C : Set X))
    (h : OpenOver f (U ⊓ C)) (hs : ∀ x ∈ U ⊓ C, x ∈ Set.range f) :
    ∃ K : X.IdealSheafData, K.FG ∧ D K = U ∧
      ∀ {T Z : Scheme} {p : T ⟶ X} {q : Z ⟶ Y}, K.IsBlowup p →
        (K.comap f).IsBlowup q →
        ∃ g : Z ⟶ T, g ≫ p = q ≫ f ∧ IsProper g ∧ IsIso (g ∣_ (p ⁻¹ᵁ C)) := by
  obtain ⟨K,fg,rfl,m⟩ := prepare f hu hc h
  refine ⟨K,fg,rfl,?_⟩
  intro T Z p q bp bq
  obtain ⟨g,w,hg⟩ := m bp bq
  have := bp.proper fg
  have := bq.proper (fg.comap _)
  have : IsProper (g ≫ p) := by rw [w]; infer_instance
  have := IsProper.of_comp g p
  refine ⟨g,w,this,hg.iso le_rfl (fun t ht => ?_)⟩
  apply g.isClosedMap.isClosed_range.closure_subset
  have hd : Dense (D (K.comap p) : Set T) := bp.isCartier.dense_compl
  rw [D_comap] at hd
  refine mem_closure_iff_frequently.mpr (((mem_closure_iff_frequently.mp (hd t)).and_eventually
    ((p ⁻¹ᵁ C).isOpen.eventually_mem ht)).mono ?_)
  rintro r ⟨hr,hr'⟩
  obtain ⟨y,e⟩ := hs (p r) ⟨hr,hr'⟩
  obtain ⟨z,hz,-⟩ := fibers_interior bq y (by
    rw [D_comap]; exact show f y ∈ D K by rw [e]; exact hr)
  refine ⟨z,(fibers_interior bp (p r) hr).unique ?_ rfl⟩
  rw [← Hom.comp_apply,w,Hom.comp_apply]
  exact (congrArg f hz).trans e

end
end OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Gluing
