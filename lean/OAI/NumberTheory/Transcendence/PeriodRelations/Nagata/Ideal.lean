module

public import OAI.NumberTheory.Transcendence.Geo.Blowup.Construction
public import OAI.NumberTheory.Transcendence.Geo.Blowup.Proper
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Map
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Dense

/-!
# Extending ideals

Some lemmas for compactification. We extend finite-type ideals on
quasi-compact opens by shrinking an ambient ideal, inductively enlarging
the region of finite generation one affine at a time.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits Filter Topology
open AlgebraicGeometry.Scheme IdealSheafData

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Gluing

noncomputable section

variable {X Y Z T : Scheme.{0}}

lemma shrink_affine [IsAffine X] {U : X.Opens} (hU : IsCompact (U : Set X))
    (J : X.IdealSheafData) (hJ : ∀ x ∈ U, FGAt x J.stalk) :
    ∃ K ≤ J, K.FG ∧ ∀ x ∈ U, K.stalk x = J.stalk x := by
  let L := {K : X.IdealSheafData // K ≤ J ∧ K.FG}
  have : Nonempty L := ⟨⟨⊥, bot_le, fg_bot⟩⟩
  let p (K : L) x := J.stalk x ≤ K.val.stalk x
  have hm (K K' : L) (le : K.val ≤ K'.val) : p K ≤ p K' := fun x h =>
    le_trans h (stalk_mono le x)
  refine (compact_directed hU p
    (fun K K' => ⟨⟨_, sup_le K.2.1 K'.2.1, K.2.2.sup K'.2.2⟩,
      hm _ _ le_sup_left, hm _ _ le_sup_right⟩) (fun x hx => ?_)).elim fun K hK =>
    ⟨K, K.2.1, K.2.2, fun x hx => (stalk_mono K.2.1 x).antisymm (hK x hx)⟩
  have eq (J : X.IdealSheafData) : Ideal.map (X.germOs ⊤ x trivial) (equivOfIsAffine J) =
      J.stalk x := J.map_germOs_ideal ⟨⊤,isAffineOpen_top _⟩ x trivial
  obtain ⟨I, le, fg, e⟩ := exists_fg_subideal (X.germOs ⊤ x trivial) (equivOfIsAffine J)
    (by rw [eq]; exact (hJ x hx).fg)
  obtain ⟨K, rfl⟩ := equivOfIsAffine.surjective I
  have e' : J.stalk x ≤ K.stalk x := by rw [← eq, ← eq]; exact e
  exact ⟨⟨K, le_of_isAffine le, fg_iff_of_isAffine.mpr fg⟩,
    (hJ x hx).eventually_le (K.qcAt_stalk x) e'⟩

lemma shrink_step {U : X.Opens} (hU : IsCompact (U : Set X))
    (J : X.IdealSheafData) (hJ : ∀ x ∈ U, FGAt x J.stalk)
    (f : Y ⟶ X) [IsAffine Y] [IsOpenImmersion f] [QuasiCompact f] :
    ∃ K ≤ J, (∀ x ∈ U, K.stalk x = J.stalk x) ∧
      ∀ x ∈ U ⊔ f.opensRange, FGAt x K.stalk := by
  obtain ⟨I, le, fg, eq⟩ := shrink_affine (f.isCompact_preimage hU) (J.comap f)
    (fun y hy => (J.fgAt_comap_iff f y).mpr (hJ _ hy))
  let K := J ⊓ I.map f
  have same (x) (hx : x ∈ U) : K.stalk x = J.stalk x := by
    rw [stalk_inf]; refine inf_eq_left.mpr ?_
    intro a ha
    obtain ⟨s, hs, rfl⟩ := X.exists_regAt a
    rw [mem_stalk_map_iff _ _ hs, eventually_comap]
    filter_upwards [U.isOpen.mem_nhds hx, J.eventually_mem_stalk hs ha] with _ hy h y rfl
    rw [eq y hy, stalk_comap]
    exact Ideal.mem_map_of_mem _ h
  refine ⟨K, inf_le_left, same, ?_⟩
  rintro x (hx|⟨y, rfl⟩)
  · exact (hJ x hx).congr ((U.isOpen.eventually_mem hx).mono fun x hx => (same x hx).symm)
  rw [← fgAt_comap_iff _ f y]
  have e : K.comap f = I := by
    refine ext_stalk fun y => ?_
    rw [stalk_comap, stalk_inf, inf_eq_right.mpr ?_, ← stalk_comap, IdealSheafData.comap_map]
    have h := stalk_mono le y
    rw [stalk_comap] at h
    rw [stalk_map]
    exact (Ideal.comap_mono h).trans_eq (Ideal.comap_map_of_bijective _ (f.bijective_mapOs y))
  rw [e]
  exact fg.fgAt y

section

variable [CompactSpace X] [QuasiSeparatedSpace X]

lemma shrink {U : X.Opens} (hU : IsCompact (U : Set X))
    (J : X.IdealSheafData) (hJ : ∀ x ∈ U, FGAt x J.stalk) :
    ∃ K ≤ J, K.FG ∧ ∀ x ∈ U, K.stalk x = J.stalk x := by
  refine (compact_open_induction_on (X := X) (P := fun V =>
    ∃ K ≤ J, (∀ x ∈ U, K.stalk x = J.stalk x) ∧ ∀ x ∈ U ⊔ V, FGAt x K.stalk)
    ⊤ isCompact_univ ⟨J, le_rfl, fun _ _ => rfl, by rwa [sup_bot_eq]⟩ ?_).imp fun K h =>
      ⟨h.1, fg_iff.mpr fun x => h.2.2 x (.inr trivial), h.2.1⟩
  rintro V hV W ⟨K, le, e, fg⟩
  obtain ⟨L, le', e', fg'⟩ := shrink_step (U := U ⊔ V) (hU.union hV) K fg W.1.ι
  rw [Opens.opensRange_ι, sup_assoc] at fg'
  exact ⟨L, le'.trans le, fun x hx => (e' x (.inl hx)).trans (e x hx), fg'⟩

/-- Open complement of an ideal. -/
abbrev D (I : X.IdealSheafData) : X.Opens := I.support.compl
end

lemma mem_D {I : X.IdealSheafData} {x : X} :
    x ∈ D I ↔ I.stalk x = ⊤ :=
  (not_congr I.mem_support_iff_stalk_ne_top).trans not_not

lemma D_mul (I J : X.IdealSheafData) : D (I * J) = D I ⊓ D J := by
  ext; exact not_or

lemma D_mono {I J : X.IdealSheafData} (h : I ≤ J) : D I ≤ D J :=
  fun x hx => mem_D.mpr (top_unique ((mem_D.mp hx).ge.trans (stalk_mono h x)))

lemma D_comap (I : X.IdealSheafData) (f : Y ⟶ X) : D (I.comap f) = f ⁻¹ᵁ D I := by
  unfold D; rw [support_comap]; rfl

lemma comap_top_of_maps (I : X.IdealSheafData) (f : Y ⟶ X) (h : ∀ y, f y ∈ D I) :
    I.comap f = ⊤ := by
  refine ext_stalk fun y => ?_
  rw [stalk_top, ← mem_D, D_comap]
  exact h y

lemma fgAt_of_mem_D (I : X.IdealSheafData) (x : X) (hx : x ∈ D I) : FGAt x I.stalk :=
  (fgAt_top x).congr (((D I).isOpen.eventually_mem hx).mono fun _ hy => (mem_D.mp hy).symm)

section

variable [CompactSpace X] [QuasiSeparatedSpace X]

omit [CompactSpace X] [QuasiSeparatedSpace X] in
lemma admiss_map (f : Y ⟶ X) [QuasiCompact f] {U : X.Opens} {I : Y.IdealSheafData}
    (h : f ⁻¹ᵁ U ≤ D I) : U ≤ D (I.map f) := by
  unfold D; rw [support_map]
  have le : closure (f '' (I.support : Set Y)) ⊆ (U : Set X)ᶜ := by
    refine closure_minimal ?_ U.isOpen.isClosed_compl
    rintro _ ⟨y, hy, rfl⟩ hx
    exact (h hx) hy
  exact fun _ hx hy => le hy hx

lemma cut {U : X.Opens} (hU : IsCompact (U : Set X)) :
    ∃ I : X.IdealSheafData, I.FG ∧ D I = U := by
  let J := vanishingIdeal U.compl
  have e : D J = U := by ext; exact not_not
  obtain ⟨I, le, fg, same⟩ := shrink hU J (fun x hx => fgAt_of_mem_D J x (e.ge hx))
  refine ⟨I, fg, le_antisymm ((D_mono le).trans e.le) fun x hx =>
    mem_D.mpr ((same _ hx).trans (mem_D.mp (e.ge hx)))⟩

lemma extend [CompactSpace Y] {U : X.Opens} (hU : IsCompact (U : Set X))
    (f : Y ⟶ X) [IsOpenImmersion f] {I : Y.IdealSheafData}
    (fg : I.FG) (h : f ⁻¹ᵁ U ≤ D I) :
    ∃ J : X.IdealSheafData, J.FG ∧ U ≤ D J ∧ J.comap f = I := by
  have hu : U ≤ D (I.map f) := by
    exact admiss_map f h
  have hJ : ∀ x ∈ U ⊔ f.opensRange, FGAt x (I.map f).stalk := by
    rintro x (hx|⟨y,rfl⟩)
    · exact fgAt_of_mem_D _ _ (hu hx)
    rw [← fgAt_comap_iff, IdealSheafData.comap_map]
    exact fg.fgAt y
  obtain ⟨J, -, fg, e⟩ := shrink (U := U ⊔ f.opensRange)
    (hU.union (isCompact_range f.continuous)) _ hJ
  refine ⟨J, fg, fun x hx => mem_D.mpr ((e x (.inl hx)).trans (mem_D.mp (hu hx))), ?_⟩
  refine Eq.trans ?_ (I.comap_map f)
  refine ext_stalk fun y => ?_
  rw [stalk_comap, stalk_comap, e _ (.inr ⟨y,rfl⟩)]

end

/-! ## Cartier lemmas -/

open scoped nonZeroDivisors

lemma factor_principal {R : Type} [CommRing R] [IsLocalRing R] {I J : Ideal R}
    (h : PrincipalCartier (I * J)) : PrincipalCartier I := by
  have hn := h.not_le_maximal_mul
  rw [Ideal.mul_le] at hn
  push Not at hn
  obtain ⟨a,ha,b,hb,hn⟩ := hn
  have le : I * J ≤ Ideal.span {a * b} := by
    by_contra e
    exact hn (h.le_maximal_mul ((Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.mul_mem_mul ha hb)) e (Ideal.mem_span_singleton_self _))
  obtain ⟨ha', hb'⟩ := mul_mem_nonZeroDivisors.mp (h.of_le_span le)
  refine ⟨a, ha', le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ha)⟩
  intro x hx
  obtain ⟨c,e⟩ := Ideal.mem_span_singleton.mp (le (Ideal.mul_mem_mul hx hb))
  exact Ideal.mem_span_singleton.mpr ⟨c,
    (mul_cancel_right_mem_nonZeroDivisors hb').mp (e.trans (mul_right_comm ..))⟩

lemma factor_cartier {I J : X.IdealSheafData} (fg : I.FG) (h : (I * J).IsCartier) :
    I.IsCartier :=
  ⟨fg, fun x => factor_principal (stalk_mul I J x ▸ h.principal x)⟩

lemma dense_D {I : X.IdealSheafData} (h : I.IsCartier) :
    IsSchemeTheoreticallyDominant (D I).ι := by
  refine ⟨ext_stalk fun x => ?_⟩
  rw [stalk_bot]; refine bot_unique ?_
  intro b hb
  obtain ⟨s, hs, rfl⟩ := X.exists_regAt b
  obtain ⟨a, ha, e⟩ := h.principal x
  suffices s x = 0 from this
  apply eq_zero_of_eventually (I := I) ha (e.ge (Ideal.mem_span_singleton_self _)) hs
  filter_upwards [(D I).ι.ker.eventually_mem_stalk hs hb] with y hy hy'
  let z : (D I : Scheme) := ⟨y, hy'⟩
  apply ((D I).ι.bijective_mapOs z).1
  refine Eq.trans ?_ (map_zero _).symm
  exact RingHom.mem_ker.mp ((D I).ι.stalk_ker_le z hy)

lemma range_pb {p : Z ⟶ X} {q : T ⟶ Y} {f : Y ⟶ X} {g : T ⟶ Z}
    [IsOpenImmersion f] [IsOpenImmersion g] (sq : IsPullback q g f p) :
    p ⁻¹ᵁ f.opensRange = g.opensRange := by
  simpa using (IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback sq ⊤).symm

lemma lift_interior {I : X.IdealSheafData} {p : Z ⟶ X} (b : I.IsBlowup p)
    (f : Y ⟶ X) [IsOpenImmersion f] (h : f.opensRange ≤ D I) :
    ∃ (g : Y ⟶ Z) (_ : IsOpenImmersion g), g ≫ p = f ∧ p ⁻¹ᵁ f.opensRange = g.opensRange := by
  have hc : (I.comap f).IsCartier := by
    rw [comap_top_of_maps I f (fun y => h ⟨y,rfl⟩)]
    exact isCartier_top
  have sq := b.isPullback (i := b.lift f hc) (.id hc) (by simp)
  have inst : IsOpenImmersion (b.lift f hc) := MorphismProperty.of_isPullback sq.flip inferInstance
  exact ⟨_, inst, b.lift_fac f hc,
    range_pb sq.flip⟩

/-! ## A two-open cover after blow-up -/

lemma shrink_open [CompactSpace X] {U V A B : X.Opens}
    (hu : IsCompact (U : Set X)) (hv : IsCompact (V : Set X))
    (ha : U ≤ A) (hb : V ≤ B) (cov : A ⊔ B = ⊤) :
    ∃ A' B' : X.Opens, IsCompact (A' : Set X) ∧ IsCompact (B' : Set X) ∧
      U ≤ A' ∧ V ≤ B' ∧ A' ≤ A ∧ B' ≤ B ∧ A' ⊔ B' = ⊤ := by
  have one {U A B : X.Opens} (h : IsCompact (U : Set X)) (le : U ≤ A)
      (cov : A ⊔ B = ⊤) :
      ∃ C : X.Opens, IsCompact (C : Set X) ∧ U ≤ C ∧ C ≤ A ∧ B ⊔ C = ⊤ := by
    have l : (U : Set X) ∪ (B : Set X)ᶜ ⊆ A := Set.union_subset le fun _ hx =>
      Or.resolve_right (cov.ge trivial) hx
    obtain ⟨W, hW, o, l', s⟩ := PrespectralSpace.exists_isCompact_and_isOpen_between
      (h.union B.isOpen.isClosed_compl.isCompact) A.isOpen l
    exact ⟨⟨W,o⟩, hW, fun _ hx => l' (.inl hx), s, top_unique (fun _ _ =>
      or_iff_not_imp_left.mpr fun hx => l' (.inr hx))⟩
  obtain ⟨C,hC,lC,rC,e⟩ := one hu ha cov
  obtain ⟨D,hD,lD,rD,e⟩ := one hv hb e
  exact ⟨C,D,hC,hD,lC,lD,rC,rD,e⟩

lemma D_sup (I J : X.IdealSheafData) : D (I ⊔ J) = D I ⊔ D J := by
  unfold D; rw [support_sup]
  ext; exact not_and_or

lemma chart_cover {I J : X.IdealSheafData} {p : Y ⟶ X} (b : (I ⊔ J).IsBlowup p) :
    b.chart le_sup_left ⊔ b.chart le_sup_right = ⊤ := by
  refine top_unique fun y _ => ?_
  change y ∈ b.chart le_sup_left ∨ y ∈ b.chart le_sup_right
  rw [b.mem_chart, b.mem_chart]
  have h := b.isCartier.principal y
  rw [IdealSheafData.comap_sup, stalk_sup] at h ⊢
  by_contra! e
  exact h.not_le_maximal_mul (sup_le (h.le_maximal_mul le_sup_left e.1)
    (h.le_maximal_mul le_sup_right e.2))

lemma chart_over {I J : X.IdealSheafData} {p : Y ⟶ X} (b : J.IsBlowup p) (le : I ≤ J) :
    b.chart le ⊓ p ⁻¹ᵁ D J = p ⁻¹ᵁ D I := by
  have l := D_mono le
  ext y
  have l' : y ∈ p ⁻¹ᵁ D I → y ∈ p ⁻¹ᵁ D J := fun h => l h
  rw [← D_comap, ← D_comap] at *
  change y ∈ b.chart le ∧ y ∈ D (J.comap p) ↔ y ∈ D (I.comap p)
  rw [b.mem_chart, mem_D, mem_D]
  rw [mem_D, mem_D] at l'
  exact ⟨fun ⟨h,e⟩ => top_unique (e.ge.trans h), fun h => ⟨le_top.trans h.ge, l' h⟩⟩

/-- Separate a pair of opens. After modification outside their union,
they extend to a cover. -/
lemma separate [CompactSpace X] [QuasiSeparatedSpace X] {U V : X.Opens}
    (hu : IsCompact (U : Set X)) (hv : IsCompact (V : Set X)) :
    ∃ (I : X.IdealSheafData) (Y : Scheme) (p : Y ⟶ X) (A B : Y.Opens),
      D I = U ⊔ V ∧ I.IsBlowup p ∧ IsProper p ∧
      IsCompact (A : Set Y) ∧ IsCompact (B : Set Y) ∧ A ⊔ B = ⊤ ∧
      A ⊓ p ⁻¹ᵁ (U ⊔ V) = p ⁻¹ᵁ U ∧ B ⊓ p ⁻¹ᵁ (U ⊔ V) = p ⁻¹ᵁ V := by
  obtain ⟨I,hI,rfl⟩ := cut hu
  obtain ⟨J,hJ,rfl⟩ := cut hv
  obtain ⟨Y,p,b⟩ := (I ⊔ J).exists_isBlowup
  have := b.proper (hI.sup hJ)
  have := (quasiCompact_iff_compactSpace p).mp inferInstance
  have l := chart_over b le_sup_left
  have r := chart_over b le_sup_right
  obtain ⟨A,B,cA,cB,sA,sB,tA,tB,e⟩ := shrink_open (p.isCompact_preimage hu)
    (p.isCompact_preimage hv) (l.ge.trans inf_le_left) (r.ge.trans inf_le_left)
    (chart_cover b)
  refine ⟨_,Y,p,A,B,D_sup I J,b,inferInstance,cA,cB,e,?_,?_⟩
  · rw [← D_sup]
    exact le_antisymm ((inf_le_inf_right _ tA).trans l.le)
      (le_inf sA (l.ge.trans inf_le_right))
  · rw [← D_sup]
    exact le_antisymm ((inf_le_inf_right _ tB).trans r.le)
      (le_inf sB (r.ge.trans inf_le_right))

end
end OAI.NumberTheory.Transcendence.PeriodRelations.Nagata.Gluing
