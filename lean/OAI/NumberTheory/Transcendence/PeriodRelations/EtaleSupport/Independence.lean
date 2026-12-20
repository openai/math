module

public import OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport.LocalModel
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Basic

/-!
# Local independence of symbol from equations

Over alg closed field and for schemes locally FT:

* For an invertible linear change of equations over an SFT scheme,
  the symbol stays the same. Use projective space over this scheme:
  two systems of sections of O(1) vanishing on the origin yield the
  same supported class because forgetting support is injective.
  Pull back.
* Thus equations generating the same ideal sheaf yield linearly
  unchanged symbols locally. To avoid any minimality hypothesis
  compare both systems to a general interpolation.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open scoped Matrix

namespace OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport

variable {X Y : Scheme.{0}} {n d : ℕ} {S : Set X}

namespace Independence

section Raw

variable {L : X.Line} {s t : Fin d → X.Raw}

abbrev eval (x : X) := Pi.evalRingHom (fun y => X.Os y) x

lemma common_subset (hs : ∀ i, L.Reg (s i))
    (m : Matrix (Fin d) (Fin d) X.Raw) :
    common s ⊆ common (m *ᵥ s) := by
  rintro x hx
  refine Set.mem_iInter.mpr (fun i hi => ?_)

  have h : eval x ((m *ᵥ s) i) ∈ IsLocalRing.maximalIdeal _ := by
    rw [RingHom.map_mulVec]
    unfold Matrix.mulVec dotProduct
    apply Ideal.sum_mem
    intro j _
    apply Ideal.mul_mem_left
    exact (show ¬ IsUnit (s j x) from
      fun h => Set.mem_iInter.mp hx j ((hs j).mem_unitOpen.mpr h))
  exact h (Scheme.isUnit_of_mem_unitOpen hi)

lemma common_eq_mul (hs : ∀ i, L.Reg (s i)) (ht : ∀ i, L.Reg (t i))
    {m : Matrix (Fin d) (Fin d) X.Raw} (hm : IsUnit m) (e : m *ᵥ s = t) :
    common s = common t := by
  obtain ⟨m,rfl⟩ := hm
  subst t
  apply (common_subset hs _).antisymm
  simpa using common_subset ht (m⁻¹).val

abbrev mix (m : Matrix (Fin d) (Fin d) Γ(X, ⊤)) (s : Fin d → X.Raw) :=
  (raw X).mapMatrix m *ᵥ s

lemma reg_mix (m) (hs : ∀ i, L.Reg (s i)) (i) : L.Reg (mix m s i) :=
  LineBundle.reg_sum (I := Finset.univ) fun j _ => by
    simpa only [one_mul] using (raw_reg_one (m i j)).mul (hs j)

lemma mix_frame (a : Y ⟶ X) (m) (g : Fin d → Γ(Y, ⊤)) (v : Y.Raw)
    (e : ∀ i, a.rawMap (s i) = raw Y (g i) * v) (i) :
    a.rawMap (mix m s i) = raw Y ((a.appTop.hom.mapMatrix m *ᵥ g) i) * v := by
  unfold mix Matrix.mulVec dotProduct
  rw [map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  change a.rawMap (raw X (m i j) * s j) = raw Y (_ * g j) * v
  rw [map_mul, rawMap_raw, e, map_mul, mul_assoc]
  rfl

end Raw
end Independence

variable {k : Type} [Field k]

open Independence Model in
lemma symbol_gl [CycleClass.EtaleBundleFormula] [EtHomotopy] [IsAlgClosed k]
    (z : KummerRoot n k) (π : X ⟶ Sp k) [IsSFT π]
    (f g : Fin d → Γ(X, ⊤)) (m : Matrix (Fin d) (Fin d) Γ(X, ⊤))
    (hm : IsUnit m) (em : m *ᵥ f = g)
    (hf : locus f ⊆ S) (hg : locus g ⊆ S) :
    symbol (z.sp.pull π) f hf = symbol (z.sp.pull π) g hg := by
  let B : SchFT k := ⟨X,π⟩
  let p : P (d+1) X ⟶ X := prod.fst
  let m' := p.appTop.hom.mapMatrix m
  let s := Model.X d X
  let t := mix m' s
  have hs := reg d X
  have ht : ∀ i, (L _ _).Reg (t i) := reg_mix _ hs
  have hc : common t ⊆ origin d X :=
    (common_eq_mul hs ht (((hm.map _).map _)) rfl).ge
  let z' := z.sp.pull (p ≫ π)
  have hsec : sections z' (L _ _) s (.refl (origin d X)) = sections z' (L _ _) t hc := by
    apply forget_injective z d B
    rw [forget_sections (space (d+1) B) _ _ hs, forget_sections (space (d+1) B) _ _ ht]

  let b := AffineSpace.homOfVector (𝟙 X) f
  let a := b ≫ chart d X
  let v := Units.map b.rawMap.toMonoidHom (frame d X)
  have ap : a ≫ p = 𝟙 X := by
    rw [show a = _ from rfl, Category.assoc, chart_fst, AffineSpace.homOfVector_over]
  have hv : (a.lineMap (L _ _)).Reg v.val := by
    rw [Scheme.Hom.comp_lineMap]
    exact (frame_reg d X).pull b
  have e₁ (i) : a.rawMap (s i) = raw X (f i) * v.val := by
    rw [Scheme.Hom.comp_rawMap, RingHom.comp_apply, frame_eq, map_mul, rawMap_raw,
      AffineSpace.homOfVector_appTop_coord]
    rfl
  have e₂ (i) : a.rawMap (t i) = raw X (g i) * v.val := by
    have m'' : a.appTop.hom.mapMatrix m' = m := by
      ext u v
      change a.appTop (p.appTop (m u v)) = _
      rw [← Scheme.Hom.comp_appTop_apply, ap, Scheme.Hom.id_appTop]
      rfl
    rw [mix_frame _ _ f v.val e₁, m'', em]
  have ha : a ⁻¹' origin d X ⊆ S :=
    (common_eq hs a f v e₁).ge.trans hf
  have e := congrArg (pull a ha) hsec
  rw [pull_sections _ hs a f v hv e₁ _ _ hf, pull_sections _ ht a g v hv e₂ _ _ hg,
    ← KummerRoot.pull_comp, ← Category.assoc, ap, Category.id_comp] at e
  exact e

section CutsAPI

variable {I : X.IdealSheafData} {f g : Fin d → Γ(X, ⊤)}

lemma cuts_iff :
    Cuts f I ↔ ∀ x, I.stalk x =
      Ideal.span (Set.range fun i => X.germOs ⊤ x trivial (f i)) := .rfl

lemma Cuts.stalk (h : Cuts f I) (x) : I.stalk x =
    Ideal.span (Set.range fun i => X.germOs ⊤ x trivial (f i)) := h x

lemma Cuts.map (h : Cuts f I) (a : Y ⟶ X) :
    Cuts (fun i => a.appTop (f i)) (I.comap a) := by
  refine cuts_iff.mpr fun y => ?_
  rw [I.stalk_comap, h.stalk, Ideal.map_span, ← Set.range_comp]
  exact congrArg (Ideal.span <| Set.range ·)
    (funext (fun i => a.mapOs_germOs ⊤ y trivial (f i)))

lemma Cuts.locus_eq (h : Cuts f I) : locus f = I.support := by
  ext x
  rw [locus, Set.mem_iInter]
  change _ ↔ x ∈ I.support
  rw [I.mem_support_iff_stalk_le, h.stalk, Ideal.span_le, Set.range_subset_iff]
  exact forall_congr' fun i => not_congr (X.mem_basicOpen' (f i) ⟨x,trivial⟩)

lemma cuts_affine [IsAffine X] :
    Cuts f I ↔ I.ideal ⟨⊤, isAffineOpen_top _⟩ = Ideal.span (Set.range f) := by
  let U : X.affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have e : Cuts f I ↔ ∀ x, Ideal.map (X.germOs ⊤ x trivial) (I.ideal U) =
      Ideal.map (X.germOs ⊤ x trivial) (Ideal.span (Set.range f)) := by
    rw [cuts_iff]
    refine forall_congr' fun x => ?_
    rw [← I.map_germOs_ideal U x trivial, Ideal.map_span, ← Set.range_comp]
    rfl
  rw [e]
  constructor
  · intro h
    apply le_antisymm
    · intro s hs
      exact Scheme.IdealSheafData.mem_ideal_of_germs U.2 fun x _ =>
        (h x).le (Ideal.mem_map_of_mem _ hs)
    · intro s hs
      exact Scheme.IdealSheafData.mem_ideal_of_germs U.2 fun x _ =>
        (h x).ge (Ideal.mem_map_of_mem _ hs)
  exact fun h _ => congrArg (Ideal.map _) h

lemma Cuts.matrix [IsAffine X] (hf : Cuts f I) (hg : Cuts g I) :
    ∃ m : Matrix (Fin d) (Fin d) Γ(X, ⊤), m *ᵥ f = g := by
  have h (i) : g i ∈ Ideal.span (Set.range f) := by
    rw [← cuts_affine.mp hf, cuts_affine.mp hg]
    exact Ideal.subset_span ⟨_,rfl⟩
  choose c hc using fun i => Ideal.mem_span_range_iff_exists_fun.mp (h i)
  exact ⟨Matrix.of c, funext hc⟩

end CutsAPI

namespace Independence

section Interpolate

variable {R K : Type} [CommRing R] [Field K] (φ : R →+* K)

abbrev Mat (d : ℕ) (R : Type) := Matrix (Fin d) (Fin d) R

abbrev pencil (t : R) (a b : Mat d R) := (1-t) • a + t • b

lemma poly (a b : Mat d R) :
    ∃ p : Polynomial K, ∀ t, p.eval (φ t) = φ (pencil t a b).det := by
  let c := (Polynomial.C (R := K)).comp φ
  let m := pencil Polynomial.X (c.mapMatrix a) (c.mapMatrix b)
  refine ⟨m.det, fun t => ?_⟩
  change Polynomial.evalRingHom (φ t) m.det = _
  rw [RingHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  change (((1-Polynomial.X) * c (a i j)) + Polynomial.X * c (b i j)).eval (φ t) =
    φ ((1-t) * a i j + t * b i j)
  simp [c]
  exact mul_comm _ _

lemma interpolate (hφ : (Set.range φ).Infinite) (f g : Fin d → R)
    (a b : Mat d R) (ha : a *ᵥ f = g) (hb : b *ᵥ g = f) :
    ∃ a' b' : Mat d R, φ (a'.det * b'.det) ≠ 0 ∧ a' *ᵥ f = b' *ᵥ g := by
  obtain ⟨p,hp⟩ := poly φ 1 a
  obtain ⟨q,hq⟩ := poly φ b 1
  have h : ∃ t, (p*q).eval (φ t) ≠ 0 := by
    by_contra! hn
    have e := Polynomial.eq_zero_of_infinite_isRoot (p*q)
      (hφ.mono (Set.range_subset_iff.mpr hn))
    rcases mul_eq_zero.mp e with e|e
    · simpa [e,pencil] using hp 0
    · simpa [e,pencil] using hq 1
  obtain ⟨t,ht⟩ := h
  rw [Polynomial.eval_mul, hp, hq, ← map_mul] at ht
  refine ⟨_,_,ht,?_⟩
  simp only [pencil, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ha, hb]

lemma gl {a b : Mat d R} (f g : Fin d → R) (h : a *ᵥ f = b *ᵥ g)
    (hu : IsUnit (a.det * b.det)) :
    ∃ m : Mat d R, IsUnit m ∧ m *ᵥ f = g := by
  rw [IsUnit.mul_iff, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.isUnit_iff_isUnit_det] at hu
  rcases hu with ⟨ha,b,rfl⟩
  exact ⟨_, (b⁻¹).isUnit.mul ha,
    by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]⟩

end Interpolate

variable [Infinite k] (π : X ⟶ Sp k)

include π in
lemma gl_affine [IsAffine X] (x : X)
    {I : X.IdealSheafData} {f g : Fin d → Γ(X, ⊤)}
    (hf : Cuts f I) (hg : Cuts g I) :
    ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U ∧
      ∃ m : Mat d Γ(U.toScheme, ⊤), IsUnit m ∧
        m *ᵥ (fun i => U.ι.appTop (f i)) = fun i => U.ι.appTop (g i) := by
  obtain ⟨a,ha⟩ := hf.matrix hg
  obtain ⟨b,hb⟩ := hg.matrix hf
  let r := (IsLocalRing.residue _).comp (X.germOs ⊤ x trivial)
  have hr : (Set.range r).Infinite :=
    let c := π.appTop.hom.comp Sp.global.toRingHom
    (Set.infinite_range_of_injective (r.comp c).injective).mono (Set.range_comp_subset_range c r)
  obtain ⟨s,t,hu,h⟩ := interpolate r hr f g a b ha hb
  let U := X.basicOpen (s.det * t.det)
  let p := U.ι.appTop.hom
  refine ⟨U, (X.mem_basicOpen' (s.det * t.det) ⟨x,trivial⟩).mpr
      ((IsLocalRing.residue_ne_zero_iff_isUnit (X.germOs ⊤ x trivial _)).mp hu),
    (isAffineOpen_top X).basicOpen _, gl (a := p.mapMatrix s) (b := p.mapMatrix t) _ _ ?_ ?_⟩
  · exact funext (fun i => (p.map_mulVec _ _ i).symm.trans
      ((congrArg p (congrFun h i)).trans (p.map_mulVec _ _ i)))
  · rw [← p.map_det, ← p.map_det, ← map_mul]
    exact isUnit_on _ U.ι (basic_range _).le

include π in
lemma gl_local (x : X) {I : X.IdealSheafData} {f g : Fin d → Γ(X, ⊤)}
    (hf : Cuts f I) (hg : Cuts g I) :
    ∃ (T : Scheme.{0}) (j : T ⟶ X), IsAffine T ∧ IsOpenImmersion j ∧ x ∈ Set.range j ∧
      ∃ m : Mat d Γ(T, ⊤), IsUnit m ∧
        m *ᵥ (fun i => j.appTop (f i)) = fun i => j.appTop (g i) := by
  obtain ⟨_,⟨U,hU,rfl⟩,hx,_⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ (⊤ : X.Opens) from trivial) isOpen_univ
  change X.Opens at U
  have : IsAffine U.toScheme := hU
  obtain ⟨V,hxV,hV,m,hm,e⟩ := gl_affine (U.ι ≫ π) ⟨x,hx⟩ (hf.map U.ι) (hg.map U.ι)
  refine ⟨_, V.ι ≫ U.ι, hV, inferInstance, ⟨⟨_,hxV⟩,rfl⟩, m, hm, ?_⟩
  simpa only [Scheme.Hom.comp_appTop_apply]

end Independence

/-- Symbols for two systems of equations cutting out the same closed
subscheme are equal locally. -/
lemma symbol_local [CycleClass.EtaleBundleFormula] [EtHomotopy] [IsAlgClosed k]
    (z : KummerRoot n k) (π : X ⟶ Sp k) [LocallyOfFiniteType π]
    (x : X) {I : X.IdealSheafData} {f g : Fin d → Γ(X, ⊤)}
    (hf : Cuts f I) (hg : Cuts g I)
    (hf' : locus f ⊆ S) (hg' : locus g ⊆ S) :
    ∃ (T : Scheme.{0}) (j : T ⟶ X), IsOpenImmersion j ∧ x ∈ Set.range j ∧
      pull j (.refl (j ⁻¹' S)) (symbol (z.sp.pull π) f hf') =
      pull j (.refl (j ⁻¹' S)) (symbol (z.sp.pull π) g hg') := by
  obtain ⟨T,j,_,hj,hx,m,hm,e⟩ := Independence.gl_local π x hf hg
  have : IsSFT (j ≫ π) := ⟨⟩
  refine ⟨T, j, hj, hx, ?_⟩
  rw [pull_symbol, pull_symbol, ← KummerRoot.pull_comp]
  exact symbol_gl _ _ _ _ _ hm e _ _

end OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport
