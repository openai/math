module

public import OAI.NumberTheory.Transcendence.Geo.Ideal.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! # Ideals of finite type and effective Cartier divisors
* `IdealSheafData.fg_iff`: finite generation over affines is local.
* `IdealSheafData.FGAt`: local predicate on families of ideals,
  with methods such as `FGAt.eventually_eq` for spreading out equality.
* `IdealSheafData.isCartier_iff`: criterion by local equations.
-/

@[expose] public section
noncomputable section

open CategoryTheory Filter Topology

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u
variable {X Y : Scheme.{u}} {x : X} {U : X.Opens}

section FGAt

variable {I J : IdealFamily X}

/-- A family of ideals is quasi-coherent of finite type at `x`. -/
def FGAt (x : X) (I : IdealFamily X) : Prop :=
  ∃ (U : X.Opens) (_ : x ∈ U) (K : Ideal Γ(X, U)), K.FG ∧ Represents I K

lemma FGAt.qcAt (h : FGAt x I) : QCAt x I := by
  obtain ⟨W,hx,K,-,h⟩ := h
  exact ⟨W,hx,K,h⟩

lemma FGAt.fg (h : FGAt x I) : (I x).FG := by
  obtain ⟨W,hx,K,hK,h⟩ := h
  rw [← h x hx]
  exact Ideal.FG.map hK _

lemma FGAt.eventually (h : FGAt x I) : ∀ᶠ y in 𝓝 x, FGAt y I := by
  obtain ⟨W,hx,K,hK,h⟩ := h
  exact (W.isOpen.eventually_mem hx).mono fun _ hy ↦ ⟨W,hy,K,hK,h⟩

lemma FGAt.exists_affine_nhds (h : FGAt x I)
    {p : X → Prop} (hp : ∀ᶠ y in 𝓝 x, p y) :
    ∃ (U : X.affineOpens) (_ : x ∈ U.1) (_ : ∀ y ∈ U.1, p y)
      (K : Ideal Γ(X, U)), K.FG ∧ Represents I K := by
  obtain ⟨W,hx,K,hK,h⟩ := h
  obtain ⟨V,hx,hV⟩ := IdealSheafData.exists_affine_nhds ((W.isOpen.eventually_mem hx).and hp)
  exact ⟨V,hx,fun y hy ↦ (hV y hy).2, _, Ideal.FG.map hK _,
    h.res (homOfLE fun y hy ↦ (hV y hy).1)⟩

lemma FGAt.congr (h : FGAt x I) (e : ∀ᶠ y in 𝓝 x, I y = J y) : FGAt x J := by
  obtain ⟨W,hx,e,K,hK,h⟩ := h.exists_affine_nhds e
  exact ⟨W,hx,K,hK, fun y hy ↦ (h y hy).trans (e y hy)⟩

lemma FGAt.exists_span (h : FGAt x I) :
    ∃ (n : ℕ) (s : Fin n → X.Raw), (∀ i, X.RegAt x (s i)) ∧
      ∀ᶠ y in 𝓝 x, I y = Ideal.span (Set.range fun i ↦ s i y) := by
  obtain ⟨W,hx,K,hK,h⟩ := h
  obtain ⟨n,t,e⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hK
  refine ⟨n,fun i ↦ X.rawOf W (t i),fun i ↦ X.regOn_rawOf W (t i) x hx,?_⟩
  change Ideal.span _ = K at e
  filter_upwards [W.isOpen.mem_nhds hx] with y hy
  simp only [X.rawOf_apply _ hy, ← h y hy, ← e, Ideal.map_span, ← Set.range_comp,
    Function.comp_def]

lemma fgAt_span {ι : Sort*} [Finite ι] {s : ι → X.Raw} (h : ∀ i, X.RegAt x (s i)) :
    FGAt x (fun y ↦ Ideal.span (Set.range fun i ↦ s i y)) := by
  obtain ⟨W,hx,hW⟩ := exists_affine_nhds (eventually_all.mpr fun i ↦ (h i).eventually)
  have hreg i : X.RegOn W (s i) := fun y hy ↦ hW y hy i
  refine ⟨W,hx, Ideal.span (Set.range fun i ↦ (hreg i).sectionOf),
    Submodule.fg_span (Set.finite_range _), fun y hy ↦ ?_⟩
  simp only [Ideal.map_span, ← Set.range_comp, Function.comp_def, RegOn.germOs_sectionOf]

lemma fgAt_span_singleton {s : X.Raw} (h : X.RegAt x s) :
    FGAt x (fun y ↦ Ideal.span {s y}) := by
  simpa only [Set.range_const] using
    (fgAt_span (s := fun _ : Unit ↦ s) fun _ ↦ h)

lemma FGAt.eventually_le (h : FGAt x I) (h' : QCAt x J) (hle : I x ≤ J x) :
    ∀ᶠ y in 𝓝 x, I y ≤ J y := by
  obtain ⟨n,s,hs,e⟩ := h.exists_span
  rw [e.self_of_nhds, Ideal.span_le] at hle
  filter_upwards [e, eventually_all.mpr fun i ↦ h'.eventually_mem (hs i) (hle ⟨i,rfl⟩)]
    with y he hy
  rw [he, Ideal.span_le]
  rintro _ ⟨i,rfl⟩
  exact hy i

lemma FGAt.eventually_eq (h : FGAt x I) (h' : FGAt x J) (he : I x = J x) :
    ∀ᶠ y in 𝓝 x, I y = J y :=
  ((h.eventually_le h'.qcAt he.le).and (h'.eventually_le h.qcAt he.ge)).mono
    fun _ hy ↦ le_antisymm hy.1 hy.2

lemma FGAt.comap (f : Y ⟶ X) (y : Y) (h : FGAt (f y) I) :
    FGAt y (fun z ↦ (I (f z)).map (f.mapOs z)) := by
  obtain ⟨W,hy,K,hK,h⟩ := h
  exact ⟨f ⁻¹ᵁ W,hy,_,Ideal.FG.map hK _,h.comap f⟩

lemma QCAt.fgAt [IsLocallyNoetherian X] (h : QCAt x I) : FGAt x I := by
  obtain ⟨W,hx,-,K,h⟩ := h.exists_affine_nhds (eventually_true _)
  have := IsLocallyNoetherian.component_noetherian W
  exact ⟨W,hx,K, IsNoetherian.noetherian _, h⟩

lemma FGAt.exists₂ (h : FGAt x I) (h' : FGAt x J) :
    ∃ (U : X.affineOpens) (_ : x ∈ U.1) (K L : Ideal Γ(X, U)),
      K.FG ∧ Represents I K ∧ L.FG ∧ Represents J L := by
  obtain ⟨W,hx,K,hK,h⟩ := h
  obtain ⟨V,hx,hV,L,hL,h'⟩ := h'.exists_affine_nhds (W.isOpen.eventually_mem hx)
  exact ⟨V,hx,_,L, Ideal.FG.map hK _, h.res (homOfLE fun y ↦ hV y), hL,h'⟩

lemma fgAt_top (x : X) : FGAt x (fun _ ↦ ⊤) :=
  ⟨⊤, trivial, ⊤, Ideal.fg_top _, fun _ _ ↦ Ideal.map_top _⟩

lemma fgAt_bot (x : X) : FGAt x (fun _ ↦ ⊥) :=
  ⟨⊤, trivial, ⊥, Submodule.fg_bot, fun _ _ ↦ Ideal.map_bot⟩

lemma FGAt.sup (h : FGAt x I) (h' : FGAt x J) : FGAt x (fun y ↦ I y ⊔ J y) := by
  obtain ⟨W,hx,K,L,hK,h,hL,h'⟩ := h.exists₂ h'
  refine ⟨W,hx,K ⊔ L,Submodule.FG.sup hK hL, fun y hy ↦ ?_⟩
  rw [Ideal.map_sup, h y hy, h' y hy]

lemma FGAt.mul (h : FGAt x I) (h' : FGAt x J) : FGAt x (fun y ↦ I y * J y) := by
  obtain ⟨W,hx,K,L,hK,h,hL,h'⟩ := h.exists₂ h'
  refine ⟨W,hx,K * L,hK.mul hL, fun y hy ↦ ?_⟩
  rw [Ideal.map_mul, h y hy, h' y hy]

lemma FGAt.pow (h : FGAt x I) (n : ℕ) : FGAt x (fun y ↦ I y ^ n) := by
  induction n with
  | zero => simpa using fgAt_top x
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul h

end FGAt

lemma exists_fg_subideal {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (K : Ideal R) (h : (K.map φ).FG) :
    ∃ L : Ideal R, L ≤ K ∧ L.FG ∧ K.map φ ≤ L.map φ := by
  obtain ⟨s,hs,e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := S)
    (φ '' (K : Set R))).mp h
  change K.map φ = Ideal.span (s : Set S) at e
  choose a ha hφ using fun i : s => hs i.2
  refine ⟨Ideal.span (Set.range a), Ideal.span_le.mpr ?_,
    Submodule.fg_span (Set.finite_range _), ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ha i
  · rw [e, Ideal.map_span]
    exact Ideal.span_mono fun x hx ↦ ⟨_, ⟨⟨x,hx⟩,rfl⟩, hφ ⟨x,hx⟩⟩

lemma Represents.fg {I : IdealFamily X} (hU : IsAffineOpen U) {K : Ideal Γ(X, U)}
    (h : Represents I K) (hfg : ∀ x ∈ U, FGAt x I) :
    K.FG := by
  classical
  let T := {L : Ideal Γ(X, U) // L ≤ K ∧ L.FG}
  have : Nonempty T := ⟨⟨⊥, bot_le, Submodule.fg_bot⟩⟩
  let p (L : T) (x : X) := ∀ hx : x ∈ U, I x ≤ L.1.map (X.germOs U x hx)
  have hd : Directed (· ≤ ·) p := by
    have hm (L M : T) (hle : L.1 ≤ M.1) : p L ≤ p M :=
      fun _ h hx ↦ (h hx).trans (Ideal.map_mono hle)
    intro L M
    exact ⟨⟨_,sup_le L.2.1 M.2.1, Submodule.FG.sup L.2.2 M.2.2⟩,
      hm _ _ le_sup_left, hm _ _ le_sup_right⟩
  have cov (x : X) (hx : x ∈ U) : ∃ L, ∀ᶠ y in 𝓝 x, p L y := by
    obtain ⟨L,hL,hf,e⟩ := exists_fg_subideal (X.germOs U x hx) K
      (by rw [h x hx]; exact (hfg x hx).fg)
    let J y := if hy : y ∈ U then L.map (X.germOs U y hy) else ⊥
    have hJ : QCAt x J := ⟨U,hx,L,fun y hy ↦ by simp [J,hy]⟩
    rw [h x hx] at e
    refine ⟨⟨L,hL,hf⟩, ((hfg x hx).eventually_le hJ (by simpa [J,hx])).mono fun y hy hys ↦ ?_⟩
    simpa [J,hys] using hy
  obtain ⟨L,hL⟩ := compact_directed hU.isCompact p hd cov
  have e : K = L.1 :=
    ideal_ext hU fun x hx ↦ le_antisymm
      ((h x hx).le.trans (hL x hx hx)) (Ideal.map_mono L.2.1)
  rw [e]
  exact L.2.2

section FG

variable {I J : X.IdealSheafData}

lemma FG.fgAt (h : I.FG) (x : X) : FGAt x I.stalk := by
  obtain ⟨W,hx⟩ := exists_mem_affine x
  exact ⟨W,hx,_,h W,I.represents_ideal W⟩

lemma fg_iff : I.FG ↔ ∀ x, FGAt x I.stalk :=
  ⟨FG.fgAt, fun h W ↦ (I.represents_ideal W).fg W.2 fun x _ ↦ h x⟩

lemma fg (I : X.IdealSheafData) [IsLocallyNoetherian X] : I.FG :=
  fg_iff.mpr fun x ↦ (I.qcAt_stalk x).fgAt

lemma FG.fg_stalk (h : I.FG) (x : X) : (I.stalk x).FG :=
  (h.fgAt x).fg

lemma FG.eventually_stalk_le (h : I.FG) (hle : I.stalk x ≤ J.stalk x) :
    ∀ᶠ y in 𝓝 x, I.stalk y ≤ J.stalk y :=
  (h.fgAt x).eventually_le (J.qcAt_stalk x) hle

lemma FG.eventually_stalk_eq (h : I.FG) (h' : J.FG) (e : I.stalk x = J.stalk x) :
    ∀ᶠ y in 𝓝 x, I.stalk y = J.stalk y :=
  (h.fgAt x).eventually_eq (h'.fgAt x) e

lemma FG.comap (h : I.FG) (f : Y ⟶ X) : (I.comap f).FG :=
  fg_iff.mpr fun y ↦ ((h.fgAt _).comap f y).congr (.of_forall fun _ ↦ (I.stalk_comap _ _).symm)

lemma fg_top : (⊤ : X.IdealSheafData).FG := fun _ ↦ Ideal.fg_top _

lemma fg_bot : (⊥ : X.IdealSheafData).FG := fun _ ↦ Submodule.fg_bot

lemma FG.sup (h : I.FG) (h' : J.FG) : (I ⊔ J).FG :=
  fun U ↦ Submodule.FG.sup (h U) (h' U)

lemma FG.mul (h : I.FG) (h' : J.FG) : (I * J).FG :=
  fun U ↦ (h U).mul (h' U)

lemma FG.pow (h : I.FG) (n : ℕ) : (I ^ n).FG := by
  induction n with
  | zero => rw [pow_zero]; exact fg_top
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma fg_ideal_iff (W : X.affineOpens) :
    (I.ideal W).FG ↔ ∀ x ∈ W.1, FGAt x I.stalk :=
  ⟨fun h _ hx ↦ ⟨W,hx,_,h,I.represents_ideal W⟩,
    (I.represents_ideal W).fg W.2⟩

lemma fg_iff_of_isAffine [IsAffine X] :
    I.FG ↔ (I.ideal ⟨⊤, isAffineOpen_top _⟩).FG :=
  ⟨fun h ↦ h _, fun h ↦ fg_iff.mpr fun x ↦ (fg_ideal_iff _).mp h x trivial⟩

lemma fgAt_comap_iff (I : X.IdealSheafData) (f : Y ⟶ X) [IsOpenImmersion f] (y : Y) :
    FGAt y (I.comap f).stalk ↔ FGAt (f y) I.stalk := by
  refine ⟨fun h ↦ ?_, fun h ↦ (h.comap f y).congr
    (.of_forall fun _ ↦ (I.stalk_comap _ _).symm)⟩
  obtain ⟨W,hy,hW⟩ := exists_affine_nhds h.eventually
  let V : X.affineOpens := ⟨f ''ᵁ W.1, W.2.image_of_isOpenImmersion f⟩
  refine (fg_ideal_iff V).mp ?_ (f y) ⟨y,hy,rfl⟩
  have h' := (fg_ideal_iff W).mpr hW
  rw [ideal_comap_of_isOpenImmersion] at h'
  rw [← Ideal.map_comap_of_surjective (f.appIso W).inv.hom
    (ConcreteCategory.bijective_of_isIso (f.appIso W).inv).2 (I.ideal V)]
  exact Ideal.FG.map h' _

end FG

open scoped nonZeroDivisors

section principal

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A principal ideal defined by a nonzerodivisor. -/
def PrincipalCartier (I : Ideal R) : Prop :=
  ∃ a ∈ R⁰, I = Ideal.span {a}

namespace PrincipalCartier
variable {I J : Ideal R}

lemma of_le_span (h : PrincipalCartier I) {a : R} (hle : I ≤ Ideal.span {a}) : a ∈ R⁰ := by
  obtain ⟨b,hb,rfl⟩ := h
  obtain ⟨c,rfl⟩ := Ideal.span_singleton_le_span_singleton.mp hle
  exact (mul_mem_nonZeroDivisors.mp hb).1

lemma top : PrincipalCartier (⊤ : Ideal R) :=
  ⟨1, one_mem _, Ideal.span_singleton_one.symm⟩

lemma mul (h : PrincipalCartier I) (h' : PrincipalCartier J) : PrincipalCartier (I * J) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := h'
  exact ⟨_, mul_mem ha hb, Ideal.span_singleton_mul_span_singleton _ _⟩

lemma pow (h : PrincipalCartier I) (n : ℕ) : PrincipalCartier (I ^ n) := by
  induction n with
  | zero => simpa using top (R := R)
  | succ n ih => rw [pow_succ]; exact ih.mul h

end PrincipalCartier

lemma nonZeroDivisors_flat (φ : R →+* S) (hφ : φ.Flat) {a : R}
    (ha : a ∈ R⁰) : φ a ∈ S⁰ := by
  let := φ.toAlgebra
  have : Module.Flat R S := hφ
  have h : IsSMulRegular R a := fun _ _ ↦ (mul_cancel_left_mem_nonZeroDivisors ha).mp
  have h' : IsSMulRegular S (φ a) := IsSMulRegular.of_flat (S := S) h
  rw [mem_nonZeroDivisors_iff_left]
  exact fun _ e ↦ h' (e.trans (mul_zero _).symm)

lemma PrincipalCartier.map {I : Ideal R} (h : PrincipalCartier I) (φ : R →+* S)
    (hφ : φ.Flat) : PrincipalCartier (I.map φ) := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨φ a, nonZeroDivisors_flat φ hφ ha, by rw [Ideal.map_span, Set.image_singleton]⟩

lemma PrincipalCartier.of_map {I : Ideal R} (φ : R →+* S) (hφ : Function.Bijective φ)
    (h : PrincipalCartier (I.map φ)) : PrincipalCartier I := by
  let e := RingEquiv.ofBijective φ hφ
  have h' := h.map e.symm.toRingHom (RingHom.Flat.of_bijective e.symm.bijective)
  have he : e.symm.toRingHom.comp φ = RingHom.id _ :=
    RingHom.ext fun x ↦ e.symm_apply_apply x
  rwa [Ideal.map_map, he, Ideal.map_id] at h'

end principal

lemma nonZeroDivisors_of_germOs (s : Γ(X, U))
    (h : ∀ (x : X) (hx : x ∈ U), X.germOs U x hx s ∈ (X.Os x)⁰) :
    s ∈ (Γ(X, U))⁰ := by
  rw [mem_nonZeroDivisors_iff_left]
  intro a ha
  refine X.germOs_ext fun y hy ↦ (mul_cancel_left_mem_nonZeroDivisors (h y hy)).mp ?_
  rw [← map_mul, ← map_mul, ha, mul_zero]

lemma flat_germOs (hU : IsAffineOpen U) (x : X) (hx : x ∈ U) :
    (X.germOs U x hx).Flat := by
  let := (X.germOs U x hx).toAlgebra
  let p := (hU.primeIdealOf ⟨x,hx⟩).asIdeal
  have : IsLocalization p.primeCompl (X.Os x) := hU.isLocalization_stalk ⟨x,hx⟩
  exact IsLocalization.flat _ p.primeCompl

section Cartier

variable {I J : X.IdealSheafData}

lemma IsCartier.principal (h : I.IsCartier) (x : X) : PrincipalCartier (I.stalk x) :=
  h.exists_stalk x

lemma IsCartier.exists_span (h : I.IsCartier) (x : X) :
    ∃ s, X.RegAt x s ∧ ∀ᶠ y in 𝓝 x, I.stalk y = Ideal.span {s y} ∧ s y ∈ (X.Os y)⁰ := by
  obtain ⟨a,-,e⟩ := h.exists_stalk x
  obtain ⟨s,hs,rfl⟩ := X.exists_regAt a
  exact ⟨s,hs, ((h.fg.fgAt x).eventually_eq (fgAt_span_singleton hs) e).mono fun y hy ↦
    ⟨hy,(h.principal y).of_le_span hy.le⟩⟩

lemma isCartier_of_exists_span (h : ∀ x : X,
    ∃ s, X.RegAt x s ∧ ∀ᶠ y in 𝓝 x, I.stalk y = Ideal.span {s y} ∧ s y ∈ (X.Os y)⁰) :
    I.IsCartier := by
  refine ⟨fg_iff.mpr fun x ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨s,hs,e⟩ := h x
    exact (fgAt_span_singleton hs).congr (e.mono fun _ hy ↦ hy.1.symm)
  · obtain ⟨s,-,e⟩ := h x
    exact ⟨s x,e.self_of_nhds.2,e.self_of_nhds.1⟩

lemma IsCartier.exists_affine_nhds (h : I.IsCartier)
    {p : X → Prop} (hp : ∀ᶠ y in 𝓝 x, p y) :
    ∃ (U : X.affineOpens) (_ : x ∈ U.1) (_ : ∀ y ∈ U.1, p y) (a : Γ(X, U)),
      a ∈ (Γ(X, U))⁰ ∧ I.ideal U = Ideal.span {a} := by
  obtain ⟨s,hs,e⟩ := h.exists_span x
  obtain ⟨W,hx,hW⟩ := IdealSheafData.exists_affine_nhds ((hp.and hs.eventually).and e)
  have hr : X.RegOn W s := fun y hy ↦ (hW y hy).1.2
  obtain ⟨a,ha⟩ := hr.exists_section
  refine ⟨W,hx,fun y hy ↦ (hW y hy).1.1,a, nonZeroDivisors_of_germOs a (fun y hy ↦ ?_),
    ideal_ext W.2 fun y hy ↦ ?_⟩
  · rw [ha]; exact (hW y hy).2.2
  · rw [map_germOs_ideal, Ideal.map_span, Set.image_singleton, ha]
    exact (hW y hy).2.1

lemma isCartier_iff : I.IsCartier ↔
    ∀ x : X, ∃ (U : X.affineOpens) (_ : x ∈ U.1) (a : Γ(X, U)),
      a ∈ (Γ(X, U))⁰ ∧ I.ideal U = Ideal.span {a} := by
  constructor
  · intro h x
    obtain ⟨W,hx,-,a,ha⟩ := h.exists_affine_nhds (x := x) (eventually_true _)
    exact ⟨W,hx,a,ha⟩
  · intro h
    refine isCartier_of_exists_span fun x ↦ ?_
    obtain ⟨W,hx,a,ha,e⟩ := h x
    refine ⟨_, X.regOn_rawOf W a x hx, (W.1.isOpen.eventually_mem hx).mono fun y hy ↦ ?_⟩
    rw [X.rawOf_apply a hy, ← map_germOs_ideal I W y hy, e,
      Ideal.map_span, Set.image_singleton]
    exact ⟨rfl, nonZeroDivisors_flat _ (flat_germOs W.2 y hy) ha⟩

lemma isCartier_top : (⊤ : X.IdealSheafData).IsCartier := by
  refine ⟨fg_top, fun x ↦ ?_⟩
  rw [stalk_top]
  exact PrincipalCartier.top

lemma IsCartier.mul (h : I.IsCartier) (h' : J.IsCartier) : (I * J).IsCartier := by
  refine ⟨h.fg.mul h'.fg, fun x ↦ ?_⟩
  rw [stalk_mul]
  exact (h.principal x).mul (h'.principal x)

lemma IsCartier.pow (h : I.IsCartier) (n : ℕ) : (I ^ n).IsCartier := by
  refine ⟨h.fg.pow n, fun x ↦ ?_⟩
  rw [stalk_pow]
  exact (h.principal x).pow n

lemma IsCartier.comap (h : I.IsCartier) (f : Y ⟶ X) [Flat f] :
    (I.comap f).IsCartier := by
  refine ⟨h.fg.comap f, fun y ↦ ?_⟩
  rw [stalk_comap]
  exact (h.principal _).map (f.mapOs y) (Flat.stalkMap f y)

lemma isCartier_of_openImmersion (h : ∀ x : X,
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X) (_ : IsOpenImmersion f),
      x ∈ Set.range f ∧ (I.comap f).IsCartier) : I.IsCartier := by
  refine ⟨fg_iff.mpr fun x ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨Y,f,hf,⟨y,rfl⟩,h⟩ := h x
    exact (fgAt_comap_iff I f y).mp (h.fg.fgAt y)
  · obtain ⟨Y,f,hf,⟨y,rfl⟩,h⟩ := h x
    have h' := h.principal y
    rw [stalk_comap] at h'
    exact PrincipalCartier.of_map (f.mapOs y)
      (ConcreteCategory.bijective_of_isIso (f.stalkMap y)) h'

lemma isCartier_iff_openCover (𝒰 : X.OpenCover) :
    I.IsCartier ↔ ∀ i, (I.comap (𝒰.f i)).IsCartier := by
  refine ⟨fun h i ↦ h.comap _, fun h ↦ isCartier_of_openImmersion fun x ↦ ?_⟩
  obtain ⟨i,y,rfl⟩ := 𝒰.exists_eq x
  exact ⟨_,𝒰.f i,inferInstance,⟨y,rfl⟩,h i⟩

end Cartier

end AlgebraicGeometry.Scheme.IdealSheafData
