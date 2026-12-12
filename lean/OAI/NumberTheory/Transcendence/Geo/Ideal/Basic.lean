module

public import OAI.NumberTheory.Transcendence.Geo.Ideal.Defs
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! # Stalks of ideal sheaves
* `Scheme.IdealSheafData.map_germOs_ideal`: on affine opens the stalk is
  obtained by extending the ideal of sections.
* `le_iff_stalk`: stalks detect inclusion of ideals (in particular equality).
* `ofStalk` constructor from locally presented stalks of ideals.
* Formula `stalk_comap` for stalks of pullbacks. Kernel formulas.
-/

@[expose] public section
noncomputable section

open CategoryTheory Filter Topology

namespace AlgebraicGeometry.Scheme

universe u
variable {X Y : Scheme.{u}}

namespace IdealSheafData

lemma exists_affine_nhds {x : X} {p : X → Prop} (h : ∀ᶠ y in 𝓝 x, p y) :
    ∃ U : X.affineOpens, x ∈ U.1 ∧ ∀ y ∈ U.1, p y := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, h⟩ := X.isBasis_affineOpens.mem_nhds_iff.mp h
  exact ⟨⟨U, hU⟩, hx, fun _ hy ↦ h hy⟩

lemma exists_mem_affine (x : X) : ∃ U : X.affineOpens, x ∈ U.1 := by
  obtain ⟨U, hx, -⟩ := exists_affine_nhds (x := x) (eventually_true _)
  exact ⟨U, hx⟩

section affineAux

lemma map_germOs_res {U V : X.Opens} (i : V ⟶ U) (J : Ideal Γ(X, U))
    (x : X) (hx : x ∈ V) :
    (J.map (X.presheaf.map i.op).hom).map (X.germOs V x hx) =
      J.map (X.germOs U x (i.le hx)) := by
  rw [Ideal.map_map, RingHom.ext (f := RingHom.comp _ _) (X.germOs_res i x hx)]

lemma ideal_ext {U : X.Opens} (hU : IsAffineOpen U) {J K : Ideal Γ(X, U)}
    (h : ∀ (x : X) (hx : x ∈ U),
      J.map (X.germOs U x hx) = K.map (X.germOs U x hx)) : J = K :=
  hU.ideal_ext_iff.mpr h

lemma mem_ideal_of_germs {U : X.Opens} (hU : IsAffineOpen U) {J : Ideal Γ(X, U)}
    {s : Γ(X, U)}
    (h : ∀ (x : X) (hx : x ∈ U),
      X.germOs U x hx s ∈ J.map (X.germOs U x hx)) : s ∈ J :=
  hU.mem_ideal_iff.mpr h

private lemma isLocalization_germ {U : X.Opens} (hU : IsAffineOpen U)
    (x : X) (hx : x ∈ U) :
    letI := (X.germOs U x hx).toAlgebra
    IsLocalization (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (X.Os x) :=
  hU.isLocalization_stalk ⟨x,hx⟩

end affineAux

section stalk

variable (I J : X.IdealSheafData) {U : X.affineOpens} {x : X}

@[simp]
lemma map_germOs_ideal (U : X.affineOpens) (x : X) (hx : x ∈ U.1) :
    (I.ideal U).map (X.germOs U x hx) = I.stalk x := by
  unfold stalk
  refine le_antisymm (le_iSup₂_of_le U hx le_rfl)
    (iSup₂_le fun V hx' ↦ ?_)
  obtain ⟨W, hx'', h⟩ := exists_affine_nhds
    ((U.1.isOpen.eventually_mem hx).and (V.1.isOpen.eventually_mem hx'))
  have i : W ≤ U := fun y hy ↦ (h y hy).1
  have j : W ≤ V := fun y hy ↦ (h y hy).2
  rw [← map_germOs_res (homOfLE i) _ x hx'', ← map_germOs_res (homOfLE j) _ x hx'']
  erw [I.map_ideal i, I.map_ideal j]

lemma mem_ideal_iff {s : Γ(X, U)} :
    s ∈ I.ideal U ↔ ∀ (x : X) (hx : x ∈ U.1), X.germOs U x hx s ∈ I.stalk x := by
  refine ⟨fun hs x hx ↦ ?_, fun h ↦ mem_ideal_of_germs U.2 fun x hx ↦ ?_⟩
  · rw [← I.map_germOs_ideal U x hx]
    exact Ideal.mem_map_of_mem _ hs
  · rw [I.map_germOs_ideal]
    exact h x hx

lemma germOs_mem_stalk {s : Γ(X, U)} (hs : s ∈ I.ideal U) (x : X) (hx : x ∈ U.1) :
    X.germOs U x hx s ∈ I.stalk x :=
  I.mem_ideal_iff.mp hs x hx

lemma ideal_le_iff :
    I.ideal U ≤ J.ideal U ↔ ∀ x ∈ U.1, I.stalk x ≤ J.stalk x := by
  constructor
  · intro h y hy
    rw [← I.map_germOs_ideal U y hy, ← J.map_germOs_ideal U y hy]
    exact Ideal.map_mono h
  · intro h s hs
    exact J.mem_ideal_iff.mpr fun y hy ↦ h y hy (I.germOs_mem_stalk hs y hy)

lemma ideal_eq_iff :
    I.ideal U = J.ideal U ↔ ∀ x ∈ U.1, I.stalk x = J.stalk x := by
  simp only [le_antisymm_iff, ideal_le_iff, forall_and]

lemma le_iff_stalk : I ≤ J ↔ ∀ x, I.stalk x ≤ J.stalk x := by
  constructor
  · intro h y
    obtain ⟨V, hy⟩ := exists_mem_affine y
    exact (I.ideal_le_iff J).mp (h V) y hy
  · intro h V
    exact (I.ideal_le_iff J).mpr fun y _ ↦ h y

lemma stalk_mono : Monotone (stalk (X := X)) := fun _ _ h ↦ (le_iff_stalk _ _).mp h

lemma ext_stalk {I J : X.IdealSheafData} (h : ∀ x, I.stalk x = J.stalk x) : I = J :=
  le_antisymm ((le_iff_stalk _ _).mpr fun x ↦ (h x).le)
    ((le_iff_stalk _ _).mpr fun x ↦ (h x).ge)

lemma mem_support_iff_stalk_le :
    x ∈ I.support ↔ I.stalk x ≤ IsLocalRing.maximalIdeal _ := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  rw [mem_support_iff_of_mem hx, mem_zeroLocus_iff,
    ← I.map_germOs_ideal V x hx, Ideal.map_le_iff_le_comap]
  exact ⟨fun h s hs ↦ mt (X.mem_basicOpen s x hx).mpr (h s hs),
    fun h s hs ↦ mt (X.mem_basicOpen s x hx).mp (h hs)⟩

lemma mem_support_iff_stalk_ne_top :
    x ∈ I.support ↔ I.stalk x ≠ ⊤ :=
  I.mem_support_iff_stalk_le.trans ⟨fun h ↦ ne_top_of_le_ne_top
    (IsLocalRing.maximalIdeal.isMaximal _).ne_top h, IsLocalRing.le_maximalIdeal⟩

variable (x)

@[simp] lemma stalk_top : stalk ⊤ x = ⊤ := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx]
  exact Ideal.map_top _

@[simp] lemma stalk_bot : stalk ⊥ x = ⊥ := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx]
  exact Ideal.map_bot

@[simp] lemma stalk_sup : stalk (I ⊔ J) x = I.stalk x ⊔ J.stalk x := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx]
  exact Ideal.map_sup ..

@[simp] lemma stalk_mul : stalk (I * J) x = I.stalk x * J.stalk x := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx]
  exact Ideal.map_mul ..

@[simp] lemma stalk_pow (n : ℕ) : stalk (I ^ n) x = I.stalk x ^ n := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx]
  exact Ideal.map_pow ..

@[simp] lemma stalk_prod {ι : Type*} (s : Finset ι) (I : ι → X.IdealSheafData) :
    stalk (∏ i ∈ s, I i) x = ∏ i ∈ s, (I i).stalk x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => simp only [Finset.prod_insert h, stalk_mul, ih]

@[simp] lemma stalk_iSup {ι : Sort*} (I : ι → X.IdealSheafData) :
    stalk (⨆ i, I i) x = ⨆ i, (I i).stalk x := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx, IdealSheafData.gci.gc.l_iSup,
    iSup_apply, Ideal.map_iSup]

@[simp] lemma stalk_inf :
    (I ⊓ J).stalk x = I.stalk x ⊓ J.stalk x := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx]
  let := (X.germOs V x hx).toAlgebra
  have := isLocalization_germ V.2 x hx
  exact IsLocalization.map_inf (V.2.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl
    (X.Os x) (I.ideal V) (J.ideal V)

@[simp] lemma stalk_radical :
    I.radical.stalk x = (I.stalk x).radical := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx]
  let := (X.germOs V x hx).toAlgebra
  have := isLocalization_germ V.2 x hx
  exact IsLocalization.map_radical (V.2.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl
    (X.Os x) (I.ideal V)

end stalk

/-- An arbitrary family of ideals of stalks. -/
abbrev IdealFamily (X : Scheme.{u}) := (x : X) → Ideal (X.Os x)

section QC

variable {x : X} {I I' : IdealFamily X} {U V : X.Opens}

/-- A family of ideals is generated on `U` by sections of `J`. -/
def Represents (I : IdealFamily X) {U : X.Opens} (J : Ideal Γ(X, U)) : Prop :=
  ∀ (x : X) (hx : x ∈ U), J.map (X.germOs U x hx) = I x

/-- A family of ideals is quasi-coherent at `x`. -/
def QCAt (x : X) (I : IdealFamily X) : Prop :=
  ∃ (U : X.Opens) (_ : x ∈ U) (J : Ideal Γ(X, U)), Represents I J

lemma represents_ideal (K : X.IdealSheafData) (U : X.affineOpens) :
    Represents K.stalk (K.ideal U) :=
  K.map_germOs_ideal U

lemma qcAt_stalk (K : X.IdealSheafData) (x : X) : QCAt x K.stalk := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  exact ⟨V, hx, _, K.represents_ideal V⟩

lemma Represents.res {J : Ideal Γ(X, U)} (h : Represents I J)
    (i : V ⟶ U) :
    Represents I (J.map (X.presheaf.map i.op).hom) :=
  fun y hy ↦ (map_germOs_res i J y hy).trans (h y (i.le hy))

lemma QCAt.eventually (h : QCAt x I) : ∀ᶠ y in 𝓝 x, QCAt y I := by
  obtain ⟨W,hx,J,h⟩ := h
  exact (W.isOpen.eventually_mem hx).mono fun _ hy ↦ ⟨W,hy,J,h⟩

lemma QCAt.exists_affine_nhds (h : QCAt x I)
    {p : X → Prop} (hp : ∀ᶠ y in 𝓝 x, p y) :
    ∃ (U : X.affineOpens) (_ : x ∈ U.1) (_ : ∀ y ∈ U.1, p y)
      (J : Ideal Γ(X, U)), Represents I J := by
  obtain ⟨W,hx,J,h⟩ := h
  obtain ⟨U,hx,hU⟩ := IdealSheafData.exists_affine_nhds ((W.isOpen.eventually_mem hx).and hp)
  exact ⟨U,hx,fun y hy ↦ (hU y hy).2,_, h.res (homOfLE fun y hy ↦ (hU y hy).1)⟩

lemma QCAt.congr (h : QCAt x I) (e : ∀ᶠ y in 𝓝 x, I y = I' y) : QCAt x I' := by
  obtain ⟨W,hx,e,J,h⟩ := h.exists_affine_nhds e
  exact ⟨W,hx,J, fun y hy ↦ (h y hy).trans (e y hy)⟩

private def persist (I : IdealFamily X) (x : X) : Ideal (X.Os x) where
  carrier := {a | ∃ s, X.RegAt x s ∧ s x = a ∧ ∀ᶠ y in 𝓝 x, s y ∈ I y}
  zero_mem' := ⟨_, X.regAt_zero x, rfl, .of_forall fun y ↦ (I y).zero_mem⟩
  add_mem' := by
    rintro _ _ ⟨s,hs,rfl,h₁⟩ ⟨t,ht,rfl,h₂⟩
    exact ⟨_, hs.add ht, rfl, (h₁.and h₂).mono fun y hy ↦ (I y).add_mem hy.1 hy.2⟩
  smul_mem' := by
    rintro b _ ⟨t,ht,rfl,h₂⟩
    obtain ⟨s,hs,rfl⟩ := X.exists_regAt b
    exact ⟨_, hs.mul ht, rfl, h₂.mono fun y hy ↦ (I y).mul_mem_left (s y) hy⟩

private lemma le_persist (h : QCAt x I) : I x ≤ persist I x := by
  obtain ⟨W,hx,J,h⟩ := h
  rw [← h x hx, Ideal.map_le_iff_le_comap]
  intro t ht
  refine ⟨_, X.regOn_rawOf W t x hx, X.rawOf_apply t hx, ?_⟩
  filter_upwards [W.isOpen.mem_nhds hx] with y hy
  rw [X.rawOf_apply t hy, ← h y hy]
  exact Ideal.mem_map_of_mem _ ht

lemma QCAt.eventually_mem (h : QCAt x I) {s : X.Raw} (hs : X.RegAt x s)
    (hx : s x ∈ I x) : ∀ᶠ y in 𝓝 x, s y ∈ I y := by
  obtain ⟨t,ht,e,h⟩ := le_persist h hx
  filter_upwards [ht.eventuallyEq hs e, h] with y e hy
  rwa [← e]

lemma eventually_mem_stalk (I : X.IdealSheafData) {s : X.Raw} (hs : X.RegAt x s)
    (hx : s x ∈ I.stalk x) : ∀ᶠ y in 𝓝 x, s y ∈ I.stalk y :=
  (I.qcAt_stalk x).eventually_mem hs hx

lemma QCAt.eventually_top (h : QCAt x I) (hx : I x = ⊤) :
    ∀ᶠ y in 𝓝 x, I y = ⊤ :=
  (h.eventually_mem (X.regAt_one x) (hx.ge Submodule.mem_top)).mono
    fun _ hy ↦ (Ideal.eq_top_iff_one _).mpr hy

lemma Represents.comap {J : Ideal Γ(X, U)} (h : Represents I J) (f : Y ⟶ X) :
    Represents (fun y ↦ (I (f y)).map (f.mapOs y)) (J.map (f.app U).hom) := by
  intro y hy
  dsimp only
  rw [← h (f y) hy, Ideal.map_map, Ideal.map_map]
  refine congrArg (fun φ : Γ(X, U) →+* Y.Os y ↦ J.map φ) (RingHom.ext fun t ↦ ?_)
  exact (f.mapOs_germOs U y hy t).symm

lemma QCAt.comap (f : Y ⟶ X) (y : Y) (h : QCAt (f y) I) :
    QCAt y (fun z ↦ (I (f z)).map (f.mapOs z)) := by
  obtain ⟨W,hy,J,h⟩ := h
  exact ⟨f ⁻¹ᵁ W,hy,_,h.comap f⟩

lemma compact_directed {Z : Type*} [TopologicalSpace Z] {s : Set Z} (hs : IsCompact s)
    {ι : Type*} [Nonempty ι] (p : ι → Z → Prop)
    (hd : Directed (· ≤ ·) p) (cov : ∀ z ∈ s, ∃ i, ∀ᶠ y in 𝓝 z, p i y) :
    ∃ i, ∀ z ∈ s, p i z := by
  obtain ⟨i,hi⟩ := hs.elim_directed_cover (fun i ↦ interior {z | p i z})
    (fun _ ↦ isOpen_interior) (by
      intro z hz
      obtain ⟨i,h⟩ := cov z hz
      exact Set.mem_iUnion.mpr ⟨i, mem_interior_iff_mem_nhds.mpr h⟩)
    (fun i j ↦ by
      obtain ⟨k,h₁,h₂⟩ := hd i j
      exact ⟨k,interior_mono (fun z ↦ h₁ z), interior_mono (fun z ↦ h₂ z)⟩)
  exact ⟨i,fun _ hz ↦ interior_subset (hi hz)⟩

/-- Ideal defined by requiring membership in a family of ideals at every stalk in an open. -/
def sections (I : IdealFamily X) (U : X.Opens) : Ideal Γ(X, U) :=
  ⨅ (x : X) (hx : x ∈ U), (I x).comap (X.germOs U x hx)

lemma mem_sections {s : Γ(X, U)} :
    s ∈ sections I U ↔ ∀ (x : X) (hx : x ∈ U), X.germOs U x hx s ∈ I x := by
  simp only [sections, Ideal.mem_iInf, Ideal.mem_comap]

lemma Represents.sections_eq (hU : IsAffineOpen U) {J : Ideal Γ(X, U)}
    (h : Represents I J) : sections I U = J := by
  refine le_antisymm (fun s hs ↦ mem_ideal_of_germs hU fun y hy ↦ ?_)
    (fun s hs ↦ mem_sections.mpr fun y hy ↦ ?_)
  · rw [h y hy]
    exact mem_sections.mp hs y hy
  · rw [← h y hy]
    exact Ideal.mem_map_of_mem _ hs

private lemma Represents.exists_power (hU : IsAffineOpen U) {J : Ideal Γ(X, U)}
    (h : Represents I J) (s f : Γ(X, U))
    (hs : ∀ (x : X) (hx : x ∈ U),
      IsUnit (X.germOs U x hx f) → X.germOs U x hx s ∈ I x) :
    ∃ n : ℕ, f ^ n * s ∈ sections I U := by
  let i := homOfLE (X.basicOpen_le f)
  have hm : X.presheaf.map i.op s ∈ J.map (X.presheaf.map i.op).hom := by
    rw [← (h.res i).sections_eq (hU.basicOpen f)]
    refine mem_sections.mpr fun y hy ↦ ?_
    rw [X.germOs_res i y hy]
    exact hs y _ ((X.mem_basicOpen f y _).mp hy)
  have := hU.isLocalization_basicOpen f
  obtain ⟨_,⟨n,rfl⟩,hn⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (.powers f) Γ(X, X.basicOpen f) J s).mp hm
  rw [h.sections_eq hU]
  exact ⟨n,hn⟩

lemma exists_power_mem_sections (hc : IsCompact (U : Set X)) (h : ∀ x ∈ U, QCAt x I)
    (s f : Γ(X, U))
    (hs : ∀ (x : X) (hx : x ∈ U),
      IsUnit (X.germOs U x hx f) → X.germOs U x hx s ∈ I x) :
    ∃ n : ℕ, f ^ n * s ∈ sections I U := by
  let p (n : ℕ) (x : X) := ∀ hx : x ∈ U, X.germOs U x hx (f ^ n * s) ∈ I x
  suffices ∃ n, ∀ x ∈ U, p n x by
    obtain ⟨n,hn⟩ := this
    exact ⟨n, mem_sections.mpr fun x hx ↦ hn x hx hx⟩
  refine compact_directed hc p (Monotone.directed_le ?_) ?_
  · intro m n hm y hy hy'
    rw [← Nat.sub_add_cancel hm, pow_add, mul_assoc, map_mul]
    exact (I y).mul_mem_left _ (hy hy')
  · intro y hy
    obtain ⟨W,hy,r,J,hJ⟩ := (h y hy).exists_affine_nhds (U.isOpen.eventually_mem hy)
    let i : W.1 ⟶ U := homOfLE fun z ↦ r z
    obtain ⟨n,hn⟩ := hJ.exists_power W.2 (X.presheaf.map i.op s) (X.presheaf.map i.op f)
      (fun z hz ↦ by
        rw [X.germOs_res i z hz, X.germOs_res i z hz]
        exact hs z _)
    refine ⟨n, (W.1.isOpen.eventually_mem hy).mono fun z hz _ ↦ ?_⟩
    rw [← X.germOs_res i z hz, map_mul, map_pow]
    exact mem_sections.mp hn z hz

lemma germ_fraction (hU : IsAffineOpen U) (hx : x ∈ U) (a : X.Os x) :
    ∃ (b : X.Os x) (s : Γ(X, U)), IsUnit b ∧ b * a = X.germOs U x hx s := by
  let := (X.germOs U x hx).toAlgebra
  have := isLocalization_germ hU x hx
  obtain ⟨⟨s,t⟩,h⟩ := IsLocalization.surj
    (hU.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl a
  exact ⟨_, s, IsLocalization.map_units _ t, (mul_comm ..).trans h⟩

lemma represents_sections (hU : IsAffineOpen U) (h : ∀ x ∈ U, QCAt x I) :
    Represents I (sections I U) := by
  intro x hx
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun _ hs ↦ mem_sections.mp hs x hx) ?_
  intro a ha
  obtain ⟨b,s,hb,e⟩ := germ_fraction hU hx a
  rw [← Ideal.unit_mul_mem_iff_mem _ hb, e] at ha ⊢
  have he := (h x hx).eventually_mem (X.regOn_rawOf U s x hx)
    (by rwa [X.rawOf_apply s hx])
  obtain ⟨W,hx',hW⟩ := exists_affine_nhds he
  obtain ⟨f,hf,hxf⟩ := hU.exists_basicOpen_le (V := W.1) ⟨x,hx'⟩ hx
  obtain ⟨n,hn⟩ := exists_power_mem_sections hU.isCompact h s f
    (fun y hy hu ↦ by
      rw [← X.rawOf_apply s hy]
      exact hW y (hf ((X.mem_basicOpen f y hy).mpr hu)))
  have hu : IsUnit (X.germOs U x hx f) := (X.mem_basicOpen f x hx).mp hxf
  rw [← Ideal.unit_mul_mem_iff_mem _ (hu.pow n), ← map_pow, ← map_mul]
  exact Ideal.mem_map_of_mem _ hn

/-- Construct a quasi-coherent ideal from stalks that are locally generated by sections. -/
def ofStalk (I : IdealFamily X) (h : ∀ x, QCAt x I) : X.IdealSheafData where
  ideal W := sections I W
  map_ideal_basicOpen W f :=
    (((represents_sections W.2 (fun y _ ↦ h y)).res
      (homOfLE (X.basicOpen_le f))).sections_eq (W.2.basicOpen f)).symm

lemma ofStalk_ideal (h : ∀ x, QCAt x I) (W : X.affineOpens) :
    (ofStalk I h).ideal W = sections I W := rfl

@[simp] lemma stalk_ofStalk (h : ∀ x, QCAt x I) : (ofStalk I h).stalk = I := by
  funext y
  obtain ⟨W, hy⟩ := exists_mem_affine y
  rw [← map_germOs_ideal _ W y hy, ofStalk_ideal]
  exact represents_sections W.2 (fun z _ ↦ h z) y hy

@[simp] lemma sections_stalk (I : X.IdealSheafData) (W : X.affineOpens) :
    sections I.stalk W = I.ideal W :=
  (I.represents_ideal W).sections_eq W.2

end QC

end IdealSheafData

open IdealSheafData

namespace Hom

variable (f : X ⟶ Y)

private lemma mem_ker_app_iff (U : Y.Opens) (t : Γ(Y, U)) :
    t ∈ RingHom.ker (f.app U).hom ↔
      ∀ (x : X) (hx : f x ∈ U), Y.germOs U (f x) hx t ∈ RingHom.ker (f.mapOs x) := by
  constructor
  · intro h x hx
    have h : f.app U t = 0 := RingHom.mem_ker.mp h
    rw [RingHom.mem_ker, f.mapOs_germOs, h, map_zero]
  · intro h
    apply RingHom.mem_ker.mpr
    change f.app U t = 0
    refine X.germOs_ext fun x hx ↦ ?_
    rw [map_zero, ← f.mapOs_germOs U x hx]
    exact RingHom.mem_ker.mp (h x hx)

lemma stalk_ker_le (x : X) : f.ker.stalk (f x) ≤ RingHom.ker (f.mapOs x) := by
  obtain ⟨U,hx⟩ := exists_mem_affine (f x)
  rw [← f.ker.map_germOs_ideal U _ hx, Ideal.map_le_iff_le_comap]
  intro t ht
  exact (f.mem_ker_app_iff U t).mp (f.ideal_ker_le U ht) x hx

lemma le_ker_iff_stalk (I : Y.IdealSheafData) :
    I ≤ f.ker ↔ ∀ x, I.stalk (f x) ≤ RingHom.ker (f.mapOs x) := by
  refine ⟨fun h x ↦ (stalk_mono h _).trans (f.stalk_ker_le x), fun h ↦ ?_⟩
  exact le_ofIdeals_iff.mpr fun U t ht ↦ (f.mem_ker_app_iff U t).mpr fun x hx ↦
    h x (I.germOs_mem_stalk ht _ hx)

lemma mem_stalk_ker_iff [QuasiCompact f] {y : Y} {s : Y.Raw}
    (hs : Y.RegAt y s) :
    s y ∈ f.ker.stalk y ↔ ∀ᶠ x in Filter.comap f (𝓝 y), f.rawMap s x = 0 := by
  constructor
  · intro h
    exact ⟨{z | s z ∈ f.ker.stalk z}, f.ker.eventually_mem_stalk hs h,
      fun x hx ↦ RingHom.mem_ker.mp (f.stalk_ker_le x hx)⟩
  · rintro ⟨V,hV,h⟩
    obtain ⟨U,hy,hU⟩ := exists_affine_nhds ((show ∀ᶠ z in 𝓝 y, z ∈ V from hV).and hs.eventually)
    have hreg : Y.RegOn U s := fun z hz ↦ (hU z hz).2
    obtain ⟨t,ht⟩ := hreg.exists_section
    rw [← ht y hy]
    refine f.ker.germOs_mem_stalk (U := U) ?_ y hy
    rw [ker_apply, f.mem_ker_app_iff]
    intro x hx
    rw [ht _ hx]
    exact RingHom.mem_ker.mpr (@h x (hU _ hx).1)

lemma stalk_ker_of_isInducing [QuasiCompact f] (hf : IsInducing f) (x : X) :
    f.ker.stalk (f x) = RingHom.ker (f.mapOs x) := by
  refine le_antisymm (f.stalk_ker_le x) ?_
  intro a ha
  obtain ⟨s,hs,rfl⟩ := Y.exists_regAt a
  rw [f.mem_stalk_ker_iff hs, ← hf.nhds_eq_comap]
  exact (hs.map f x).eventuallyEq (X.regAt_zero x) (RingHom.mem_ker.mp ha)

lemma stalk_ker [IsClosedImmersion f] (x : X) :
    f.ker.stalk (f x) = RingHom.ker (f.mapOs x) :=
  f.stalk_ker_of_isInducing f.isClosedEmbedding.isInducing x

lemma stalk_ker' [IsClosedImmersion f] (x : X) (y : Y) (h : f x = y) :
    f.ker.stalk y = RingHom.ker (f.mapOs' x y h) := by
  subst y; exact f.stalk_ker x

end Hom

namespace IdealSheafData

lemma ker_mapOs_subschemeι (I : X.IdealSheafData) (x : I.subscheme) :
    RingHom.ker (I.subschemeι.mapOs x) = I.stalk (I.subschemeι x) := by
  rw [← I.subschemeι.stalk_ker, ker_subschemeι]

variable (I : Y.IdealSheafData) (f : X ⟶ Y)

lemma comap_le_iff_stalk (J : X.IdealSheafData) :
    I.comap f ≤ J ↔ ∀ x, (I.stalk (f x)).map (f.mapOs x) ≤ J.stalk x := by
  rw [← le_map_iff_comap_le, map, Hom.le_ker_iff_stalk]
  have e (y : J.subscheme) :
      I.stalk ((J.subschemeι ≫ f) y) ≤ RingHom.ker ((J.subschemeι ≫ f).mapOs y) ↔
      (I.stalk (f (J.subschemeι y))).map (f.mapOs (J.subschemeι y)) ≤
        J.stalk (J.subschemeι y) := by
    rw [Ideal.map_le_iff_le_comap, ← ker_mapOs_subschemeι, RingHom.comap_ker, Hom.comp_mapOs]
    rfl
  refine ⟨fun h x ↦ ?_, fun h y ↦ (e y).mpr (h _)⟩
  by_cases hx : J.stalk x = ⊤
  · exact le_top.trans hx.ge
  obtain ⟨y,rfl⟩ := J.range_subschemeι.ge (J.mem_support_iff_stalk_ne_top.mpr hx)
  exact (e y).mp (h y)

@[simp] lemma stalk_comap (x : X) :
    (I.comap f).stalk x = (I.stalk (f x)).map (f.mapOs x) := by
  refine le_antisymm ?_ ((I.comap_le_iff_stalk f _).mp le_rfl x)
  have h y := (I.qcAt_stalk _).comap f y
  have hle : I.comap f ≤ ofStalk _ h :=
    (I.comap_le_iff_stalk f _).mpr fun y ↦ by rw [stalk_ofStalk]
  have := stalk_mono hle x
  rw [stalk_ofStalk] at this
  exact this

lemma stalk_comap' (x : X) (y : Y) (h : f x = y) :
    (I.comap f).stalk x = (I.stalk y).map (f.mapOs' x y h) := by
  subst y; exact I.stalk_comap f x

lemma comap_eq_bot_iff : I.comap f = ⊥ ↔ I ≤ f.ker := by
  rw [← le_bot_iff, ← le_map_iff_comap_le, map_bot]

@[simp] lemma comap_mul (I J : Y.IdealSheafData) (f : X ⟶ Y) :
    (I * J).comap f = I.comap f * J.comap f :=
  ext_stalk fun _ ↦ by simp [Ideal.map_mul]

@[simp] lemma comap_pow (n : ℕ) :
    (I ^ n).comap f = I.comap f ^ n :=
  ext_stalk fun _ ↦ by simp [Ideal.map_pow]

@[simp] lemma comap_prod {ι : Type*} (s : Finset ι) (I : ι → Y.IdealSheafData) :
    (∏ i ∈ s, I i).comap f = ∏ i ∈ s, (I i).comap f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [comap_top]
  | @insert i s h ih => simp only [Finset.prod_insert h, comap_mul, ih]

lemma ideal_comap (U : Y.affineOpens) (V : X.affineOpens) (e : V.1 ≤ f ⁻¹ᵁ U) :
    (I.comap f).ideal V = (I.ideal U).map (f.appLE U V e).hom := by
  have h := ((I.represents_ideal U).comap f).res (homOfLE e)
  rw [Ideal.map_map] at h
  refine ideal_ext V.2 fun x hx ↦ ?_
  rw [map_germOs_ideal, stalk_comap]
  exact (h x hx).symm

end IdealSheafData

end AlgebraicGeometry.Scheme
