module

public import OAI.NumberTheory.Transcendence.Geo.QC.Finite
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Algebra.Module.LocalizedModule.Basic

/-!
# Explicit affine sheaf criterion

Suppose `X` has been identified homeomorphically with Spec A. Suppose a sheaf
of A-modules is given together with a map from an A-module D to its global
sections which identifies each stalk with the appropriate localization.
Then this map identifies D with global sections; moreover every section on
a basic open has the expected description with an allowed denominator.
We also record the two-set Mayer--Vietoris exactness calculation (on basic
opens), for use in affine cohomology vanishing.

The results of the first part are stated in terms of **raw** sections, to keep the
calculations elementary and readily applicable regardless of conventions
on representing actual sections. The argument does not require the action
by a ring *sheaf* to be given. See `QC.AffineModel`.

The second part treats modules `M` on a ringed space. Over an open, a module
over the ring of sections *models* `M` if `M` is obtained from it by extension
of scalars (`ModSh.Models`). This implies quasi-coherence. Conversely if
`M` admits a presentation on a compact open then we get such a model. On
an affine open the model is unique up to canonical isomorphism (by the
first part): the module of sections itself models `M` (`ModSh.SecModels`).
We also show equivalence there with the corollary on clearing denominators
(`ModSh.Extends`). This will be the key to local-to-global on affine schemes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

namespace QC

variable {X : Type} [TopologicalSpace X]
variable {A : Type*} [CommRing A]

section

variable (p : X ≃ₜ PrimeSpectrum A)

/-- Basic open set in a space identified with Spec. -/
def basic (a : A) : Opens X :=
  Opens.comap ⟨p, p.continuous⟩ (PrimeSpectrum.basicOpen a)

lemma mem_basic (x : X) (a : A) : x ∈ basic p a ↔ a ∉ (p x).asIdeal :=
  PrimeSpectrum.mem_basicOpen ..

lemma basic_mul (a b : A) : basic p (a * b) = basic p a ⊓ basic p b := by
  unfold basic
  rw [PrimeSpectrum.basicOpen_mul]; rfl

lemma mem_basic_mul (x : X) (a b : A) :
    x ∈ basic p (a * b) ↔ x ∈ basic p a ∧ x ∈ basic p b := by
  rw [basic_mul]; rfl

lemma basic_one : basic p 1 = ⊤ := by
  unfold basic
  rw [PrimeSpectrum.basicOpen_one]; rfl

lemma basic_zero : basic p 0 = ⊥ := by
  unfold basic
  rw [PrimeSpectrum.basicOpen_zero]; rfl

lemma basic_le_pow (a : A) (n : ℕ) : basic p a ≤ basic p (a ^ n) :=
  fun _ hx ↦ PrimeSpectrum.le_basicOpen_pow _ _ hx

lemma compact_basic (a : A) : IsCompact (basic p a : Set X) :=
  p.isCompact_preimage.mpr (PrimeSpectrum.isCompact_basicOpen a)

lemma exists_basic {x : X} {W : Set X} (h : W ∈ 𝓝 x) :
    ∃ a, x ∈ basic p a ∧ ↑(basic p a) ⊆ W := by
  have h' : p.symm ⁻¹' W ∈ 𝓝 (p x) :=
    p.symm.continuous.continuousAt (by simpa)
  obtain ⟨_, ⟨a, rfl⟩, hx, ha⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.mp h'
  refine ⟨a, hx, fun y hy ↦ ?_⟩
  simpa using ha (a := p y) hy

lemma exists_pow_mem {I : Ideal A} {a : A}
    (h : ∀ x ∈ basic p a, ∃ b ∈ I, x ∈ basic p b) :
    ∃ n : ℕ, a ^ n ∈ I := by
  rw [← Ideal.mem_radical_iff, Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro J ⟨hle, hj⟩
  by_contra hnot
  let q : PrimeSpectrum A := ⟨J, hj⟩
  simp only [mem_basic] at h
  specialize h (p.symm q)
  rw [p.apply_symm_apply] at h
  obtain ⟨_, hb, hq⟩ := h hnot
  exact hq (hle hb)

end

/-- Binary-cover local-to-global principle on basic opens. The
property should pass to smaller basic opens. It may implicitly include,
say, containment in a larger open where the relevant datum lives. -/
lemma basic_binary (p : X ≃ₜ PrimeSpectrum A) (P : Opens X → Prop)
    {a : A} (empty : P ⊥)
    (mono : ∀ b c, basic p c ≤ basic p b → P (basic p b) → P (basic p c))
    (union : ∀ b c d, basic p b = basic p c ⊔ basic p d →
      P (basic p c) → P (basic p d) → P (basic p b))
    (loc : ∀ x ∈ basic p a, ∃ b, x ∈ basic p b ∧ P (basic p b)) :
    P (basic p a) := by
  have mul (b c : A) : P (basic p c) → P (basic p (b * c)) :=
    mono _ _ (by rw [basic_mul]; exact inf_le_right)
  have add (b c : A) (hb : P (basic p b)) (hc : P (basic p c)) :
      P (basic p (b + c)) := by
    refine union _ _ _ ?_ (mul (b + c) _ hb) (mul (b + c) _ hc)
    rw [basic_mul, basic_mul, ← inf_sup_left, eq_comm, inf_eq_left]
    intro x hx
    change x ∈ basic p b ∨ x ∈ basic p c
    rw [mem_basic] at hx
    simp only [mem_basic]
    by_cases h : b ∈ (p x).asIdeal
    · exact .inr (fun h' ↦ hx (Ideal.add_mem _ h h'))
    · exact .inl h
  let I : Ideal A :=
    { carrier := {b | P (basic p b)}
      zero_mem' := show P (basic p 0) from by rwa [basic_zero]
      add_mem' := fun hb hc ↦ add _ _ hb hc
      smul_mem' := fun _ _ ↦ mul _ _ }
  obtain ⟨n, h⟩ := exists_pow_mem (I := I) (a := a) p (fun x hx ↦ by
    obtain ⟨b, hx, hb⟩ := loc x hx
    exact ⟨b, hb, hx⟩)
  exact mono (a ^ n) a (basic_le_pow p a n) h

variable {F : X → Type*} [∀ x, AddCommGroup (F x)] [∀ x, Module A (F x)]
variable {D : Type*} [AddCommGroup D] [Module A D]

/-- A model on Spec A of the sheaf associated to D. -/
structure AffineModel (p : X ≃ₜ PrimeSpectrum A) (t : TopSheets F) [t.Additive]
    (i : ∀ x, D →ₗ[A] F x) : Prop where
  regAt_smul {x : X} {s : ∀ y, F y} (a : A) :
    t.RegAt x s → t.RegAt x (fun y ↦ a • s y)
  regAt (d : D) (x : X) : t.RegAt x (fun y ↦ i y d)
  loc (x : X) : IsLocalizedModule (p x).asIdeal.primeCompl (i x)

namespace AffineModel

variable {p : X ≃ₜ PrimeSpectrum A} {t : TopSheets F} [t.Additive]
variable {i : ∀ x, D →ₗ[A] F x} (h : AffineModel p t i)
variable {x : X} {a b : A} {s : ∀ y, F y}

include h

lemma smul_bijective (hx : x ∈ basic p a) : Bijective (fun m : F x ↦ a • m) :=
  (Module.End.isUnit_iff _).mp
    ((h.loc x).map_units ⟨a, (mem_basic ..).mp hx⟩)

lemma kill (d : D) (hz : ∀ x ∈ basic p a, i x d = 0) :
    ∃ n : ℕ, a ^ n • d = 0 := by
  let I := (⊥ : Submodule A D).colon {d}
  have H (x : X) (hx : x ∈ basic p a) : ∃ b ∈ I, x ∈ basic p b := by
    obtain ⟨b, hb⟩ := (h.loc x).exists_of_eq ((hz x hx).trans (map_zero (i x)).symm)
    rw [smul_zero] at hb
    exact ⟨b, Submodule.mem_colon_singleton.mpr hb, (mem_basic ..).mpr b.property⟩
  obtain ⟨n, hn⟩ := exists_pow_mem p H
  exact ⟨n, Submodule.mem_colon_singleton.mp hn⟩

lemma local_fraction (hs : t.RegAt x s) :
    ∃ (c : A) (d : D), x ∈ basic p c ∧ ∀ y ∈ basic p c, c • s y = i y d := by
  obtain ⟨⟨d, b⟩, e⟩ := (h.loc x).surj (s x)
  obtain ⟨a, hx, ha⟩ := exists_basic p ((h.regAt_smul b hs).eventuallyEq (h.regAt d x) e)
  refine ⟨a * b, a • d, (mem_basic_mul ..).mpr ⟨hx, (mem_basic ..).mpr b.property⟩,
    fun y hy ↦ ?_⟩
  rw [mul_smul, map_smul]
  exact congrArg (a • ·) (ha ((mem_basic_mul ..).mp hy).1)

lemma kill_section (hs : t.RegOn (basic p a) s)
    (hz : ∀ x ∈ basic p a, x ∈ basic p b → s x = 0) :
    ∃ n : ℕ, ∀ x ∈ basic p a, b ^ n • s x = 0 := by
  let P (V : Opens X) := ∃ n : ℕ, ∀ x ∈ V, b ^ n • s x = 0
  refine basic_binary p P ⟨0, fun _ hx ↦ hx.elim⟩ ?_ ?_ ?_
  · rintro _ _ hle ⟨n, hn⟩
    exact ⟨n, fun _ hx ↦ hn _ (hle hx)⟩
  · rintro _ _ _ e ⟨n, hn⟩ ⟨m, hm⟩
    rw [e]
    refine ⟨n + m, ?_⟩
    rintro x (hx | hx)
    · rw [add_comm, pow_add, mul_smul, hn x hx, smul_zero]
    · rw [pow_add, mul_smul, hm x hx, smul_zero]
  · intro x hx
    obtain ⟨c, d, hxc, e⟩ := h.local_fraction (hs hx)
    obtain ⟨n, hn⟩ := h.kill (a := a * c * b) d (fun y hy ↦ by
      obtain ⟨hy, hyb⟩ := (mem_basic_mul ..).mp hy
      obtain ⟨hya, hyc⟩ := (mem_basic_mul ..).mp hy
      rw [← e y hyc, hz y hya hyb, smul_zero])
    refine ⟨a * c, (mem_basic_mul ..).mpr ⟨hx, hxc⟩, n, fun y hy ↦ ?_⟩
    have hyc := ((mem_basic_mul ..).mp hy).2
    apply (h.smul_bijective hyc).1
    dsimp only
    rw [smul_comm, e y hyc, smul_zero]
    apply (h.smul_bijective (basic_le_pow p _ n hy)).1
    dsimp only
    rw [← mul_smul, ← mul_pow, ← map_smul, hn, map_zero, smul_zero]

lemma denominator (hs : t.RegOn (basic p a) s) :
    ∃ (n : ℕ) (d : D), ∀ x ∈ basic p a, a ^ n • s x = i x d := by
  let I : Ideal A :=
    { carrier := {b | ∃ d, ∀ x ∈ basic p a, b • s x = i x d}
      zero_mem' := ⟨0, fun _ _ ↦ by rw [zero_smul, map_zero]⟩
      add_mem' := by
        rintro _ _ ⟨d, hd⟩ ⟨e, he⟩
        exact ⟨d + e, fun x hx ↦ by rw [add_smul, hd x hx, he x hx, map_add]⟩
      smul_mem' := by
        rintro b _ ⟨d, hd⟩
        exact ⟨b • d, fun x hx ↦ by rw [smul_eq_mul, mul_smul, hd x hx, map_smul]⟩ }
  refine exists_pow_mem (I := I) p (fun x hx ↦ ?_)
  obtain ⟨c, d, hxc, e⟩ := h.local_fraction (hs hx)
  obtain ⟨n, hn⟩ := h.kill_section (s := fun y ↦ c • s y - i y d)
    (fun y hy ↦ (h.regAt_smul c (hs hy)).sub (h.regAt d y))
    (fun y _ hy ↦ sub_eq_zero.mpr (e y hy))
  refine ⟨c ^ (n + 1), ⟨c ^ n • d, fun y hy ↦ ?_⟩, basic_le_pow p c _ hxc⟩
  rw [pow_succ, mul_smul, map_smul, ← sub_eq_zero, ← smul_sub]
  exact hn y hy

lemma global_injective {c d : D} (e : ∀ x, i x c = i x d) : c = d := by
  obtain ⟨_, hd⟩ := h.kill (a := 1) (c - d) (fun x _ ↦ by rw [map_sub, e, sub_self])
  simpa [sub_eq_zero] using hd

lemma global_surjective (hs : t.RegOn Set.univ s) : ∃ d, ∀ x, i x d = s x := by
  obtain ⟨_, d, hd⟩ := h.denominator (a := 1) (by rwa [basic_one] : t.RegOn _ s)
  rw [basic_one] at hd
  exact ⟨d, fun x ↦ by simpa using (hd x trivial).symm⟩

lemma bijective_sec (g : D → t.Sec ⊤)
    (hg : ∀ d x hx, g d x hx = i x d) : Bijective g := by
  constructor
  · intro c d e
    exact h.global_injective (fun x ↦ by rw [← hg c x ⟨trivial⟩, e, hg])
  · intro s
    obtain ⟨d, hd⟩ := h.global_surjective s.regOn_extend
    refine ⟨d, ?_⟩
    ext x hx
    rw [hg, hd, s.extend_of_mem hx.down]

lemma regAt_of_smul (hx : x ∈ basic p a)
    (hs : t.RegAt x (fun y ↦ a • s y)) : t.RegAt x s := by
  obtain ⟨u, hu, e⟩ := t.exists_regAt (s x)
  refine hu.congr ?_
  filter_upwards [(basic p a).isOpen.mem_nhds hx,
    (h.regAt_smul a hu).eventuallyEq hs (congrArg (a • ·) e)]
    with y hy e' using (h.smul_bijective hy).1 e'

lemma divide {U : Opens X} (hle : U ≤ basic p a) (hs : t.RegOn U s) :
    ∃ r, t.RegOn U r ∧ ∀ x ∈ U, a • r x = s x := by
  choose! r hr using fun x hx ↦ (h.smul_bijective (hle hx)).2 (s x)
  refine ⟨r, fun x hx ↦ h.regAt_of_smul (hle hx) ((hs hx).congr ?_), hr⟩
  filter_upwards [U.isOpen.mem_nhds hx] with y hy using (hr y hy).symm

lemma extend (hs : t.RegOn (basic p (a * b)) s) :
    ∃ (n : ℕ) (r : ∀ x, F x), t.RegOn (basic p a) r ∧
      ∀ x ∈ basic p (a * b), b ^ n • s x = r x := by
  obtain ⟨n, d, hd⟩ := h.denominator hs
  obtain ⟨r, hr, e⟩ := h.divide (basic_le_pow p a n) (fun x _ ↦ h.regAt d x)
  refine ⟨n, r, hr, fun x hx ↦ ?_⟩
  have hx' := ((mem_basic_mul ..).mp hx).1
  apply (h.smul_bijective (basic_le_pow p a n hx')).1
  dsimp only
  rw [← mul_smul, ← mul_pow, hd x hx, e x hx']

/-- End of the degree-zero Mayer--Vietoris sequence for a binary cover. -/
lemma decompose {c : A} (e : basic p c = basic p a ⊔ basic p b)
    (hs : t.RegOn (basic p (a * b)) s) :
    ∃ u v, t.RegOn (basic p a) u ∧ t.RegOn (basic p b) v ∧
      ∀ x ∈ basic p (a * b), s x = u x + v x := by
  obtain ⟨m, r, hr, er⟩ := h.extend hs
  obtain ⟨n, w, hw, ew⟩ := h.extend (a := b) (b := a) (s := s) (by rwa [mul_comm])
  rw [mul_comm b] at ew
  obtain ⟨l, hl⟩ := exists_pow_mem (I := Ideal.span {b ^ m, a ^ n}) (a := c) p (fun x hx ↦ by
    rw [e] at hx
    rcases hx with hx | hx
    · exact ⟨_, Ideal.subset_span (by simp), basic_le_pow p a n hx⟩
    · exact ⟨_, Ideal.subset_span (by simp), basic_le_pow p b m hx⟩)
  obtain ⟨d, f, hdf⟩ := Ideal.mem_span_pair.mp hl
  have hle : basic p a ⊔ basic p b ≤ basic p (c ^ l) := e.ge.trans (basic_le_pow p c l)
  obtain ⟨u, hu, eu⟩ := h.divide (sup_le_iff.mp hle).1
    (fun _ hx ↦ h.regAt_smul d (hr hx))
  obtain ⟨v, hv, ev⟩ := h.divide (sup_le_iff.mp hle).2
    (fun _ hx ↦ h.regAt_smul f (hw hx))
  refine ⟨u, v, hu, hv, fun x hx ↦ ?_⟩
  obtain ⟨hxa, hxb⟩ := (mem_basic_mul ..).mp hx
  apply (h.smul_bijective ((sup_le_iff.mp hle).1 hxa)).1
  dsimp only
  rw [smul_add, eu x hxa, ev x hxb, ← hdf, add_smul, mul_smul, mul_smul, er x hx, ew x hx]

end AffineModel
end QC

/-! ## Models of sheaves on ringed spaces -/

universe u v w
variable {X : Type} [TopologicalSpace X]
variable {R : RingSh.{0,u} (TopSite X)}
variable {A D : Type*} [CommRing A] [AddCommGroup D] [Module A D]

namespace ModSh

/-- A module `D` "models" a sheaf `M` over `U` if the stalks are obtained
by scalar extension along the maps `A → R x`, compatibly with the
given map from `D` into sections. No affineness assumption here.
This is convenient also when `A` is the coefficient ring of an affine chart,
but syntactically distinct from `R.Sec U`. -/
structure Models (M : ModSh R) (U : Opens X) (σ : A →+* R.Sec U)
    (f : D →ₛₗ[σ] M.Sec U) : Prop where
  bc (x : X) (hx : (TopSite X).ptOver U x) :
    IsBC ((R.germ U x hx).comp σ) (fun d ↦ f d x hx)

/-- The special case where `D` consists exactly of sections. -/
def SecModels (M : ModSh R) (U : Opens X) : Prop :=
  M.Models U (RingHom.id _) LinearMap.id

variable {M N : ModSh R} {U : Opens X} {x : X} {ι κ : Type*}

lemma secModels_iff :
    M.SecModels U ↔ ∀ y hy, IsBC (R.germ U y hy) (M.germ U y hy) :=
  ⟨fun h ↦ h.bc, fun h ↦ ⟨h⟩⟩

lemma SecModels.isBC_germ (h : M.SecModels U) (x : X) (hx) :
    IsBC (R.germ U x hx) (M.germ U x hx) := h.bc x hx

lemma FreeOn.secModels (h : M.FreeOn U ι) (hU : IsCompact (U : Set X) ∨ Finite ι) :
    M.SecModels U :=
  secModels_iff.mpr fun _ hx ↦ h.isBC_germ hU hx

namespace Models

open OAI.NumberTheory.Transcendence.QC

variable {σ : A →+* R.Sec U} {f : D →ₛₗ[σ] M.Sec U}
variable (h : M.Models U σ f)
include h

lemma secModels (hbc : IsBC σ f) : M.SecModels U :=
  secModels_iff.mpr fun _ hx ↦ hbc.of_comp _ (h.bc _ hx)

lemma freeOn (b : Module.Basis ι A D) : M.FreeOn U ι := by
  refine freeOn_iff_basis.mpr ⟨_, fun j ↦ (f (b j)).regOn_extend, fun x hx ↦ ?_⟩
  exact ⟨(h.bc x ⟨hx⟩).basis b, fun j ↦ by
    rw [IsBC.basis_apply, Sheets.Hom.extend_of_mem _ hx]⟩

lemma genOn {s : ι → D} (hs : Submodule.span A (Set.range s) = ⊤) : M.GenOn U ι := by
  refine genOn_iff_span.mpr ⟨_, fun j ↦ (f (s j)).regOn_extend, fun x hx ↦ ?_⟩
  simp_rw [Sheets.Hom.extend_of_mem _ hx]
  exact (h.bc x ⟨hx⟩).span s hs

lemma generatedOn : M.GeneratedOn U :=
  (h.genOn (s := id) (by simp)).generatedOn

lemma presOn (g : (ι →₀ A) →ₗ[A] D) (r : (κ →₀ A) →ₗ[A] (ι →₀ A))
    (hg : Surjective g) (he : Exact r g) :
    M.PresOn U ι κ := by
  let j (v : ι →₀ A) := R.freeSec ι U (Finsupp.mapRange σ (map_zero _) v)
  have hj (x : X) (hx : x ∈ U) :
      (fun v ↦ (j v).extend x) =
        Finsupp.mapRange ((R.germ U x ⟨hx⟩).comp σ) (map_zero _) := by
    funext v
    rw [(j v).extend_of_mem hx]
    unfold j
    rw [RingSh.freeSec_apply]
    ext; rfl
  have hf (x : X) (hx : x ∈ U) :
      IsBC ((R.germ U x ⟨hx⟩).comp σ) (fun d ↦ (f d).extend x) :=
    (h.bc x ⟨hx⟩).congr rfl fun d ↦ ((f d).extend_of_mem hx).symm
  refine ⟨fun x ↦ mapFree (R x) (fun d ↦ (f d).extend x) g,
    fun x ↦ mapFree (R x) (fun v ↦ (j v).extend x) r,
    homRegOn_linearCombination (fun _ ↦ (f _).regOn_extend),
    homRegOn_linearCombination (fun _ ↦ (j _).regOn_extend),
    fun x hx ↦ mapFree_surjective (hf x hx) hg, fun x hx ↦ ?_⟩
  dsimp only
  rw [hj x hx]
  exact exact_mapFree (hf x hx) hg he

lemma qcAt (hx : x ∈ U) : M.QCAt x := by
  let g : (D →₀ A) →ₗ[A] D := Finsupp.linearCombination A id
  let s : LinearMap.ker g → (D →₀ A) := Subtype.val
  have he : Exact (Finsupp.linearCombination A s) g := by
    rw [LinearMap.exact_iff, Finsupp.range_linearCombination]
    dsimp only [s]
    rw [Subtype.range_coe, Submodule.span_eq]
  exact PresAt.qcAt ⟨_, U.isOpen.mem_nhds hx, h.presOn _ _
    (Finsupp.linearCombination_id_surjective A D) he⟩

lemma finite_genOn [Module.Finite A D] : ∃ n, M.GenOn U (Fin n) := by
  obtain ⟨n, _, hs⟩ := Module.Finite.exists_fin (R := A) (M := D)
  exact ⟨n, h.genOn hs⟩

lemma ftAt [Module.Finite A D] (hx : x ∈ U) : M.FTAt x := by
  obtain ⟨n, hn⟩ := h.finite_genOn
  exact ⟨Fin n, inferInstance, _, U.isOpen.mem_nhds hx, hn⟩

lemma finite_presOn [Module.FinitePresentation A D] :
    ∃ m n, M.PresOn U (Fin m) (Fin n) := by
  obtain ⟨m, s, hs⟩ := Module.Finite.exists_fin (R := A) (M := D)
  let g := Finsupp.linearCombination A s
  have hg : Surjective g :=
    (span_range_eq_top_iff_surjective_finsuppLinearCombination _).mp hs
  obtain ⟨n, r, hr⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (Module.FinitePresentation.fg_ker g hg)
  refine ⟨m, n, h.presOn g (Finsupp.linearCombination A r) hg ?_⟩
  rw [LinearMap.exact_iff, Finsupp.range_linearCombination, hr]

lemma fpAt [Module.FinitePresentation A D] (hx : x ∈ U) : M.FPAt x := by
  obtain ⟨m, n, hp⟩ := h.finite_presOn
  exact ⟨Fin m, Fin n, inferInstance, inferInstance, _, U.isOpen.mem_nhds hx, hp⟩

end Models

/-- A cokernel of a morphism on section-modeled sheaves is modeled by the
cokernel on sections (even without acyclicity, though then the resulting
module might not be the module of all sections). -/
lemma models_coker {P : ModSh R} (hM : M.SecModels U) (hN : N.SecModels U)
    {f : ∀ x, M x →ₗ[R x] N x} {g : ∀ x, N x →ₗ[R x] P x}
    (hf : M.HomRegOn N U f) (hg : N.HomRegOn P U g)
    (he : ∀ x ∈ U, Exact (f x) (g x)) (hs : ∀ x ∈ U, Surjective (g x)) :
    ∃ q : (N.Sec U ⧸ LinearMap.range hf.sec) →ₗ[R.Sec U] P.Sec U,
      P.Models U (RingHom.id _) q ∧ ∀ s, q (Submodule.Quotient.mk s) = hg.sec s := by
  have hzero : LinearMap.range hf.sec ≤ LinearMap.ker hg.sec := by
    rintro _ ⟨t, rfl⟩
    rw [LinearMap.mem_ker]
    ext x hx
    exact (he x hx.down).apply_apply_eq_zero _
  let q := (LinearMap.range hf.sec).liftQ hg.sec hzero
  refine ⟨q, ⟨fun x hx ↦ ?_⟩, fun _ ↦ rfl⟩
  exact IsBC.of_right_exact hf.sec (LinearMap.range hf.sec).mkQ (f x) (g x)
    (M.germ U x hx) (N.germ U x hx) ((P.germ U x hx).comp q) (fun _ ↦ rfl) (fun _ ↦ rfl)
    hf.sec.exact_map_mkQ_range (Submodule.mkQ_surjective _) (he x hx.down) (hs x hx.down)
    (hM.bc x hx) (hN.bc x hx)

lemma PresOn.exists_models {I : Type v} (h : M.PresOn U I κ)
    (hU : IsCompact (U : Set X) ∨ Finite I ∧ Finite κ) :
    ∃ (E : Type (max u v)) (_ : AddCommGroup E) (_ : Module (R.Sec U) E)
      (q : E →ₗ[R.Sec U] M.Sec U),
      M.Models U (RingHom.id _) q := by
  obtain ⟨g, f, hg, hf, hs, he⟩ := h
  obtain ⟨q, hq, _⟩ := models_coker
    ((R.freeOn_free κ U).secModels (hU.imp_right And.right))
    ((R.freeOn_free I U).secModels (hU.imp_right And.left)) hf hg he hs
  exact ⟨_, _, _, q, hq⟩

end ModSh


/-! ## Affine opens of a ringed space -/

namespace RingSh

/-- Data exhibiting an open as the spectrum of its ring of sections. -/
structure AffineData (R : RingSh (TopSite X)) (U : Opens X) where
  toSpec : U ≃ₜ PrimeSpectrum (R.Sec U)
  loc (x : U) :
    letI := (R.germ U x ⟨x.property⟩).toAlgebra
    IsLocalization.AtPrime (R x) (toSpec x).asIdeal

namespace AffineData

variable {U : Opens X} (w : R.AffineData U)
include w

lemma compact : IsCompact (U : Set X) :=
  isCompact_iff_compactSpace.mpr (Homeomorph.compactSpace w.toSpec.symm)

lemma mem_basic_iff (x : U) (a : R.Sec U) :
    x ∈ QC.basic w.toSpec a ↔ IsUnit (a x ⟨x.property⟩) := by
  let := (R.germ U x ⟨x.property⟩).toAlgebra
  have : IsLocalization.AtPrime (R x) (w.toSpec x).asIdeal := w.loc x
  exact (QC.mem_basic ..).trans
    (IsLocalization.AtPrime.isUnit_to_map_iff (R x) (w.toSpec x).asIdeal a).symm

lemma germ_flat (x : X) (hx) : (R.germ U x hx).Flat := by
  let := (R.germ U x hx).toAlgebra
  have : IsLocalization.AtPrime (R x) (w.toSpec ⟨x, hx.down⟩).asIdeal := w.loc ⟨x, hx.down⟩
  exact IsLocalization.flat (R x) (w.toSpec ⟨x, hx.down⟩).asIdeal.primeCompl

end AffineData
end RingSh

namespace ModSh

variable {U : Opens X}

/-- Local scalar instance on stalks over a single open. -/
abbrev germModule (M : ModSh R) (U : Opens X) (x : U) : Module (R.Sec U) (M x) :=
  Module.compHom _ (R.germ U x ⟨x.property⟩)

variable {E : Type*} [AddCommGroup E] [Module (R.Sec U) E]
variable {M : ModSh R}

/-- Germ cast as a linear map using the local scalar instance. -/
def germLinear (M : ModSh R) (U : Opens X) (x : U) :
    letI := M.germModule U x
    M.Sec U →ₗ[R.Sec U] M x :=
  letI := M.germModule U x
  { toFun := fun s ↦ s x ⟨x.property⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

lemma isBC_germ_iff (w : R.AffineData U) (x : U) :
    letI := M.germModule U x
    ∀ f : E →ₗ[R.Sec U] M x,
      IsBC (R.germ U x ⟨x.property⟩) f ↔
      IsLocalizedModule (w.toSpec x).asIdeal.primeCompl f := by
  let := M.germModule U x
  let := (R.germ U x ⟨x.property⟩).toAlgebra
  have : IsScalarTower (R.Sec U) (R x) (M x) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsLocalization.AtPrime (R x) (w.toSpec x).asIdeal := w.loc x
  exact fun f ↦ (IsBC.iff_isBaseChange f).trans
    (isLocalizedModule_iff_isBaseChange _ (R x) f).symm

variable {f : E →ₗ[R.Sec U] M.Sec U}

lemma Models.affineModel (h : M.Models U (RingHom.id _) f) (w : R.AffineData U) :
    letI := M.germModule U
    OAI.NumberTheory.Transcendence.QC.AffineModel w.toSpec (M.sheets.onSet U)
      (fun x ↦ (M.germLinear U x).comp f) := by
  let := M.germModule U
  refine ⟨?_, fun d ↦ (Sheets.good_iff_global_onSet.mp (f d).good).regAt, fun x ↦
    (isBC_germ_iff w x _).mp (h.bc x ⟨x.property⟩)⟩
  intro x s a hs
  exact ((TopSite.subtype U).pull_map₂
    (Sheets.HasSMul.smul (a := R.sheets) (b := M.sheets))).regAt
    ((Sheets.good_iff_global_onSet.mp a.good).regAt x) hs

lemma Models.bijective (h : M.Models U (RingHom.id _) f) (w : R.AffineData U) :
    Bijective f := by
  let := M.germModule U
  constructor
  · intro c d e
    exact (h.affineModel w).global_injective fun x ↦
      congrArg (fun s : M.Sec U ↦ s x ⟨x.property⟩) e
  · intro s
    obtain ⟨d, hd⟩ := (h.affineModel w).global_surjective
      ((Sheets.good_iff_global_onSet.mp s.good).regOn Set.univ)
    refine ⟨d, ?_⟩
    ext x hx
    exact hd ⟨x, hx.down⟩

lemma PresOn.secModels {I J : Type*} (h : M.PresOn U I J) (w : R.AffineData U) :
    M.SecModels U := by
  obtain ⟨_, _, _, g, hg⟩ := h.exists_models (.inl w.compact)
  exact hg.secModels (IsBC.of_bijective g surjective_id (hg.bijective w))

lemma SecModels.extends_on (h : M.SecModels U) (w : R.AffineData U)
    {a : R.Raw} (ha : R.RegOn U a) :
    M.Extends U a := by
  let := M.germModule U
  have H := h.affineModel w
  constructor
  · intro s hs hz
    obtain ⟨n, hn⟩ := H.kill (a := ha.sec) hs.sec
      (fun x hx ↦ hz x x.property ((w.mem_basic_iff ..).mp hx))
    refine ⟨n, fun x hx ↦ ?_⟩
    have hp : (ha.sec ^ n) x ⟨hx⟩ = a x ^ n := map_pow (R.germ U x ⟨hx⟩) _ _
    rw [← hp]
    exact congrArg (fun t : M.Sec U ↦ t x ⟨hx⟩) hn
  · intro s hs
    have hs' : (M.sheets.onSet U).RegOn (OAI.NumberTheory.Transcendence.QC.basic w.toSpec ha.sec)
        (fun x ↦ s x) :=
      fun x hx ↦ (hs ⟨x.property, (w.mem_basic_iff ..).mp hx⟩).pull
        (x := x) (s := s) (TopSite.val (U : Set X))
    obtain ⟨n, r, hr⟩ := H.denominator hs'
    refine ⟨n, _, r.regOn_extend, fun x hx hx' ↦ ?_⟩
    have hp : (ha.sec ^ n) x ⟨hx⟩ = a x ^ n := map_pow (R.germ U x ⟨hx⟩) _ _
    rw [r.extend_of_mem hx, ← hp]
    exact (hr ⟨x, hx⟩ ((w.mem_basic_iff ..).mpr hx')).symm

end ModSh

namespace RingSh.AffineData

variable {U : Opens X} (w : R.AffineData U)

lemma isUnit_iff (x : U) (a : R.Sec U) :
    IsUnit (a x ⟨x.property⟩) ↔ a ∈ (w.toSpec x).asIdeal.primeCompl :=
  (w.mem_basic_iff x a).symm.trans (QC.mem_basic ..)

include w

lemma exists_regular {x : X} (hx : x ∈ U) {P : X → Prop}
    (h : ∀ᶠ y in 𝓝 x, P y) :
    ∃ a, R.RegOn U a ∧ IsUnit (a x) ∧ ∀ y ∈ U, IsUnit (a y) → P y := by
  have h' : ∀ᶠ (y : U) in 𝓝 (⟨x, hx⟩ : U), P y :=
    continuous_subtype_val.continuousAt.eventually h
  obtain ⟨a, ha, e⟩ := QC.exists_basic w.toSpec h'
  refine ⟨_, a.regOn_extend, ?_, fun y hy hya ↦ ?_⟩
  · rw [a.extend_of_mem hx]
    exact (w.mem_basic_iff ⟨x, hx⟩ a).mp ha
  · rw [a.extend_of_mem hy] at hya
    exact e ((w.mem_basic_iff ⟨y, hy⟩ a).mpr hya)

end RingSh.AffineData

namespace ModSh

variable {M : ModSh R} {U : Opens X} (w : R.AffineData U)

lemma secModels_iff_loc :
    M.SecModels U ↔ ∀ x : U,
      letI := M.germModule U x
      IsLocalizedModule (w.toSpec x).asIdeal.primeCompl (M.germLinear U x) := by
  let := M.germModule U
  exact ⟨fun h x ↦ (isBC_germ_iff w x _).mp (h.bc _ _),
    fun h ↦ ⟨fun x hx ↦ (isBC_germ_iff w ⟨x, hx.down⟩ (M.germLinear U _)).mpr (h _)⟩⟩

include w

lemma secModels_iff_extends :
    M.SecModels U ↔ ∀ a, R.RegOn U a → M.Extends U a := by
  refine ⟨fun h _ ↦ h.extends_on w, fun he ↦ (secModels_iff_loc w).mpr fun x ↦ ?_⟩
  let := M.germModule U x
  refine ⟨fun a ↦ (Module.End.isUnit_iff _).mpr
    (((w.isUnit_iff x _).mpr a.property).smul_bijective), ?_, ?_⟩
  · intro m
    obtain ⟨s, hs, rfl⟩ := M.exists_regAt m
    obtain ⟨a, ha, hax, hreg⟩ := w.exists_regular x.property hs.eventually
    obtain ⟨n, r, hr, e⟩ := (he a ha).extend (fun y hy ↦ hreg y hy.1 hy.2)
    exact ⟨⟨hr.sec, ⟨(ha.pow n).sec, (w.isUnit_iff x _).mp (hax.pow n)⟩⟩,
      (e x x.property hax).symm⟩
  · intro s t e
    have est : s.extend x = t.extend x := by
      rw [s.extend_of_mem x.property, t.extend_of_mem x.property]
      exact e
    obtain ⟨a, ha, hax, heq⟩ := w.exists_regular x.property
      ((s.regOn_extend x.property).eventuallyEq (t.regOn_extend x.property) est)
    obtain ⟨n, hn⟩ := (he a ha).kill (s.regOn_extend.sub t.regOn_extend)
      fun y hy hu ↦ sub_eq_zero.mpr (heq y hy hu)
    refine ⟨⟨(ha.pow n).sec, (w.isUnit_iff x _).mp (hax.pow n)⟩, ?_⟩
    ext y hy
    have e' : (a y) ^ n • (s.extend y - t.extend y) = 0 := hn y hy.down
    rw [smul_sub, s.extend_of_mem hy.down, t.extend_of_mem hy.down] at e'
    exact sub_eq_zero.mp e'

end ModSh
end OAI.NumberTheory.Transcendence
