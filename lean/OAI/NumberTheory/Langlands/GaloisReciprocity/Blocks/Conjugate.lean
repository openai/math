module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks.Profile
import OAI.NumberTheory.Langlands.FRep.ScalarBasic

/-! Complex conjugation on characters (lem:g-conjugation).
Statement `ConjugationSigns` at the end.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks

open ArithmeticGeometry.Langlands

open LAG

/-! Index ≤ 2 norm on characters. -/

namespace NormCharacter

variable {K D : Type} [Group K] [Group D] (q : K →* D) {c : D}

def two (hc : c * c = 1) : Subgroup D where
  carrier := {d | d = 1 ∨ d = c}
  one_mem' := Or.inl rfl
  mul_mem' := by rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp [hc]
  inv_mem' := by
    rintro _ (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_right hc)

def conjugate (a : K) (x : q.ker) : q.ker :=
  ⟨a * x * a⁻¹, by have hx : q x = 1 := x.property; simp [hx]⟩

/-- Inversion on characters provided characters of the overgroup are trivial
on the kernel. Specifically, extend η times its conjugate, using transfer:
the two cosets, represented by 1 and a (repeat when c = 1), are permuted,
giving a cocycle T valued in the kernel. -/
lemma inversion (hc : c * c = 1) [TopologicalSpace K] [IsTopologicalGroup K]
    (hq : IsClopen {x | q x = 1})
    (triv : ∀ χ : Zone q (two hc) →* ℂ, Continuous χ →
      ∀ y, q y.val = 1 → χ y = 1)
    (η : q.ker →* ℂ) (hη : Continuous η)
    {a : K} (ha : q a = c) (x : q.ker) : η x * η (conjugate q a x) = 1 := by
  classical
  let H := Zone q (two hc)
  let u (y : H) := if q y = 1 then false else true
  have cu : Continuous u := by
    refine Continuous.if ?_ continuous_const continuous_const
    have : IsClopen {y : H | q y = 1} := hq.preimage continuous_subtype_val
    simp [this.frontier_eq]
  have um (y z : H) : u (y * z) = (u y ^^ u z) := by
    rcases y.property with (hy | hy) <;> rcases z.property with (hz | hz) <;>
      simp [u, hy, hz, hc]
  let r (i : Bool) := if i then a else (1 : K)
  let T (i : Bool) (y : H) : q.ker :=
    ⟨r i * y * (r (i ^^ u y))⁻¹, by
      rcases y.property with (hy | hy)
      · simp [u, hy]
      · by_cases he : c = 1
        · simp [u, hy, he]
        · cases i <;> simp [u, r, hy, he, ha, hc]⟩
  have ct (i : Bool) : Continuous (T i) := by
    have : Continuous (fun j => r (i ^^ j)) := continuous_of_discreteTopology
    exact ((continuous_const.mul continuous_subtype_val).mul (this.comp cu).inv).subtype_mk _
  have one (i) : T i 1 = 1 := Subtype.ext (by simp [T, u])
  have tm (i) (y z : H) : T i (y * z) = T i y * T (i ^^ u y) z :=
    Subtype.ext (by simp [T, um, mul_assoc])
  let χ : H →* ℂ := {
    toFun y := η (T false y) * η (T true y)
    map_one' := by simp [one]
    map_mul' y z := by
      simp only [tm, map_mul]
      rw [mul_mul_mul_comm]
      congr 1
      cases u y
      · rfl
      · exact mul_comm _ _
  }
  have hx : q x = 1 := x.property
  let y : H := ⟨x, Or.inl hx⟩
  have t₀ : T false y = x := Subtype.ext (by simp [T, r, u, y, hx])
  have t₁ : T true y = conjugate q a x := Subtype.ext (by simp [T, r, u, y, hx, conjugate])
  rw [← t₁, ← t₀]
  exact triv χ ((hη.comp (ct _)).mul (hη.comp (ct _))) y hx

lemma square_eval {t : K} (y : q.ker) (hy : y.val = t ^ 2)
    (η : q.ker →* ℂ) (inv : ∀ x, η x * η (conjugate q t x) = 1)
    (a : K) (ha : q a = q t) : ∃ b : q.ker, b.val = a ^ 2 ∧ η b = η y := by
  let x : q.ker := ⟨a * t⁻¹, by simp [ha]⟩
  refine ⟨x * conjugate q t x * y, ?_, by rw [map_mul, map_mul, inv, one_mul]⟩
  simp [conjugate, x, hy, pow_two, mul_assoc]

end NormCharacter

open NormCharacter

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
variable [PeriodRings] {ι : QpBar p ≃+* ℂ}

/-- Geometric lines in the real case have even weight (and finite image for weight zero). -/
def RealLineParity : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (_ : F →+* ℝ) {p : ℕ} [Fact p.Prime]
    (X : FRep (QpBar p) (AbsGal F)), X.Geometric → X.Simple → X.dim = 1 →
    ∀ b : ℤ, X.arithWeight = b → 2 ∣ b ∧ (b = 0 → Small X)

namespace Canvas.Profile

variable {G K : Type} [Group G] [Coord ℂ G] [RegularGroup ℂ G] [Affine ℂ G]
variable [Group K] [TopologicalSpace K]
variable {c : Canvas F G K} {s : Set (FinPlace F)}

/-- All characters of the group of components in R (i.e. the whole preimage)
have finite image, if the corresponding field embeds in ℝ. Indeed lift
the character over that field. The lift can be taken in every weight in
a parity class, necessarily even. In weight zero it has finite image;
use Zariski density and restrict back to compact. -/
lemma finite_line (h : c.Profile ι s) (hp : RealLineParity)
    (hd : ZDense ℂ (Set.range c.r))
    {R : Subgroup (Pieces G)} {l} (e : c.FieldFor R l) (real : l.K →+* ℝ)
    (χ : c.KZone R →* ℂ) (hχ : Continuous χ) : Small (FRep.line χ) := by
  obtain ⟨b, hb⟩ := h.lift R l e _ (FRep.simple_line χ)
    ((FRep.isContinuous_line_iff _).mpr hχ)
  let s' := {v : FinPlace l.K | v.restrict l.emb.base ∈ s}
  have dim {Y b} (hy : (zone e).Packaging ι s' (FRep.line χ) b Y) :
      ((zone e).source ι Y).dim = 1 := by
    simpa [source] using hy.iso.dim.symm
  obtain ⟨n, rfl⟩ : 2 ∣ b := by
    obtain ⟨Y, hy⟩ := hb 0
    rw [mul_zero, add_zero] at hy
    exact (hp real _ hy.geom hy.simple (dim hy) _ hy.weight).1
  obtain ⟨Y, hy⟩ := hb (-n)
  have small : Small (Y.comp (zone e).r) :=
    Small.back ((hp real _ hy.geom hy.simple (dim hy) _ hy.weight).2 (by ring))
  have dense : ZDense ℂ (Set.range (zone e).r) := by
    refine range_zone hd R (fun g hg => ?_)
    have : g ∈ l.emb.range := by rw [e]; exact hg
    obtain ⟨x, rfl⟩ := this
    exact ⟨x, rfl⟩
  have small' : Small Y := by
    refine small.subset (Set.range_subset_iff.mpr (fun g => ?_))
    refine zClosure_minimal ?_ ((zClosed_finite small).preimage hy.alg.regular)
      (dense.mem_zClosure g)
    rintro _ ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  exact (small'.comp _).iso hy.iso

lemma trivial_line (h : c.Profile ι s)
    {R : Subgroup (Pieces G)} (χ : c.KZone R →* ℂ)
    (hχ : Continuous χ) (small : Small (FRep.line χ))
    (y : c.KZone R) (hy : piece (c.i y) = 1) : χ y = 1 := by
  have fin : (Set.range χ).Finite := by
    refine (small.image (fun f => f (1 : ℂ))).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, show χ x * 1 = χ x from mul_one _⟩
  have := fin.fintype
  let S := connectedComponent (1 : K)
  have : ConnectedSpace S := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let g (x : S) : c.KZone R :=
    ⟨x, show piece (c.i x) ∈ R by rw [(h.component _).mpr x.property]; exact R.one_mem⟩
  let f (x : S) : Set.range χ := ⟨χ (g x), _, rfl⟩
  have cf : Continuous f := (hχ.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  rw [← map_one χ]
  have he : f ⟨y, (h.component _).mp hy⟩ = f ⟨1, mem_connectedComponent⟩ :=
    (isPreconnected_range cf).subsingleton ⟨_, rfl⟩ ⟨_, rfl⟩
  exact congrArg Subtype.val he

end Canvas.Profile

open _root_.NumberField

variable {j : AlgClosure F →+* ℂ} {γ : AbsGal F}

omit [PeriodRings] in
lemma real_level (hg : ComplexEmbedding.IsConj j γ) (l : NFLevel F)
    (hr : γ ∈ l.emb.range) : Nonempty (l.K →+* ℝ) := by
  have : ComplexEmbedding.IsReal (j.comp (l.emb.emb l.emb.finite)) := by
    ext1 x
    change star (j _) = j _
    rw [← hg.eq, (l.emb.mem_range_iff _).mp hr x]
  exact ⟨this.embedding⟩

omit [NumberField F] [PeriodRings] in
lemma conj_sq (hg : ComplexEmbedding.IsConj j γ) : γ * γ = 1 :=
  AlgEquiv.ext (fun _ => ComplexEmbedding.isConj_apply_apply hg _)

namespace Canvas

variable {G K : Type} [Group G] [Coord ℂ G] [RegularGroup ℂ G]
variable [Group K] [TopologicalSpace K]
variable (c : Canvas F G K)

abbrev π : K →* Pieces G := piece.comp c.i

/-- Conjugation acts by inversion on characters; sign on squares.
`c.π.ker` is the connected component by `Profile.component`.
Homomorphisms to `ℂ` automatically land in the units. -/
def Signs (γ : AbsGal F) : Prop :=
  ∃ y : c.π.ker, c.i y = c.w (-1) ∧
  ∀ η : c.π.ker →* ℂ, Continuous η →
  ∀ a : K, c.π a = piece (c.r γ) →
    (∀ x, η x * η (NormCharacter.conjugate c.π a x) = 1) ∧
    (∃ b : c.π.ker, b.val = a ^ 2 ∧ η b = η y)

variable {c} [Affine ℂ G] [IsTopologicalGroup K]

lemma Profile.signs [TopologicalSpace G] [CompatibleTopology ℂ G] {s}
    (h : c.Profile ι s) (hp : RealLineParity)
    (hd : ZDense ℂ (Set.range c.r)) (hi : Continuous c.i)
    (hg : ComplexEmbedding.IsConj j γ)
    {t : K} (ht : c.π t = piece (c.r γ)) (sq : c.i (t ^ 2) = c.w (-1)) :
    c.Signs γ := by
  have hc : piece (c.r γ) * piece (c.r γ) = 1 := by
    rw [← map_mul, ← map_mul, conj_sq hg, map_one, map_one]
  let y : c.π.ker := ⟨t ^ 2, show c.π _ = 1 by rw [pow_two, map_mul, ht, hc]⟩
  refine ⟨y, sq, ?_⟩
  intro η hη a ha
  obtain ⟨l, e⟩ := h.field (two hc)
  obtain ⟨real⟩ := real_level hg l (by rw [e]; exact Or.inr rfl)
  have inv {x : K} := inversion (a := x) c.π hc ((piece_clopen {1}).preimage hi)
    (fun χ hχ => h.trivial_line χ hχ (h.finite_line hp hd e real χ hχ)) η hη
  exact ⟨inv ha, square_eval c.π y rfl η (inv ht) a (ha.trans ht.symm)⟩

omit [IsTopologicalGroup K] in
/-- Multiplying conjugation by w(i) gives an order-dividing-four element in
ker N, squaring to w(-1). Conjugate it into K; adjust the conjugator by
K so the component stays unchanged. -/
lemma Profile.lift_conj {s} (h : c.Profile ι s)
    (hw : ∀ z, c.N (c.w z) = z ^ 2)
    (hc : ∀ g : G, c.N g = 1 → g ^ 4 = 1 → ∃ x, IsConj g (c.i x))
    (hg : ComplexEmbedding.IsConj j γ) (hn : c.N (c.r γ) = -1) :
    ∃ t, c.π t = piece (c.r γ) ∧ c.i (t ^ 2) = c.w (-1) := by
  let z : ℂˣ := Units.mk0 _ Complex.I_ne_zero
  have hz : z ^ 2 = -1 := Units.ext (by simp [z, Complex.I_sq])
  let g := c.w z * c.r γ
  have hg₀ : c.N g = 1 := by simp [g, hw, hn, hz]
  have sq : g ^ 2 = c.w (-1) := by
    dsimp only [g]
    rw [(h.central _ _).mul_pow, ← map_pow, hz,
      ← map_pow, pow_two γ, conj_sq hg, map_one, mul_one]
  have hg₄ : g ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, sq, ← map_pow]; simp
  obtain ⟨x, hx⟩ := hc g hg₀ hg₄
  obtain ⟨a, ha⟩ := isConj_iff.mp hx
  obtain ⟨b, hb : piece (c.i b) = _⟩ := h.k_surj (piece a)⁻¹
  let t := b * x * b⁻¹
  let d := c.i b * a
  have hd : piece d = 1 := by simp [d, hb]
  have ht : c.i t = d * g * d⁻¹ := by
    simp [d, t, ← ha, mul_assoc]
  refine ⟨t, ?_, ?_⟩
  · change piece (c.i t) = _
    rw [ht]
    simp [hd, g, piece_w]
  · rw [map_pow, ht, conj_pow, sq, ← (h.central _ d).eq, mul_inv_cancel_right]

end Canvas

omit [PeriodRings] in
lemma conj_in_form {G : Type} [Group G] [Coord ℂ G] [TopologicalSpace G]
    {H : Subgroup G} {K : Subgroup H} (h : CompactForm K)
    (g : G) (hg : g ∈ H) (sq : g ^ 4 = 1) :
    ∃ x : K, IsConj g x.val.val := by
  let g' : H := ⟨g, hg⟩
  have : IsOfFinOrder g' := isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by decide, Subtype.ext sq⟩
  have hc : CompactElement g' :=
    ⟨_, Set.Finite.isCompact this.finite_zpowers, Subgroup.mem_zpowers g'⟩
  obtain ⟨x, hx⟩ := h.exists_isConj hc
  obtain ⟨a, ha⟩ := isConj_iff.mp hx
  exact ⟨x, isConj_iff.mpr ⟨a, congrArg Subtype.val ha⟩⟩

open WeightMonodromy.Joint
open scoped EndTopology

omit [PeriodRings] in
lemma cyclo_conj (hg : ComplexEmbedding.IsConj j γ) :
    cycloPow F p 1 γ = -1 := by
  suffices (cyclo F p γ).val = -1 by
    simp [cycloPow, cycloPowOver_apply, this]
  apply cyclo_unique
  intro n ζ h
  apply j.injective
  rw [hg.eq, map_pow, map_neg, map_one]
  have hz : (j ζ) ^ p ^ n = 1 := by rw [← map_pow, h, map_one]
  have hn : p ^ n ≠ 0 := NeZero.ne _
  have hs := Complex.norm_eq_one_of_pow_eq_one hz hn
  have dne : j ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hs]; exact one_ne_zero)
  refine mul_left_cancel₀ dne ?_
  rw [show star (j ζ) = starRingEnd ℂ (j ζ) from rfl,
    Complex.mul_conj', hs, Complex.ofReal_one, one_pow, ← pow_succ']
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [hm, ZMod.val_neg_one]
  exact (hm ▸ hz).symm

/-- Lemma g-conjugation (in setup `Spectra`; use as there with `JointNormalization`).
`ComplexEmbedding.IsConj` uses any prolongation to the algebraic closure. -/
def ConjugationSigns : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {I : Type} [Finite I] (ι : QpBar p ≃+* ℂ) (X : I → FRep (QpBar p) (AbsGal F)),
    (∀ i, (X i).Geometric) → (∀ i, (X i).Simple) →
    ∀ (hc : Centered (compared ι X) (weights X) none)
      (K : Subgroup (G1 (compared ι X) none)), MaximalCompact K →
    ∀ (j : AlgClosure F →+* ℂ) (γ : AbsGal F),
      ComplexEmbedding.IsConj j γ → (palette hc K).Signs γ

theorem conjugationSigns [CompactAPI]
    (h : Spectra) (hp : RealLineParity) : ConjugationSigns := by
  intro F _ _ p _ I _ ι X hg hs hc K hk j γ hγ
  have P := (h ι X hg hs hc K hk).profile
  have hn : ν (compared ι X) none (rep (compared ι X) γ) = -1 := by
    apply Units.ext
    rw [ν_rep, compared, withTate, FRep.tateLine, FRep.det_map, FRep.det_line]
    rw [cyclo_conj hγ, map_neg, map_one]
    rfl
  obtain ⟨t, ht, sq⟩ :=
    P.lift_conj hc.ν_cochar (conj_in_form (hc.form hk)) hγ hn
  exact P.signs hp (zDense _) (continuous_subtype_val.comp continuous_subtype_val) hγ ht sq

omit [PeriodRings] in
lemma exists_conj_rat :
    ∃ (j : AlgClosure ℚ →+* ℂ) (γ : AbsGal ℚ), ComplexEmbedding.IsConj j γ := by
  let j := (IsAlgClosed.lift : AlgClosure ℚ →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨γ, h⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq
    (k := ℚ) j (ComplexEmbedding.conjugate j) (Subsingleton.elim _ _)
  exact ⟨j, γ.symm, h.symm⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks
