module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIInput
public import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSSliceSpec

/-!
# Coordinates on period domain; Hermitian model

Start from a form B which, composed with the Weil operator of our pure
system, is positive definite. Construct a Hermitian form giving
Hodge flag positivity in VHS sense. We give a trick that doesn't need
the symmetry/skew-symmetry assumption, nor full compatibility with
Hodge decomposition.

Also:
* Applying finiteness from thm:H to extract a subsequence of commonly
  marked systems with the same marked lattice, up to integral isometries.
* Applying the VHS slice theorem and pigeonhole to extract a repeated
  marked class. `MarkedFamily.duplicate` tracks the relation
  through which the repetition happens.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexConjugate ComplexOrder

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI
open Groups VHS

variable {n : Type} [DecidableEq n] [Fintype n]

abbrev zmat : GL n ℤ →* GL n ℂ := GeneralLinearGroup.map (algebraMap ℤ ℂ)

lemma zmat_injective : Function.Injective (zmat (n := n)) := by
  intro a b h
  ext i j
  exact (FaithfulSMul.algebraMap_injective ℤ ℂ)
    (congrArg (fun g : GL n ℂ => g.val i j) h)

lemma zmat_conjTranspose (a : GL n ℤ) : (zmat a).valᴴ = (zmat a).valᵀ := by
  ext i j
  change conj (↑(a.val j i)) = (↑(a.val j i) : ℂ)
  simp

def zlin (a : GL n ℤ) : (n → ℂ) ≃ₗ[ℂ] (n → ℂ) :=
  (GeneralLinearGroup.toLin (zmat a)).toLinearEquiv

lemma zlin_apply (a : GL n ℤ) (x) : zlin a x = (zmat a).val *ᵥ x := rfl

lemma zlin_injective : Function.Injective (zlin (n := n)) := by
  intro a b h
  apply zmat_injective
  rw [Units.ext_iff, ext_iff_mulVec]
  exact fun x => LinearEquiv.congr_fun h x

lemma zlin_inv (a : GL n ℤ) : zlin a⁻¹ = (zlin a).symm := by
  ext x : 1
  rw [LinearEquiv.eq_symm_apply, zlin_apply, zlin_apply, map_inv,
    mulVec_mulVec, Units.mul_inv, one_mulVec]

namespace Coordinates

def lattice : Set (n → ℂ) := Set.range fun x : n → ℤ => fun i => (algebraMap ℤ ℂ) (x i)

omit [DecidableEq n] [Fintype n] in
open Topology in
lemma closedEmb : IsClosedEmbedding (fun x : n → ℤ => fun i => (algebraMap ℤ ℂ) (x i)) :=
  .piMap (fun _ => Complex.isClosedEmbedding_intCast)

lemma span_lattice : Submodule.span ℂ (lattice (n := n)) = ⊤ := by
  apply top_unique
  rw [← (Pi.basisFun ℂ n).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨Pi.single i 1, funext fun j => by simp [Pi.single_apply]⟩

lemma zlin_maps (g : GL n ℤ) : Set.MapsTo (zlin g) lattice lattice := by
  rintro _ ⟨x,rfl⟩
  exact ⟨g.val *ᵥ x, funext ((algebraMap ℤ ℂ).map_mulVec _ _)⟩

lemma zlin_mem (g : GL n ℤ) (x) : zlin g x ∈ lattice ↔ x ∈ lattice :=
  ⟨fun h => by simpa [zlin_inv] using zlin_maps g⁻¹ h, fun h => zlin_maps g h⟩

variable (m : ℤ) (B : Matrix n n ℂ)

def pair (v w : n → ℂ) :=
  (Complex.I ^ m)⁻¹ * (star v ⬝ᵥ (B *ᵥ w))

/-- Hermitian part of scaled pairing (doubled). -/
def herm : (n → ℂ) →ₗ⋆[ℂ] (n → ℂ) →ₗ[ℂ] ℂ where
  toFun v := {
    toFun := fun w => pair m B v w + conj (pair m B w v)
    map_add' := by intros; simp [pair, mulVec_add, dotProduct_add, add_dotProduct]; ring
    map_smul' := by intros; simp [pair, mulVec_smul]; ring
  }
  map_add' := by
    intros; apply LinearMap.ext; intro
    simp [pair, mulVec_add, dotProduct_add, add_dotProduct]; ring
  map_smul' := by intros; apply LinearMap.ext; intro; simp [pair, mulVec_smul]; ring

omit [DecidableEq n] in
lemma herm_apply (v w : n → ℂ) :
    herm m B v w = pair m B v w + conj (pair m B w v) := rfl

/-- Any integral matrix preserving B preserves the Hermitian pairing. -/
lemma herm_zlin (g : GL n ℤ) (hg : (zmat g).valᵀ * B * (zmat g).val = B)
    (v w : n → ℂ) :
    herm m B (zlin g v) (zlin g w) = herm m B v w := by
  have e (u v : n → ℂ) : pair m B (zlin g u) (zlin g v) = pair m B u v := by
    rw [pair, zlin_apply, zlin_apply, star_mulVec, ← dotProduct_mulVec,
      zmat_conjTranspose, mulVec_mulVec, mulVec_mulVec, hg]
    rfl
  rw [herm_apply, herm_apply, e, e]

/-- Data for model. Obtained from one witness flag. -/
structure Regular : Prop where
  nonneg : 0 ≤ m
  nondeg : (herm m B).SeparatingRight

variable {m B}

def Regular.model (r : Regular m B) : Model (n → ℂ) where
  h := herm m B
  symm := ⟨by intro u v; simp [herm_apply, add_comm]⟩
  nondeg := r.nondeg
  Λ := lattice
  spans := span_lattice
  closed := closedEmb.isClosed_range
  discrete := closedEmb.isEmbedding.isDiscrete_range
  lo := 0
  hi := m
  le := r.nonneg

end Coordinates

/-- Integral isometry taking F to G. -/
structure Carries (B : Matrix n n ℂ) (g : GL n ℤ)
    (F G : Fil (n → ℂ)) : Prop where
  form : (zmat g).valᵀ * B * (zmat g).val = B
  fil (p : ℤ) (x) : (zmat g).val *ᵥ x ∈ G p ↔ x ∈ F p

lemma form_mul {R : Type} [CommRing R] {A B C : Matrix n n R}
    {g h : GL n R} (hg : g.valᵀ * B * g.val = A) (hh : h.valᵀ * C * h.val = B) :
    (h*g).valᵀ * C * (h*g).val = A := by
  simp only [Units.val_mul, transpose_mul, ← hg, ← hh, mul_assoc]

lemma form_inv {R : Type} [CommRing R] {A B : Matrix n n R}
    {g : GL n R} (hg : g.valᵀ * B * g.val = A) :
    (g⁻¹).valᵀ * A * (g⁻¹).val = B := by
  rw [← hg, ← mul_assoc, ← mul_assoc, ← transpose_mul, Units.mul_inv,
    transpose_one, one_mul, mul_assoc, Units.mul_inv, mul_one]

namespace Carries
open Coordinates

variable {F G H : Fil (n → ℂ)} {g h : GL n ℤ} {B : Matrix n n ℂ}

lemma trans (hg : Carries B g F G) (hh : Carries B h G H) : Carries B (h*g) F H where
  form := by rw [map_mul]; exact form_mul hg.form hh.form
  fil _ _ := by rw [map_mul, Units.val_mul, ← mulVec_mulVec, hh.fil, hg.fil]

lemma symm (hg : Carries B g F G) : Carries B g⁻¹ G F where
  form := by rw [map_inv]; exact form_inv hg.form
  fil _ _ := by rw [← hg.fil, map_inv, mulVec_mulVec, Units.mul_inv, one_mulVec]

variable {m : ℤ}

lemma orbit (hg : Carries B g F G) (r : Regular m B) :
    G ∈ r.model.orbit F :=
  ⟨zlin g, herm_zlin m B g hg.form, zlin_mem g, hg.fil⟩

lemma orbit_subset (hg : Carries B g F G) (r : Regular m B) :
    r.model.orbit G ⊆ r.model.orbit F := by
  obtain ⟨e,s,l,d⟩ := hg.orbit r
  rintro _ ⟨e',s',l',d'⟩
  exact ⟨e.trans e', fun _ _ => (s' _ _).trans (s _ _), fun _ => (l' _).trans (l _),
    fun _ _ => (d' _ _).trans (d _ _)⟩

lemma orbit_eq (hg : Carries B g F G) (r : Regular m B) :
    r.model.orbit F = r.model.orbit G :=
  (hg.symm.orbit_subset r).antisymm (hg.orbit_subset r)

lemma finite (sl : Slice.{0}) (r : Regular m B) (p : r.model.Positive F) :
    {g | Carries B g F G}.Finite := by
  refine ((sl.iso_finite _ _ G p).preimage (Set.injOn_of_injective zlin_injective)).subset ?_
  exact fun g hg => ⟨herm_zlin m B g hg.form, zlin_mem g, hg.fil⟩

end Carries

variable {K : IntermediateField ℚ ℂ} {I : Type*}

namespace Bounds

variable {X : RSys K I n} {h : HT → I} {m p : ℤ}

@[elab_as_elim]
lemma induction_F (d : Bounds X h m) {motive : (n → ℂ) → Prop} {v}
    (hv : v ∈ X.F h p)
    (piece : ∀ q, p ≤ q → ∀ v ∈ X.hodgePiece h (q, m-q), motive v)
    (zero : motive 0)
    (add : ∀ v w, motive v → motive w → motive (v+w)) : motive v := by
  refine Submodule.iSup_induction _ (motive := motive) hv ?_ zero add
  rintro ⟨q,r⟩ x hx
  refine Submodule.iSup_induction _ (motive := motive) hx ?_ zero add
  intro hq v hv
  by_cases he : m = q+r
  · exact piece q hq v (by rwa [show m-q=r by omega])
  · rw [d.weight.hodgePiece_eq_bot he, Submodule.mem_bot] at hv
    rwa [hv]

variable (X h m)

def parity : (n → ℂ) →ₗ[ℂ] (n → ℂ) :=
  Complex.I^m • (X.T (h weilParam)).val.mulVecLin

variable {X h m}

lemma parity_piece {v} (hv : v ∈ X.hodgePiece h (p, m-p)) :
    parity X h m v = (-1 : ℂ)^p • v := by
  change Complex.I^m • ((X.T _).val *ᵥ _) = _
  rw [RSys.mem_hodgePiece.mp hv, smul_smul, hodgeChar_apply]
  congr 1
  change Complex.I^m * (Complex.I^p * (-Complex.I)^(m-p)) = _
  rw [show Complex.I^m = Complex.I^p * Complex.I^(m-p) by
    rw [← zpow_add₀ Complex.I_ne_zero]; ring_nf,
    mul_mul_mul_comm, ← mul_zpow, ← mul_zpow, mul_neg,
    Complex.I_mul_I, neg_neg, _root_.one_zpow, mul_one]

lemma involutive (d : Bounds X h m) (v) : parity X h m (parity X h m v) = v := by
  have h0 : v ∈ X.F h 0 := d.top.ge trivial
  refine induction_F d h0 ?_ (by simp) (fun _ _ v w => by rw [map_add,map_add,v,w])
  intro q _ x hx
  rw [parity_piece hx, map_smul, parity_piece hx, smul_smul, ← mul_zpow]
  simp

lemma graded (d : Bounds X h m) {v} (hv : v ∈ X.F h p) :
    parity X h m v - (-1 : ℂ)^p • v ∈ X.F h (p+1) := by
  refine induction_F d hv ?_ (by simp) ?_
  · intro q hq x hx
    rw [parity_piece hx]
    rcases hq.eq_or_lt with e | e
    · subst q; simp
    · have w := X.anti_F h (show p+1 ≤ q by omega) (X.hodgePiece_le_F h (q, m-q) hx)
      exact sub_mem (Submodule.smul_mem _ _ w) (Submodule.smul_mem _ _ w)
  · intro v w a b
    rw [map_add, smul_add, add_sub_add_comm]
    exact add_mem a b

end Bounds

/-- Input conditions on system in a given marking. -/
structure Hodge (X : RSys K I n) (h : HT → I) (m : ℤ) (B : Matrix n n ℂ) : Prop
    extends Bounds X h m where
  definite : (B * (X.T (h weilParam)).val).PosDef

namespace Hodge

open Coordinates Bounds

variable {X : RSys K I n} {h : HT → I} {m : ℤ} {B : Matrix n n ℂ}

lemma pair_pos (d : Hodge X h m B) (v) (hv : v ≠ 0) :
    0 < pair m B v (parity X h m v) := by
  unfold pair parity
  rw [LinearMap.smul_apply, mulVec_smul, dotProduct_smul, smul_eq_mul,
    inv_mul_cancel_left₀ (zpow_ne_zero _ Complex.I_ne_zero),
    mulVecLin_apply, mulVec_mulVec]
  exact d.definite.dotProduct_mulVec_pos hv

lemma positive (d : Hodge X h m B) (v) (hv : v ≠ 0) :
    0 < herm m B (parity X h m v) v := by
  have ne : parity X h m v ≠ 0 := by
    intro e
    apply hv
    rw [← d.toBounds.involutive v, e, map_zero]
  have hp := d.pair_pos _ ne
  rw [d.toBounds.involutive v] at hp
  rw [herm_apply]
  exact add_pos hp ⟨(d.pair_pos _ hv).1, by simp [show (pair m B v _).im = 0 from
    (d.pair_pos _ hv).2.symm]⟩

lemma regular (d : Hodge X h m B) (lo : 0 ≤ m) : Regular m B where
  nonneg := lo
  nondeg v hv := by
    by_contra h
    exact (d.positive v h).ne' (hv _)

lemma flag (d : Hodge X h m B) (r : Regular m B) :
    r.model.Positive (X.F h) where
  anti := X.anti_F h
  top := d.top
  bot := d.bot
  pos p v hv ne orth := by
    have e : herm m B (parity X h m v - (-1 : ℂ)^p • v) v = 0 :=
      orth _ (d.toBounds.graded hv)
    rw [map_sub, map_smulₛₗ, map_zpow₀, map_neg, map_one, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, sub_eq_zero] at e
    have hp := d.positive v ne
    rw [e, show (-1 : ℂ)^p = (( (-1 : ℝ)^p : ℝ) : ℂ) by push_cast; rfl] at hp
    change 0 < (-1 : ℝ)^p * (herm m B v v).re
    simpa only [Complex.zero_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using hp.1

end Hodge

lemma carries_of_isHom {B : Matrix n n ℂ} {X Y : RSys K I n} {g : GL n ℤ}
    (φ : X.IsHom Y (zmat g).val) (b : (zmat g).valᵀ * B * (zmat g).val = B)
    (h : HT → I) :
    Carries B g (X.F h) (Y.F h) where
  form := b
  fil p x := by
    constructor
    · intro hx
      have e : ((zmat g)⁻¹).val *ᵥ ((zmat g).val *ᵥ x) ∈ X.F h p :=
        φ.inv.map_F_le h p ⟨_, hx, rfl⟩
      rwa [mulVec_mulVec, Units.inv_mul, one_mulVec] at e
    · exact fun hx => φ.map_F_le h p ⟨_, hx, rfl⟩

lemma commute_smul_form {g : GL n ℤ} {B : Matrix n n ℂ} {t : ℂ} (ht : t ≠ 0) :
    (zmat g).valᵀ * (t • B) * (zmat g).val = t • B ↔ (zmat g).valᵀ * B * (zmat g).val = B := by
  rw [Matrix.mul_smul, Matrix.smul_mul, (smul_right_injective _ ht).eq_iff]

abbrev cx (b : Matrix n n ℚ) : Matrix n n ℂ := b.map (algebraMap ℚ ℂ)
abbrev ofZ (b : Matrix n n ℤ) : Matrix n n ℂ := b.map (algebraMap ℤ ℂ)

/-! ## Extracting isometries from H finiteness -/

omit [DecidableEq n] in
private lemma denom (b : Matrix n n ℚ) :
    ∃ d : ℚ, 0 < d ∧ ∃ D : Matrix n n ℤ, ofZ D = d • cx b := by
  obtain ⟨e,h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun x : n × n => b x.1 x.2)
  have ne : (e.val : ℚ) ≠ 0 := by
    exact_mod_cast mem_nonZeroDivisors_iff_ne_zero.mp e.prop
  choose a ha using fun i j => h (i, j)
  refine ⟨(e.val : ℚ) * e.val, mul_self_pos.mpr ne, of (fun i j => e.val * a i j), ?_⟩
  ext i j
  simpa [ofZ, cx, Rat.smul_def, mul_assoc] using
    congrArg (fun t : ℚ => (e.val : ℂ) * (t : ℂ)) (ha i j)

private lemma scale {X : RSys K I n} {i t b}
    (h : X.IsPolarization i t b) {d : ℚ} (hd : 0 < d) :
    X.IsPolarization i t (d • b) where
  isHom := h.isHom.smul d
  posDef := by
    rw [Matrix.smul_mul, ← IsScalarTower.algebraMap_smul ℝ]
    exact h.posDef.smul (by simpa using hd)

open Filter in
lemma constant_subseq {α : Type*} [Finite α] (f : ℕ → α) :
    ∃ (a : α) (u : ℕ → ℕ), StrictMono u ∧ ∀ k, f (u k) = a := by
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber f
  exact ⟨a, extraction_of_frequently_atTop (by
    rw [← Nat.cofinite_eq_atTop, frequently_cofinite_iff_infinite]
    exact Set.infinite_coe_iff.mp ha)⟩

lemma common_target {X Z Y : Sys K n} {A B C : Matrix n n ℤ}
    (h : PolarizedIso (X, A) (Y, B)) (k : PolarizedIso (Z, C) (Y, B)) :
    PolarizedIso (X, A) (Z, C) := by
  obtain ⟨g, hg : X.IsHom Y (zmat _).val, he⟩ := h
  obtain ⟨q, hq : Z.IsHom Y (zmat _).val, eq⟩ := k
  refine ⟨q⁻¹*g, ?_, form_mul he (form_inv eq)⟩
  change X.IsHom Z (zmat _).val
  rw [map_mul, map_inv]
  exact hq.inv.comp hg

/-- From finiteness, extract a subsequence with integral isometries
matching all systems to the first. Here in the commonly-marked case,
where there is a fixed polarization matrix, not assumed integral. -/
lemma extraction
    {P : Pred K} (fin : FiniteRank P n)
    (b : Matrix n n ℚ) (X : ℕ → Sys K n) (m : ℤ) (t : Sys K Unit)
    (mem : ∀ k, WithZ P (X k))
    (wt : ∀ k, (X k).PureWeight RI.hod m)
    (pol : ∀ k, (X k).IsPolarization (.hod weilParam) t (cx b)) :
    ∃ (u : ℕ → ℕ), StrictMono u ∧ ∀ k, ∃ g : GL n ℤ,
      (X (u k)).IsHom (X (u 0)) (zmat g).val ∧
      (zmat g).valᵀ * cx b * (zmat g).val = cx b := by
  obtain ⟨d, hd, D, eD⟩ := denom b
  obtain ⟨S, -, hS⟩ := fin.polarized (fun _ => t) D.det.natAbs
  have hit (k) : ∃ y : S, PolarizedIso (X k, D) y.val := by
    have hop : (X k).IsPolarization (.hod weilParam) t (ofZ D) :=
      eD.symm ▸ scale (pol k) hd
    obtain ⟨y,hy,h⟩ := hS (X k,D) ⟨mem k, ⟨m,wt k,hop⟩, le_rfl⟩
    exact ⟨⟨y,hy⟩,h⟩
  choose f hf using hit
  obtain ⟨y,u,hm,c⟩ := constant_subseq f
  have hs (k) : PolarizedIso (X (u k),D) y.val := c k ▸ hf _

  refine ⟨u, hm, fun k => ?_⟩
  obtain ⟨g,hg,eg : g.valᵀ * D * g.val = D⟩ := common_target (hs k) (hs 0)
  refine ⟨g, hg, (commute_smul_form (show (algebraMap ℚ ℂ) d ≠ 0 by simpa using hd.ne')).mp ?_⟩
  rw [IsScalarTower.algebraMap_smul, ← eD]
  unfold ofZ
  change (g.val.map _)ᵀ * _ * (g.val.map _) = _
  rw [← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, eg]

/-! ## Pigeonhole in marked fibers -/

open Filter Topology Coordinates

/-- A marked family on U. `rel` may witness the provenance of a matching
matrix; we track it so that a derived composition still comes from the
required operations.

Here matrices in `rel i j` should be read right-to-left: flag of j
goes to flag of i. -/
structure MarkedFamily {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : Set E) (R : E → E → Prop) (W : E → Submodule ℂ E)
    {m : ℤ} {B : Matrix n n ℂ} (r : Regular m B)
    (J : E → Type*) (F : ∀ {x}, J x → Fil (n → ℂ))
    (rel : ∀ {x y}, J x → J y → GL n ℤ → Prop) : Prop where
  open_ : ParamOpen U
  equiv : Equivalence (fun x y : U => R x y)
  motions : Motions U R W
  positive {x} (hx : x ∈ U) (i : J x) : r.model.Positive (F i)
  match_ {x y} (hx : x ∈ U) (hy : y ∈ U) (h : R x y) (i : J x) (j : J y) :
    ∃ g : GL n ℤ, rel i j g ∧ Carries B g (F j) (F i)
  branch (x) (hx : x ∈ U) :
    ∃ f : E → Fil (n → ℂ), InvisibleLe f x (W x) ∧
      ∀ᶠ y in 𝓝 x, LineTest r.model f y ∧ y ∈ U ∧ ∃ i : J y, F i = f y

namespace MarkedFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {R : E → E → Prop} {W : E → Submodule ℂ E}
    {m : ℤ} {B : Matrix n n ℂ} {r : Regular m B}
    {J : E → Type*} {F : ∀ {x}, J x → Fil (n → ℂ)}
    {rel : ∀ {x y}, J x → J y → GL n ℤ → Prop}
    (h : MarkedFamily U R W r J F rel)
include h

lemma fiber {x} (hx : x ∈ U) : Nonempty (J x) := by
  obtain ⟨_, -, hv⟩ := h.branch x hx
  exact ⟨hv.self_of_nhds.2.2.choose⟩

variable [FiniteDimensional ℂ E]

lemma subseq (sl : Slice.{0}) (x : ℕ → E) (hx : ∀ k, x k ∈ U)
    (i : ∀ k, J (x k))
    (G : Fil (n → ℂ)) (g : ℕ → GL n ℤ) (hg : ∀ k, Carries B (g k) (F (i k)) G) :
    ∃ y ∈ U, ∃ (j : J y) (u : ℕ → ℕ), StrictMono u ∧
      ∃ a, ∀ k, rel (i (u k)) j ((g (u k))⁻¹ * a) := by
  classical
  let obs t := if ht : t ∈ U then r.model.orbit (F (h.fiber ht).some) else ∅
  have read {t} (ht : t ∈ U) (j : J t) : obs t = r.model.orbit (F j) := by
    dsimp only [obs]
    rw [dite_eq_left ht]
    obtain ⟨_, -, ha⟩ := h.match_ ht ht (h.equiv.refl ⟨t,ht⟩) j (h.fiber ht).some
    exact ha.orbit_eq _

  obtain ⟨S, sub, fin, cover⟩ := sl.finite_classes U R W h.open_ h.equiv h.motions r.model obs
    (fun t ht v hv e => by
      obtain ⟨jt⟩ := h.fiber ht
      obtain ⟨jv⟩ := h.fiber hv
      obtain ⟨a, -, ha⟩ := h.match_ ht hv e jt jv
      rw [read ht jt, read hv jv, ha.orbit_eq])
    (fun t ht => by
      obtain ⟨f, inv, near⟩ := h.branch t ht
      refine .inr ⟨f, ?_, inv⟩
      filter_upwards [near] with v hv
      obtain ⟨test, hv, j, e⟩ := hv
      exact ⟨test, by rw [read hv j, e]⟩) G
  have := fin.to_subtype
  choose y hy using fun k => show ∃ y : S, R (x k) y.val from by
    obtain ⟨y,hy,e⟩ := cover (x k) (hx k) (by rw [read (hx k) (i k)]; exact (hg k).orbit r)
    exact ⟨⟨y,hy⟩,e⟩
  obtain ⟨z,u,mu,eu⟩ := constant_subseq y
  have hz := sub z.property
  obtain ⟨j⟩ := h.fiber hz
  choose q hq cq using fun k => h.match_ (hx (u k)) hz (eu k ▸ hy _) (i (u k)) j
  have := (Carries.finite (G := G) sl r (h.positive hz j)).to_subtype
  obtain ⟨a,v,mv,ev⟩ := constant_subseq (fun k =>
    (⟨_, (cq k).trans (hg _)⟩ : {a | Carries B a (F j) G}))
  refine ⟨_, hz, j, u ∘ v, mu.comp mv, a.val, fun k => ?_⟩
  rw [← ev k]
  simpa using hq (v k)

lemma duplicate (sl : Slice.{0}) (x : ℕ → E) (hx : ∀ k, x k ∈ U)
    (i : ∀ k, J (x k))
    (G : Fil (n → ℂ)) (g : ℕ → GL n ℤ) (hg : ∀ k, Carries B (g k) (F (i k)) G)
    (comp : ∀ {s t v} {j : J s} {k : J t} {ℓ : J v} {a b},
      rel j ℓ a → rel k ℓ b → rel j k (a * b⁻¹)) :
    ∃ a b, a < b ∧ rel (i a) (i b) ((g a)⁻¹ * g b) := by
  obtain ⟨_, -, _, u, m, _, e⟩ := h.subseq sl x hx i G g hg
  refine ⟨_, _, m (Nat.zero_lt_one), ?_⟩
  simpa using comp (e 0) (e 1)

end MarkedFamily

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI
