module

import Mathlib.Data.Rat.Cast.Lemmas
public import OAI.NumberTheory.Transcendence.Groups.Group.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
import OAI.NumberTheory.Transcendence.Groups.Affine.Basic
import Mathlib.RingTheory.Localization.Integer
import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-!
# Separating cosets by integral semi-invariants

Part of the rounding argument for §A.4 of manuscript one.

For a closed subgroup G over ℚ of GL having a given "Tate" slot t
which transforms by a character, we want to separate its (left-action)
orbits on t ≠ 0 using **finitely many integral polynomials** in the raw
matrix entries, no inverse-determinant denominators. Their transformation
law must also be prescribed: all should have the same weight, i.e.
transform by the same power of this distinguished character. Such
polynomials will have the every-prime coefficient controls from integral
comparison. The resulting separator property is directly checkable on
complex points.

Our groups will satisfy a rational character law (by weight / Hodge theory).
Here we bridge from Chevalley + this character law to the separator property.
-/

@[expose] public section
noncomputable section

open Matrix

namespace OAI.NumberTheory.Transcendence.MumfordTate.Round

open Groups

abbrev Poly (n : Type) := MvPolynomial (n × n) ℤ

variable {n : Type} [DecidableEq n] [Fintype n]

/-- Evaluate at the matrix. -/
def ev {R : Type*} [CommRing R] (p : Poly n) (g : GL n R) : R :=
  MvPolynomial.aeval (fun i => g.val i.1 i.2) p

/-- The diagonal entry in the distinguished slot. -/
def tau {R : Type*} [CommRing R] (e : n) (g : GL n R) : R :=
  g.val e e

variable (G : Subgroup (GL n ℂ)) (e : n)

/-- The given slot transforms by a character. -/
def Tate : Prop :=
  ∀ g ∈ G, ∀ x, tau e (g * x) = tau e g * tau e x

/-- Rational regular characters match powers of the Tate character,
up to taking a (strictly positive) power. We ask for the function to be
given regularly even on the ambient GL. -/
def CharacterLaw (k : ℕ) : Prop :=
  ∀ c : GL n ℂ → ℂ, Regular c → EquivariantOver ℚ c →
    c 1 = 1 → (∀ g ∈ G, ∀ h ∈ G, c (g * h) = c g * c h) →
    ∃ s r : ℕ, ∀ g ∈ G, c g ^ (k+1) * tau e g ^ s = tau e g ^ r

def SemiInv (r : ℕ) (p : Poly n) : Prop :=
  ∀ g ∈ G, ∀ x, ev p (g * x) = tau e g ^ r * ev p x

def weightRatio (r : ℕ) (p : Poly n) (x : GL n ℂ) : ℂ :=
  ev p x / tau e x ^ r

/-- Does the list consist of semi-invariants of this weight separating
all orbits in the Tate open? -/
def Separates (r : ℕ) (l : List (Poly n)) : Prop :=
  (∀ p ∈ l, SemiInv G e r p) ∧
    ∀ x y, tau e x ≠ 0 → tau e y ≠ 0 →
      (∀ p ∈ l, weightRatio e r p x = weightRatio e r p y) →
      x * y⁻¹ ∈ G

section

variable {R S : Type*} [CommRing R] [CommRing S]

lemma map_ev (p : Poly n) (g : GL n R) (φ : R →+* S) :
    φ (ev p g) = ev p (GeneralLinearGroup.map φ g) := by
  unfold ev
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def,
    MvPolynomial.eval₂_comp_left, RingHom.ext_int (φ.comp _) (algebraMap ℤ S)]
  rfl

lemma ev_mul (p q : Poly n) (g : GL n R) : ev (p*q) g = ev p g * ev q g :=
  map_mul (MvPolynomial.aeval _) p q

lemma ev_pow (p : Poly n) (k : ℕ) (g : GL n R) : ev (p^k) g = ev p g ^ k :=
  map_pow (MvPolynomial.aeval _) p k

lemma ev_xt (g : GL n R) : ev (MvPolynomial.X (e,e)) g = tau e g := by
  simp [ev, tau]

@[simp] lemma tau_one : tau e (1 : GL n R) = 1 := by simp [tau]

lemma map_tau (g : GL n R) (φ : R →+* S) :
    φ (tau e g) = tau e (GeneralLinearGroup.map φ g) :=
  rfl

end

lemma regular_tau : Regular (tau (R := ℂ) e) :=
  (regular_id'.gl_row e).apply e

lemma regular_ev (p : Poly n) : Regular (ev (R := ℂ) p) :=
  (regular_pi fun i : n × n => (regular_id'.gl_row i.1).apply i.2).mv_aeval p

lemma twist_ev (p : Poly n) (x : GL n ℂ) (σ : GalC) :
    σ (ev p x) = ev p (twist σ x) :=
  map_ev p x σ.toRingHom

variable {G e}

lemma Tate.nonzero (ht : Tate G e) {g} (hg : g ∈ G) : tau e g ≠ 0 := by
  apply left_ne_zero_of_mul
  rw [← ht g hg g⁻¹, mul_inv_cancel, tau_one]
  exact one_ne_zero

lemma SemiInv.ratio_mul {r p} (hp : SemiInv G e r p) (ht : Tate G e)
    {g} (hg : g ∈ G) (x : GL n ℂ) :
    weightRatio e r p (g * x) = weightRatio e r p x := by
  rw [weightRatio, weightRatio, hp g hg, ht g hg, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (ht.nonzero hg))

lemma Separates.orbit_iff {r l} (h : Separates G e r l) (ht : Tate G e)
    (y : GL n ℂ) (hy : tau e y ≠ 0) (x : GL n ℂ) :
    x * y⁻¹ ∈ G ↔
      tau e x ≠ 0 ∧ ∀ p ∈ l, weightRatio e r p x = weightRatio e r p y := by
  refine ⟨fun hx => ?_, fun z => h.2 x y z.1 hy z.2⟩
  rw [← inv_mul_cancel_right x y]
  exact ⟨by rw [ht _ hx]; exact mul_ne_zero (ht.nonzero hx) hy,
    fun p hp => (h.1 p hp).ratio_mul ht hx y⟩

/-! ## Upgrade projective separation

Suppose a finite vector of polynomials represents a projective separator:
translation by the group scales the vector and the projective class separates
cosets. We upgrade to `Separates` using the character law.

A small set of monomials suffices: Xᵢ Xⱼ^k. Also multiply by a power of
the Tate entry, to make the weight nonnegative.
-/

def ProjectiveSeparator (G : Subgroup (GL n ℂ)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (p : ι → Poly n),
    (∀ x : GL n ℂ, ∃ i, ev (p i) x ≠ 0) ∧
    (∀ g ∈ G, ∃ c : ℂ, ∀ x i, ev (p i) (g * x) = c * ev (p i) x) ∧
    (∀ x y c, (∀ i, ev (p i) x = c * ev (p i) y) → x * y⁻¹ ∈ G)

private lemma projectivize {ι : Type} {u v : ι → ℂ} (hu : ∃ i, u i ≠ 0)
    {a b : ℂ} (ha : a ≠ 0) (k : ℕ)
    (h : ∀ i j, u i * u j ^ k * a = v i * v j ^ k * b) :
    ∃ c : ℂ, ∀ i, u i = c * v i := by
  obtain ⟨j, hj⟩ := hu
  refine ⟨v j ^ k * b / (u j ^ k * a), fun i => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero (pow_ne_zero _ hj) ha),
    ← mul_assoc, h i j]
  ac_rfl

lemma ProjectiveSeparator.exists_separators (H : ProjectiveSeparator G)
    (ht : Tate G e) {k : ℕ} (hchar : CharacterLaw G e k) :
    ∃ r l, Separates G e r l := by
  classical
  obtain ⟨ι, _, p, hne, hmul, hsep⟩ := H
  obtain ⟨j, hj⟩ := hne 1
  let c (g : GL n ℂ) := ev (p j) g * (ev (p j) (1 : GL n ℂ))⁻¹
  have creg : Regular c := (regular_ev _).mul regular_const
  have ceq : EquivariantOver ℚ c := by
    intro σ _ g
    change σ (_ * _⁻¹) = _
    rw [map_mul, map_inv₀, twist_ev, twist_ev]
    have : twist σ (1 : GL n ℂ) = 1 := map_one (GeneralLinearGroup.map _)
    rw [this]
  have c₁ : c 1 = 1 := mul_inv_cancel₀ hj
  have pmul : ∀ g ∈ G, ∀ x i, ev (p i) (g * x) = c g * ev (p i) x := by
    intro g hg
    obtain ⟨d,h⟩ := hmul g hg
    have : d = c g := by
      unfold c
      rw [← div_eq_mul_inv, eq_div_iff hj, ← h 1 j, mul_one]
    exact this ▸ h
  have cmul : ∀ g ∈ G, ∀ h ∈ G, c (g * h) = c g * c h := by
    intro g hg h _
    change ev (p j) _ * _ = _
    rw [pmul g hg, mul_assoc]
  obtain ⟨s,r,hk⟩ := hchar c creg ceq c₁ cmul
  let q (ij : ι × ι) := p ij.1 * p ij.2 ^ k * MvPolynomial.X (e,e) ^ s
  have qev (i j : ι) (x : GL n ℂ) :
      ev (q (i,j)) x = ev (p i) x * ev (p j) x ^ k * tau e x ^ s := by
    simp only [q, ev_mul, ev_pow, ev_xt]
  refine ⟨r, Finset.univ.toList.map q, ?_, ?_⟩
  · intro a ha
    obtain ⟨⟨i,j⟩, _, rfl⟩ := List.mem_map.mp ha
    intro g hg x
    rw [qev, qev, pmul g hg, pmul g hg, ht g hg, ← hk g hg, pow_succ,
      mul_pow, mul_pow (tau e g)]
    ac_rfl
  · intro x y hx _ he
    have hj' (i j : ι) :
        ev (p i) x * ev (p j) x ^ k * (tau e x ^ s / tau e x ^ r) =
        ev (p i) y * ev (p j) y ^ k * (tau e y ^ s / tau e y ^ r) := by
      rw [← mul_div_assoc, ← qev, ← mul_div_assoc, ← qev]
      exact he _ (List.mem_map.mpr ⟨(i,j), by simp, rfl⟩)
    obtain ⟨d,hd⟩ := projectivize (hne x) (div_ne_zero (pow_ne_zero _ hx)
      (pow_ne_zero _ hx)) k hj'
    exact hsep x y d hd

/-! ## Projective separation from Chevalley

Given a rational line cutting out G as its stabilizer, compute its
coordinates after transformation. The version here takes a line for
a direct sum of polynomial representations (with order-reversing
action, e.g., powers of the transpose). -/

private lemma scale_integers {ι : Type} [Finite ι] (v : ι → ℚ) :
    ∃ d : ℂ, d ≠ 0 ∧ ∃ w : ι → ℤ, ∀ i, (w i : ℂ) = d * v i := by
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ) v
  have h' (i) : ∃ z : ℤ, (z : ℂ) = (d.val : ℂ) * v i := by
    obtain ⟨z,e⟩ := h i
    refine ⟨z, ?_⟩
    simpa using congrArg (Rat.cast : ℚ → ℂ) e
  exact ⟨(d.val : ℂ), Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero d.property),
    Classical.skolem.mp h'⟩

lemma projectiveSeparator_of_line
    {ι : Type} [Fintype ι]
    {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (v : ∀ i, κ i → ℚ)
    (hne : v ≠ 0)
    (ρ : ∀ i, GL n ℂ → Matrix (κ i) (κ i) ℂ)
    (hone : ∀ i, ρ i 1 = 1)
    (hmul : ∀ i g h, ρ i (g * h) = ρ i h * ρ i g)
    (hpol : ∀ i j k, ∃ p : Poly n, ∀ g, ev p g = ρ i g j k)
    (hline : ∀ g, g ∈ G ↔ ∃ c : ℂ, ∀ i,
      ρ i g *ᵥ (Rat.cast ∘ v i) = c • (Rat.cast ∘ v i)) :
    ProjectiveSeparator G := by
  choose p hp using hpol
  obtain ⟨d, hd, w, hw⟩ := scale_integers (fun i : Σ i, κ i => v i.1 i.2)
  let q (i : Σ i, κ i) : Poly n :=
    ∑ k, p i.1 i.2 k * MvPolynomial.C (w ⟨i.1,k⟩)
  let u (i) (g) := ρ i g *ᵥ (Rat.cast ∘ v i)
  have hq (i j g) : ev (q ⟨i,j⟩) g = d * u i g j := by
    rw [ev]
    simp only [q, map_sum, map_mul, MvPolynomial.aeval_C,
      u, Matrix.mulVec, dotProduct, Function.comp_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← hp i j k, mul_left_comm d]
    simp [ev, hw]
  have hu (i g h) : u i (g * h) = ρ i h *ᵥ u i g := by
    simp [u, hmul, mulVec_mulVec]
  have hinv (i g) : ρ i g⁻¹ *ᵥ u i g = Rat.cast ∘ v i := by
    rw [← hu, mul_inv_cancel]
    simp [u, hone]
  refine ⟨_, inferInstance, q, ?_, ?_, ?_⟩
  · intro x
    by_contra! h
    apply hne
    funext i j
    have hx : u i x = 0 := funext fun k =>
      (mul_eq_zero.mp ((hq i k x).symm.trans (h _))).resolve_left hd
    simpa [hx] using (congrFun (hinv i x).symm j)
  · intro g hg
    obtain ⟨c,hc⟩ := (hline _).mp hg
    refine ⟨c, fun x ⟨i,j⟩ => ?_⟩
    have h' : u i (g * x) = c • u i x := by
      rw [hu, show u i g = _ from hc i, mulVec_smul]
    rw [hq, hq, h', Pi.smul_apply, smul_eq_mul, mul_left_comm]
  · intro x y c h
    apply (hline _).mpr
    refine ⟨c, fun i => ?_⟩
    have h' : u i x = c • u i y := by
      funext j
      rw [Pi.smul_apply, smul_eq_mul]
      apply mul_left_cancel₀ hd
      rw [mul_left_comm d c, ← hq, ← hq]
      exact h _
    change u i _ = _
    rw [hu, h', mulVec_smul, hinv]

/-! ## Character law from cocharacter generation

Suppose G contains a rational algebraic subgroup generated over ℚ by
a cocharacter μ. Suppose moreover this subgroup contains all kth
powers for some k > 0, as holds for the identity component. Then
the character law is just matching characters on μ.
-/

lemma characterLaw_of_generation
    (gm : ∀ f : ℂˣ → ℂ, Regular f → f 1 = 1 → (∀ t, f t ≠ 0) →
      ∃ z : ℤ, ∀ t : ℂˣ, f t = (t : ℂ) ^ z)
    (hG : ZClosed (SetLike.coe G))
    (hQ : DefinedOver ℚ (SetLike.coe G))
    (ht : Tate G e)
    (μ : ℂˣ →* GL n ℂ)
    (hμ : ∀ t, μ t ∈ G)
    (hμr : Regular μ)
    (hμt : ∀ t, tau e (μ t) = (t : ℂ))
    (k : ℕ)
    (hk : ∀ g ∈ G, g ^ (k+1) ∈ zSubgroupClosureOver ℚ (Set.range μ)) :
    CharacterLaw G e k := by
  intro c hcr hcQ hc₁ hcm
  let C : G →* ℂ :=
    { toFun := fun g => c g
      map_one' := hc₁
      map_mul' := fun g h => hcm _ g.property _ h.property }
  let T : G →* ℂ :=
    { toFun := fun g => tau e g
      map_one' := tau_one e
      map_mul' := fun g h => ht _ g.property h }
  obtain ⟨z,hz⟩ := gm (c ∘ μ) (hcr.comp hμr) (by simpa)
    (fun t => ((Group.isUnit (⟨μ t,hμ t⟩ : G)).map C).ne_zero)
  let s := (-z).toNat
  let r := z.toNat
  have sr : z + s = (r : ℤ) := by unfold r s; omega
  let H := ((C * T^s).eqLocus (T^r)).map G.subtype
  have mem (x) : x ∈ H ↔ x ∈ G ∧ c x * tau e x ^ s = tau e x ^ r := by
    have eqc (y : G) :
        y ∈ (C * T^s).eqLocus (T^r) ↔ c y * tau e y ^ s = tau e y ^ r := by
      change (C*T^s) y = _ ↔ _
      rw [MonoidHom.mul_apply, MonoidHom.pow_apply, MonoidHom.pow_apply]
      rfl
    constructor
    · rintro ⟨g,h,rfl⟩
      exact ⟨g.property,(eqc g).mp h⟩
    · rintro ⟨hx,h⟩
      exact ⟨⟨x,hx⟩,(eqc _).mpr h,rfl⟩
  have hH : ZClosed (SetLike.coe H) := by
    rw [show SetLike.coe H =
      SetLike.coe G ∩ {x | c x * tau e x ^ s = tau e x ^ r} from Set.ext mem]
    exact hG.inter ((hcr.mul ((regular_tau e).pow s)).zClosed_eq
      ((regular_tau e).pow r))
  have hHq : DefinedOver ℚ (SetLike.coe H) := by
    intro σ hσ x hx
    obtain ⟨hx,h⟩ := (mem x).mp hx
    refine (mem _).mpr ⟨hQ σ hσ hx, ?_⟩
    rw [← hcQ σ hσ]
    exact (show σ _ * σ _ ^ _ = σ _ ^ _ by simpa [tau] using congrArg σ h)
  have le : zSubgroupClosureOver ℚ (Set.range μ) ≤ H := by
    refine zSubgroupClosureOver_minimal (Set.range_subset_iff.mpr fun t =>
      (mem _).mpr ⟨hμ t, ?_⟩) hH hHq
    rw [hμt, show c (μ t) = _ from hz t, ← zpow_natCast (t : ℂ) s,
      ← zpow_add₀ (Units.ne_zero t), sr, zpow_natCast]
  refine ⟨(k+1)*s, (k+1)*r, fun g hg => ?_⟩
  have h := ((mem _).mp (le (hk g hg))).2
  change
    C ((⟨g,hg⟩ : G) ^ (k+1)) *
    T ((⟨g,hg⟩ : G) ^ (k+1)) ^ s =
    T ((⟨g,hg⟩ : G) ^ (k+1)) ^ r at h
  rw [map_pow, map_pow] at h
  rw [pow_mul, pow_mul]
  exact h

/-- In particular this applies to the determinant. -/
lemma CharacterLaw.det {k : ℕ} (h : CharacterLaw G e k) :
    ∃ s r : ℕ, ∀ g ∈ G, g.val.det ^ (k+1) * tau e g ^ s = tau e g ^ r :=
  h (fun g => g.val.det) regular_units_val.matrix_det
    (fun σ _ g => σ.toRingHom.map_det g.val) det_one
    (fun g _ h _ => det_mul g.val h.val)


/-! ## Recovering semi-invariant values

Here is an abstract input format for what we need from integral
comparison at all primes. Q denotes inverse period matrix.
-/

/-- D>0 can absorb denominators on entries of Q; N>0 those in Tate
coefficient extraction of order r. In application we get integrality
by specializing the universal test at each prime separately: translate
to p-adic comparison and take S to be integral modulo the appropriate
order in the filtration there (embedded in ℂ). -/
def Clears (G : Subgroup (GL n ℂ)) (e : n) (Q : GL n ℂ) (r D N : ℕ) : Prop :=
  0 < D ∧ 0 < N ∧ ∀ c : ℚ,
    (∀ x : GL n ℂ, x * Q⁻¹ ∈ G → ∀ S : Subring ℂ,
      (∀ i j, D * x.val i j ∈ S) →
      c * tau e x ^ r ∈ S) →
    ∃ z : ℤ, (N : ℚ) * c = z

variable {Q : GL n ℂ} {r D N : ℕ} {p : Poly n}

lemma SemiInv.rational (hp : SemiInv G e r p) (ht : Tate G e)
    (hjump : ∀ σ, twist σ Q * Q⁻¹ ∈ G) :
    ∃ c : ℚ, weightRatio e r p Q = c := by
  have hr : IsRationalPoint ℚ (weightRatio e r p Q) := by
    intro σ _
    change σ (_ / _) = _
    rw [map_div₀, map_pow, twist_ev]
    have h := hp.ratio_mul ht (hjump σ) Q
    rw [inv_mul_cancel_right] at h
    exact h
  obtain ⟨c,hc⟩ := isRationalPoint_iff.mp hr
  exact ⟨c, by simpa using hc.symm⟩

lemma ev_mem_scaled (x : GL n ℂ) (S : Subring ℂ)
    (hx : ∀ i j, D * x.val i j ∈ S) :
    D ^ p.totalDegree * ev p x ∈ S := by
  unfold ev
  nth_rw 2 [MvPolynomial.as_sum p]
  rw [map_sum, Finset.mul_sum]
  refine S.sum_mem fun v hv => ?_
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (MvPolynomial.le_totalDegree hv)
  rw [MvPolynomial.aeval_monomial, mul_left_comm]
  apply S.mul_mem
  · simp
  rw [hk, add_comm, pow_add, mul_assoc]
  refine S.mul_mem (S.pow_mem (natCast_mem S _) _) ?_
  rw [Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, Finsupp.prod,
    ← Finset.prod_mul_distrib]
  exact S.prod_mem fun i _ => by rw [← mul_pow]; exact S.pow_mem (hx _ _) _

lemma SemiInv.cleared (hp : SemiInv G e r p) (ht : Tate G e)
    (hτ : tau e Q ≠ 0)
    (hjump : ∀ σ, twist σ Q * Q⁻¹ ∈ G)
    (hc : Clears G e Q r D N) :
    ∃ z : ℤ, (N * D ^ p.totalDegree : ℂ) * weightRatio e r p Q = z := by
  obtain ⟨c,hc'⟩ := hp.rational ht hjump
  have h : ∃ z : ℤ, (N : ℚ) * (D ^ p.totalDegree * c) = z := by
    apply hc.2.2
    intro x hx S hS
    have hne : tau e x ≠ 0 := by
      rw [← inv_mul_cancel_right x Q, ht _ hx]
      exact mul_ne_zero (ht.nonzero hx) hτ
    have he := hp.ratio_mul ht hx Q
    rw [inv_mul_cancel_right, hc', weightRatio, div_eq_iff (pow_ne_zero _ hne)] at he
    rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, mul_assoc, ← he]
    exact ev_mem_scaled x S hS
  obtain ⟨z,hz⟩ := h
  refine ⟨z, ?_⟩
  rw [hc', mul_assoc]
  simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_intCast]
    using congrArg (Rat.cast : ℚ → ℂ) hz

end OAI.NumberTheory.Transcendence.MumfordTate.Round
