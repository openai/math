module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.GlobalProfile
public import OAI.NumberTheory.Transcendence.MumfordTate.J.BasicEff
public import OAI.NumberTheory.Transcendence.Eff.GaloisCylinder
public import OAI.NumberTheory.Transcendence.Eff.PolyDiv
public import OAI.NumberTheory.Transcendence.Eff.ZMod
public import OAI.NumberTheory.Transcendence.Eff.Primes
public import OAI.NumberTheory.Transcendence.MumfordTate.J.Symbolic
public import OAI.NumberTheory.Transcendence.ACF.Spread
import OAI.NumberTheory.Transcendence.Groups.Affine.Descent
import OAI.NumberTheory.Transcendence.Groups.Affine.Dimension
import OAI.NumberTheory.Transcendence.Groups.Group.Localization
import OAI.NumberTheory.Transcendence.Groups.Group.Coordinates
import OAI.NumberTheory.Transcendence.Shared.PadicMod

/-!
# Global color candidates and local tests (Paper 1, §J.7)

Using Hermite again, we effectively find finitely many matrices `B`
representing all the cocycles that can arise. We give the actual
matrix construction by interpolation:

* Take the kernel of such a cocycle; Hermite gives an algebraic
  number with that stabilizer, known to lie in a computed finite set.
* On its Galois orbit we interpolate the inverse values of the cocycle
  and then evaluate at an integer giving an invertible matrix.
* To do this without knowing the cocycle, take *all* labelings of
  nonempty subsets with kernel elements.

We also give algorithms for validity and cyclic agreement using effective
arithmetic on the algebraic numbers.

Then we explain how to assign colors, with the help of local tests.
We construct such tests by descending equations of lifts through the
isogeny to rational equations on a twisted graph for each candidate.
This completes `GlobalAlgorithm`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Matrix Groups Effective Arith.Local Filter
open scoped Classical

variable {n : Type} [DecidableEq n] [Fintype n] {G : Model n}
variable {K : IntermediateField ℚ ℂ}

namespace Global

open Polynomial

variable {c : Cover G} {a : GQ → GL (Fin c.m) qbar}

/-! ## The Hermite search set -/

/-- All roots in the Hermite bound. -/
def hermiteSet (b d : ℕ) : Finset qbar :=
  let C : ℤ := Arith.hermiteBound b d
  (Fintype.piFinset (fun _ : Fin (d+1) ↦ Finset.Icc (-C) C)).biUnion fun u ↦
    ((Polynomial.ofFn _ u).map (algebraMap ℤ qbar)).roots.toFinset

@[effect] lemma can_hermiteSet [EnumQbar] : Eff hermiteSet := by
  unfold hermiteSet Arith.hermiteBound
  eff

lemma hermite_mem {b d : ℕ} {x : qbar} {f : ℤ[X]}
    (hf : f.Monic) (hd : f.natDegree ≤ d)
    (hc : ∀ i, (f.coeff i).natAbs ≤ Arith.hermiteBound b d)
    (hx : aeval x f = 0) :
    x ∈ hermiteSet b d := by
  refine Finset.mem_biUnion.mpr ⟨Polynomial.toFn _ f, Fintype.mem_piFinset.mpr ?_, ?_⟩
  · intro i; rw [Finset.mem_Icc]
    specialize hc i
    change _ ≤ f.coeff i ∧ f.coeff i ≤ _
    omega
  · rw [ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le hd),
      Multiset.mem_toFinset, mem_roots (hf.map _).ne_zero, IsRoot.def, eval_map, ← aeval_def]
    exact hx

namespace Cocycle

lemma eq_iff (ha : Cocycle c a) (σ τ : GQ) :
    a (σ⁻¹ * τ) = 1 ↔ a σ = a τ := by
  have hi := GLmap_injective σ.toRingHom σ.injective (n := Fin c.m)
  conv_rhs => rhs; rw [← mul_inv_cancel_left σ τ, ha.mul]
  rw [eq_comm (a := a σ), mul_eq_left, map_eq_one_iff _ hi]

lemma one (ha : Cocycle c a) : a 1 = 1 := by
  simpa using (ha.eq_iff 1 1).mpr rfl

def ker (ha : Cocycle c a) : Subgroup GQ where
  carrier := {σ | a σ = 1}
  mul_mem' {σ τ} h h' := by
    change a _ = 1 at *
    rw [ha.mul, h, h', map_one, mul_one]
  one_mem' := ha.one
  inv_mem' {σ} h := by
    simpa using (ha.eq_iff σ 1).mpr (ha.one.symm ▸ h)

lemma index_le (ha : Cocycle c a) {Z : Finset (GL (Fin c.m) qbar)}
    (hZ : ∀ z, z ∈ Z ↔ z ∈ c.Z qbar) :
    ha.ker.index ≤ Z.card := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Subgroup.index]
  apply Nat.card_le_card_of_injective (fun i ↦ ⟨a i.out, (hZ _).mpr (ha.mem _)⟩)
  intro i j hij
  exact i.out_eq.symm.trans ((QuotientGroup.eq.mpr ((ha.eq_iff ..).mpr
    (congrArg Subtype.val hij))).trans j.out_eq)

end Cocycle

/-- The cocycles we want in our finite list. -/
def Target (c : Cover G) (b : ℕ) (a : GQ → GL (Fin c.m) qbar) : Prop :=
  Cocycle c a ∧ ∀ p : Nat.Primes, b < p.val → c.ModGood p ∧ ∃ x, Matches c a p x

lemma Target.root [Arith.Hermite] {b : ℕ} (ha : Target c b a)
    {Z : Finset (GL (Fin c.m) qbar)} (hZ : ∀ z, z ∈ Z ↔ z ∈ c.Z qbar) :
    ∃ x : qbar, (∀ σ : GQ, σ x ∈ hermiteSet b Z.card) ∧
      ∀ σ τ : GQ, σ x = τ x ↔ a σ = a τ := by
  have ho : IsOpen (ha.1.ker : Set GQ) := isOpen_iff_mem_nhds.mpr (fun σ hσ ↦
    (ha.1.loc σ).mono fun τ hτ ↦ hτ.trans hσ)
  obtain ⟨f, x, hf, hd, hc, hx, he⟩ := Arith.Hermite.bounded b Z.card _ ho
    (ha.1.index_le hZ) (by
      intro p hp ι g hg
      obtain ⟨hm, x, hx⟩ := ha.2 p hp
      apply GLmap_injective ι ι.injective
      rw [map_one]
      exact hm.boundary_inertia (hx ι) hg)
  refine ⟨x, fun σ ↦ hermite_mem hf hd hc ?_, fun σ τ ↦ ?_⟩
  · change aeval ((σ.toAlgHom.restrictScalars ℤ) x) f = 0
    rw [aeval_algHom_apply, hx, map_zero]
  · rw [← ha.1.eq_iff]
    refine Iff.trans ?_ (he (σ⁻¹ * τ))
    change _ ↔ σ.symm (τ x) = x
    rw [AlgEquiv.symm_apply_eq, eq_comm]

/-! ## Interpolating orbit labelings -/

def weight (S : Finset qbar) (y : S) (t : qbar) : qbar :=
  ∏ z : S, if z = y then 1 else t - z.val

def interp (S : Finset qbar) (f : S → GL n qbar) (t : qbar) : Matrix n n qbar :=
  ∑ y : S, weight S y t • (f y)⁻¹.val

variable {S : Finset qbar}

private lemma interp_det_ne (f : S → GL n qbar) (x : S) :
    (interp S f x.val).det ≠ 0 := by
  rw [interp, Fintype.sum_eq_single x, det_smul]
  · refine mul_ne_zero (pow_ne_zero _ ?_) (GeneralLinearGroup.det_ne_zero _)
    apply Finset.prod_ne_zero_iff.mpr
    intro z _
    split
    · exact one_ne_zero
    · exact sub_ne_zero_of_ne fun h ↦ ‹z ≠ x› (Subtype.ext h.symm)
  · intro y hy
    rw [weight, Finset.prod_eq_zero (Finset.mem_univ x) (by rw [ite_eq_right (Ne.symm hy), sub_self]),
      zero_smul]

lemma exists_interp (hS : S.Nonempty) (f : S → GL n qbar) :
    ∃ B : GL n qbar, ∃ t : ℕ, B.val = interp S f t := by
  let P : Matrix n n (Polynomial qbar) := Matrix.of fun i j ↦
    ∑ y : S, (∏ z : S, if z = y then 1 else X - C z.val) * C ((f y)⁻¹.val i j)
  have he (t) : (interp S f t).det = (evalRingHom t) P.det := by
    rw [RingHom.map_det]
    congr 1
    refine Matrix.ext (fun i j ↦ ?_)
    simp only [interp, weight, P, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      _root_.map_sum, map_prod, map_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    simp [apply_ite]
  obtain ⟨x, hx⟩ := hS
  have hdet := interp_det_ne f ⟨x, hx⟩
  rw [he] at hdet
  obtain ⟨t, ht⟩ : ∃ t : ℕ, (interp S f t).det ≠ 0 := by
    by_contra! h
    have hz : P.det = 0 := eq_zero_of_infinite_isRoot _
      ((Set.infinite_range_of_injective (Nat.cast_injective (R := (qbar : Type)))).mono
        (by rintro _ ⟨t, rfl⟩; exact (he _).symm.trans (h t)))
    exact hdet (by rw [hz, map_zero])
  exact ⟨GeneralLinearGroup.mkOfDetNeZero _ ht, t, rfl⟩

lemma alpha_interp (σ : GQ) (e : S ≃ S) (he : ∀ y, σ y.val = (e y).val)
    (f : S → GL n qbar) (A : GL n qbar)
    (hf : ∀ y, f (e y) = A * GeneralLinearGroup.map σ.toRingHom (f y))
    (B : GL n qbar) (t : ℕ) (hB : B.val = interp S f t) :
    alpha B σ = A := by
  have hw (y) : σ (weight S y t) = weight S (e y) t := by
    rw [weight, weight, map_prod]
    refine Fintype.prod_equiv e _ _ (fun z ↦ ?_)
    simp only [EmbeddingLike.apply_eq_iff_eq]
    split
    · exact map_one _
    · rw [map_sub, map_natCast, he]
  rw [alpha, inv_mul_eq_iff_eq_mul]
  apply Units.ext
  change σ.toRingHom.mapMatrix B.val = B.val * A.val
  rw [hB, interp, _root_.map_sum, Finset.sum_mul]
  refine Fintype.sum_equiv e _ _ (fun y ↦ ?_)
  rw [smul_mul_assoc, ← hw, ← Units.val_mul, hf, _root_.mul_inv_rev, inv_mul_cancel_right,
    ← map_inv]
  exact Matrix.ext fun _ _ ↦ _root_.map_mul σ _ _

/-- Raw candidate certificate. -/
def Raw (U : Finset qbar) (Z D : Finset (GL n qbar)) : Prop :=
  ∀ S ∈ U.powerset, S.Nonempty → ∀ f : S → Z,
    ∃ B ∈ D, ∃ t : ℕ, B.val = interp S (fun y ↦ (f y).val) t

lemma exists_raw (U : Finset qbar) (Z : Finset (GL n qbar)) : ∃ D, Raw U Z D := by
  let I := Σ s : {s : U.powerset // s.val.Nonempty}, (s.val.val → Z)
  choose g hg using fun i : I ↦ exists_interp i.1.property (fun y ↦ (i.2 y).val)
  exact ⟨Finset.univ.image g, fun S hS hne f ↦
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ _), hg ⟨⟨⟨S, hS⟩, hne⟩, f⟩⟩⟩

lemma can_raw [EnumQbar] : Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n],
    finData n ⟶ₑ INPUT (U : Finset qbar) (Z : Finset (GL n qbar)), FIND D, Raw U Z D) := by
  eff_intro' n U Z
  eff_search
  · exact exists_raw ..
  · eff
  eff_intro D
  unfold Raw interp weight
  eff

lemma Raw.complete [Arith.Hermite] {b : ℕ} {Z D : Finset (GL (Fin c.m) qbar)}
    (hD : Raw (hermiteSet b Z.card) Z D)
    (hZ : ∀ z, z ∈ Z ↔ z ∈ c.Z qbar) (ha : Target c b a) :
    ∃ B ∈ D, alpha B = a := by
  obtain ⟨x, hx, he⟩ := ha.root hZ
  let S := (hermiteSet b Z.card).filter (fun y ↦ ∃ σ : GQ, σ x = y)
  have mem (σ : GQ) : σ x ∈ S := Finset.mem_filter.mpr ⟨hx _, _, rfl⟩
  choose τ hτ using fun y : S ↦ (Finset.mem_filter.mp y.property).2
  have stable (σ : GQ) (y : S) : σ y.val ∈ S := by
    rw [← hτ y]
    exact mem (σ * τ y)
  let f : S → Z := fun y ↦ ⟨a (τ y), (hZ _).mpr (ha.1.mem _)⟩
  obtain ⟨B, hB, t, hBt⟩ := hD S (Finset.mem_powerset.mpr (Finset.filter_subset ..)) ⟨_, mem 1⟩ f
  refine ⟨B, hB, funext fun σ ↦ ?_⟩
  let e : S ≃ S :=
    ⟨fun y ↦ ⟨_, stable σ y⟩, fun y ↦ ⟨_, stable σ.symm y⟩,
      fun y ↦ Subtype.ext (σ.symm_apply_apply y), fun y ↦ Subtype.ext (σ.apply_symm_apply y)⟩
  refine alpha_interp σ e (fun _ ↦ rfl) (fun y ↦ a (τ y)) _ ?_ B t hBt
  intro y
  rw [← ha.1.mul, ← he, AlgEquiv.mul_apply, hτ, hτ]
  rfl

/-! ## Validity and cyclic agreement -/

lemma can_forall_GQ [GQOrbit] : Can (ALL p : GQ → Prop,
    cylinder id (fun σ ↦ getE (p σ)) ⟶ₑ getE (∀ σ, p σ)) := by
  eff_intro p _
  eff_obtain l hl := cylinder.imageGK ⊥ Prop (fun σ ↦ p σ.val)
  · eff
  · eff
  · eff_apply cylinder.comp GQ id (fun σ ↦ getE (p σ)) (GK ⊥) Subtype.val
    eff
  eff_via ∀ u ∈ l, u
  · eff
  · apply propext
    constructor
    · intro h σ
      exact h _ ((hl _).mpr ⟨⟨σ, by rw [GK_bot]; trivial⟩, rfl⟩)
    · intro h u hu
      obtain ⟨σ, rfl⟩ := (hl u).mp hu
      exact h _

lemma can_cylinder_alpha [EnumQbar] : Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n],
    finData n ⟶ₑ INPUT B : GL n qbar, cylinder id (fun σ ↦ getE (alpha B σ))) := by
  eff_intro' n B
  eff_apply cylinder.map GQ id (fun σ ↦ INPUT i : n × n, getE (σ (B.val i.1 i.2)))
  · eff_apply cylinder.finite
    · eff
    eff_intro i
    eff_apply cylinder.observe GQ id (B.val i.1 i.2)
    eff
  eff_intro σ h
  eff_have : getE (GeneralLinearGroup.map σ.toRingHom B)
  · eff_apply can_GL_of_val
    · eff
    eff_intro i j
    eff_apply h (i, j)
    eff
  unfold alpha
  eff

@[effect] lemma can_validColor [GQOrbit] : Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n],
    finData n ⟶ₑ INPUT (G : Model n) (c : Cover G) (B : GL (Fin c.m) qbar),
    getE (c.ValidColor B)) := by
  eff_intro' n G c B
  unfold Cover.ValidColor
  eff_apply can_forall_GQ
  eff_apply cylinder.map GQ id (fun σ ↦ getE (alpha B σ))
  · eff_apply can_cylinder_alpha <;> eff
  eff

lemma can_Z [EnumQbar] [BoundaryToolkit] : Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n],
    finData n ⟶ₑ INPUT (G : Model n) (c : Cover G), ALL _ : c.Good,
    FIND Z : Finset (GL (Fin c.m) qbar), ∀ z, z ∈ Z ↔ z ∈ c.Z qbar) := by
  eff_intro' n G c h
  eff_obtain l hl := BoundaryToolkit.list_Z n G c h
  any_goals try eff
  eff_use l.toFinset
  · eff
  · simpa

lemma can_cyclic [GQOrbit] [BoundaryToolkit] :
    Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n],
      finData n ⟶ₑ INPUT (G : Model n) (c : Cover G), ALL _ : c.Good,
      INPUT (B C : GL (Fin c.m) qbar), getE (Cyclic c (alpha B) (alpha C))) := by
  eff_intro' n G c h B C
  eff_obtain Z hZ := can_Z n G c h
  any_goals try eff
  unfold Cyclic
  have e (σ : GQ) :
      (∃ z ∈ c.Z qbar, alpha B σ * alpha z σ = alpha C σ) ↔
      (∃ z : Z, alpha B σ * alpha z.val σ = alpha C σ) := by
    simp [← hZ]
  simp_rw [e]
  eff_apply can_forall_GQ
  eff_apply cylinder.map₂ GQ id
    (fun σ ↦ getE (alpha B σ) ∧ₑ getE (alpha C σ))
    (fun σ ↦ getE (fun z : Z ↦ alpha z.val σ))
  · eff_apply cylinder.map₂ GQ id (fun σ ↦ getE (alpha B σ)) (fun σ ↦ getE (alpha C σ))
      <;> eff [can_cylinder_alpha]
  · eff_apply cylinder.finite GQ id Z (fun σ z ↦ getE (alpha z.val σ))
    · eff
    · eff_intro z
      eff_apply can_cylinder_alpha <;> eff
  eff

/-! ## Output for the coloring algorithm -/

def Candidates (c : Cover G) (b : ℕ) (D : Finset (GL (Fin c.m) qbar)) : Prop :=
  (∀ B ∈ D, c.ValidColor B) ∧ (∀ a, Target c b a → ∃ B ∈ D, alpha B = a)

lemma can_candidates [GQOrbit] [BoundaryToolkit] [Arith.Hermite] :
    Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n],
      finData n ⟶ₑ INPUT (G : Model n) (c : Cover G) (b : ℕ), ALL _ : c.Good,
      FIND D, Candidates c b D) := by
  eff_intro' n G c b h
  eff_obtain Z hZ := can_Z n G c h
  any_goals try eff
  eff_obtain D hD := can_raw (Fin c.m) (hermiteSet b Z.card) Z
  any_goals try eff
  eff_use D.filter c.ValidColor
  · eff
  refine ⟨fun _ h ↦ (Finset.mem_filter.mp h).2, fun a ha ↦ ?_⟩
  obtain ⟨B, hB, rfl⟩ := hD.complete hZ ha
  exact ⟨_, Finset.mem_filter.mpr ⟨hB, ha.1.mem⟩, rfl⟩

/-! ## Reduction of global algorithm to a local testing task

Given our finite candidate set `D`, we ask for local tests on candidates
and congruence inputs. For `p > b`, compatibility must guarantee that
the candidate and the local point pass the tests. At almost all primes,
we additionally require a converse for *pairs*: if two candidates can
pass simultaneously at every test depth, there is a local point with
which both are compatible.

(The pairs property accommodates a simple compactness proof, and the
task leaves open the option of using trivial tests for some small
primes.)

This suffices, cyclic agreement being decidable, to effectively find
a finite set of tests that separates the candidates as needed.
-/

abbrev Tests (c : Cover G) (D : Finset (GL (Fin c.m) qbar)) :=
  (p : Nat.Primes) → (t : ℕ) → D → GL n (ZMod (p.val ^ t)) → Prop

namespace Tests

variable {D : Finset (GL (Fin c.m) qbar)}

structure Works (f : Tests c D) (b : ℕ) : Prop where
  pass : ∀ (p : Nat.Primes), b < p.val → ∀ (B : D) x, c.Compatible p x B.val →
    ∀ t, f p t B (GeneralLinearGroup.map (PadicInt.toZModPow t) x)
  pairs : ∀ᶠ p in cofinite, ∀ B C : D, (∀ t, ∃ x, f p t B x ∧ f p t C x) →
    ∃ x, c.Compatible p x B.val ∧ c.Compatible p x C.val

variable (f : Tests c D) (b : ℕ) (s : Finset (Nat.Primes × ℕ))

def Separates : Prop :=
  ∀ B C : D, (∀ i ∈ s, b < i.1.val → ∃ x, f i.1 i.2 B x ∧ f i.1 i.2 C x) →
    Cyclic c (alpha B.val) (alpha C.val)

variable {f b}

lemma exists_separates [FrobeniusDensity] (hg : c.GenericGood)
    (hm : ∀ p : Nat.Primes, b < p.val → c.ModGood p)
    (hD : Candidates c b D) (hf : Works f b) :
    ∃ s, Separates f b s := by
  apply Eventually.exists (f := atTop)
  unfold Separates
  refine eventually_all.mpr (fun B ↦ eventually_all.mpr (fun C ↦ ?_))
  by_cases h : ∀ p : Nat.Primes, b < p.val → ∀ t, ∃ x, f p t B x ∧ f p t C x
  · refine Eventually.of_forall (fun _ _ ↦ cyclic_of_matches hg
      (cocycle_alpha (hD.1 _ B.property)) (cocycle_alpha (hD.1 _ C.property)) ?_)
    filter_upwards [eventually_large b, hf.pairs] with p hp hp'
    exact ⟨hm p hp, hp' _ _ (h p hp)⟩
  · push Not at h
    obtain ⟨p, hp, t, ht⟩ := h
    filter_upwards [eventually_ge_atTop {(p, t)}] with s hs h
    obtain ⟨x, hx, hx'⟩ := h (p, t) (hs (by simp)) hp
    exact (ht x hx hx').elim

lemma can_separates [GQOrbit] [BoundaryToolkit] :
    Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n],
      finData n ⟶ₑ INPUT (G : Model n) (c : Cover G), ALL _ : c.Good,
      INPUT (D : _) (f : Tests c D), INPUT b s, getE (Separates f b s)) := by
  eff_intro' n G c h D f b s
  unfold Separates
  eff [can_cyclic]

def modulus : ℕ := ∏ i ∈ s, i.1.val ^ i.2

@[effect] lemma can_modulus : Eff modulus := by unfold modulus; eff

instance : NeZero (modulus s) :=
  ⟨Finset.prod_ne_zero_iff.mpr fun _ _ ↦ NeZero.ne _⟩

lemma dvd (i : s) : i.val.1.val ^ i.val.2 ∣ modulus s :=
  Finset.dvd_prod_of_mem _ i.property

def cast (i : s) (x : GL n (ZMod (modulus s))) :
    GL n (ZMod (i.val.1.val ^ i.val.2)) :=
  GeneralLinearGroup.map (ZMod.castHom (dvd s i) _) x

variable (f b)

/-- Candidates passing all local tests on the given congruence input.
On realized inputs a *good* candidate, matching every boundary, always
exists (`exists_match` and our candidate construction) and is selected.
With a separating family of tests, every selected candidate is cyclically
equivalent to such a good one, so is good too. Consequently the
selection depends only on the boundaries. To assign the color we
just use a fixed choice function (`pick`). -/
def selected (x : GL n (ZMod (modulus s))) (B : D) : Prop :=
  ∀ i : s, b < i.val.1.val → f i.val.1 i.val.2 B (cast s i x)

variable (pick : (D → Prop) → GL (Fin c.m) qbar)

def Picks : Prop :=
  ∀ p, (∃ B, p B) → ∃ B, p B ∧ pick p = B.val

lemma can_pick [EnumQbar] :
    Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n],
      finData n ⟶ₑ INPUT (G : Model n) (c : Cover G) (D : _),
      FIND pick, Picks (c := c) (D := D) pick) := by
  eff_intro' n G c D
  eff_search
  · exact ⟨fun p ↦ if h : ∃ B, p B then h.choose.val else 1,
      fun p h ↦ ⟨h.choose, h.choose_spec, dite_eq_left h⟩⟩
  · eff
  · unfold Picks
    eff

def palette : Palette c where
  N := modulus s
  nz := NeZero.ne _
  paint x := pick (selected f b s x)

lemma can_palette [EnumQbar] :
    Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n],
      finData n ⟶ₑ INPUT (G : Model n) (c : Cover G)
        (D : _) (f : Tests c D), INPUT b s pick, getE (palette f b s pick)) := by
  eff_intro' n G c D f b s pick
  eff_change getE (modulus s) ∧ₑ getE (fun x ↦ pick (selected f b s x))
  unfold selected cast
  eff

lemma valid [Arith.Hermite] [FrobeniusDensity] [StructureTheory]
    (hg : c.GenericGood) (hm : ∀ p : Nat.Primes, b < p.val → c.ModGood p)
    (hD : Candidates c b D) (hf : Works f b)
    (hs : Separates f b s) (hpick : Picks pick)
    [FiniteDimensional ℚ K] (ρ : GK K →* GL n ZHat)
    (hρ : IsRep G ρ) (ha : OrbitAgreement G ρ)
    (hu : ∀ᶠ p : Nat.Primes in cofinite, UnramifiedAt ρ p)
    (hgen : ∀ p : Nat.Primes, b < p.val → GeneratedAt c ρ p) :
    (palette f b s pick).Valid b ρ := by
  have : NumberField K := .mk
  let x σ := GeneralLinearGroup.map (ZHat.mod (modulus s)) (ρ σ)
  let good σ (B : D) := ∀ p : Nat.Primes, b < p.val →
    c.Compatible p (localRep ρ p σ) B.val
  have ex σ : ∃ B, good σ B := by
    obtain ⟨a, ha₁, ha₂⟩ := exists_match b hg hm hρ ha hu hgen σ
    obtain ⟨B, hB, rfl⟩ := hD.2 a ⟨ha₁, fun p hp ↦ ⟨hm p hp, _, ha₂ p hp⟩⟩
    exact ⟨⟨B, hB⟩, ha₂⟩
  have sel σ B (h : good σ B) : selected f b s (x σ) B := by
    intro i hi
    have e : cast s i (x σ) = GeneralLinearGroup.map (PadicInt.toZModPow i.val.2)
        (localRep ρ i.val.1 σ) :=
      Units.ext (Matrix.ext (fun j k ↦
        (ZHat.cast_mod (dvd s i) ((ρ σ).val j k)).trans (ZHat.mod_prime_pow ..)))
    rw [e]
    exact hf.pass _ hi _ _ (h _ hi) _
  have eq σ : selected f b s (x σ) = good σ := by
    funext C
    refine propext ⟨fun h p hp ↦ ?_, sel σ C⟩
    obtain ⟨B, hB⟩ := ex σ
    have cy := hs B C (fun i hi hi' ↦
      ⟨_, sel σ B hB ⟨i, hi⟩ hi', h ⟨i, hi⟩ hi'⟩)
    exact cy.matches (hm p hp) (cocycle_alpha (hD.1 _ C.property)) (hB p hp)
  have col σ : (palette f b s pick).color ρ σ = pick (good σ) :=
    congrArg pick (eq σ)
  constructor
  · intro σ
    obtain ⟨B, -, he⟩ := hpick _ (ex σ)
    rw [col, he]
    exact hD.1 _ B.property
  · intro σ p hp
    obtain ⟨B, hB, he⟩ := hpick _ (ex σ)
    rw [col, he]
    exact hB p hp
  · intro σ τ h
    rw [col, col]
    refine congrArg pick (funext fun _ ↦ ?_)
    unfold good Cover.Compatible
    exact forall_congr fun p ↦ forall_congr fun hp ↦ by rw [h p hp]

def task : ETask :=
  ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n],
    finData n ⟶ₑ INPUT (G : Model n) (c : Cover G) (b : ℕ),
    ALL (_ : c.GenericGood) (_ : ∀ p : Nat.Primes, b < p.val → c.ModGood p),
    INPUT D : Finset (GL (Fin c.m) qbar), ALL _ : ∀ B ∈ D, c.ValidColor B,
    FIND f : Tests c D, Works f b

lemma suffices_task [Arith.Hermite] [FrobeniusDensity] [StructureTheory]
    [BoundaryToolkit] [GQOrbit] (h : Can task) : GlobalAlgorithm where
  can := by
    eff_intro' n G c b hc hm
    have hg := BoundaryToolkit.generic hc
    eff_obtain D hD := can_candidates n G c b hc
    any_goals try eff
    eff_obtain f hf := h n G c b hg hm D hD.1
    any_goals try eff
    eff_obtain s hs : FIND s, Separates f b s
    · eff_search
      · exact exists_separates hg hm hD hf
      · eff
      · eff [can_separates]
    eff_obtain pick hpick := can_pick n G c D
    any_goals try eff
    eff_use palette f b s pick
    · eff [can_palette]
    intro K _
    exact valid f b s pick hg hm hD hf hs hpick

end Tests
end Global

/-! ## Local tests via twisted graphs

Consider the graph condition that `yB` lifts `x`. Since the cocycle
associated to B takes values in the kernel, this condition is unchanged
if we replace `B` by any Galois conjugate. We compute integer equations
for this graph (valid over algebraically closed fields of characteristic
zero). Compatibility means there is a local lift transforming according
to the cocycle; equivalently the graph has a point `y` over the local
field. At large primes, by integrality, we can test for such a point
over ℤₚ. Use congruences at various depths as our tests.
-/

namespace Global
namespace Graph

open MvPolynomial

local notation "gl" => GeneralLinearGroup.map

variable {m : Type} [DecidableEq m] [Fintype m] {c : Cover G}

abbrev Indices (n m : Type) := (Bool × n × n) ⊕ (Bool × m × m)

abbrev Equations (n m : Type) := List (MvPolynomial (Indices n m) ℤ)

variable {R T : Type} [CommRing R] [CommRing T]

def entries (p : GL n R × GL m R) : Indices n m → R :=
  Sum.elim (glEntries p.1) (glEntries p.2)

def Holds (E : Equations n m) (x : GL n R) (y : GL m R) : Prop :=
  ∀ e ∈ E, aeval (entries (x, y)) e = 0

variable {E : Equations n m} {x : GL n R} {y : GL m R}

lemma eval_map (f : R →+* T) (e : MvPolynomial (Indices n m) ℤ) :
    aeval (entries (gl f x, gl f y)) e = f (aeval (entries (x, y)) e) := by
  have : entries (gl f x, gl f y) = f.toIntAlgHom ∘ entries (x, y) := by
    simp only [entries, glEntries_map]
    ext (i|i) <;> rfl
  rw [this]
  exact (comp_aeval_apply ..).symm

lemma Holds.map (h : Holds E x y) (f : R →+* T) : Holds E (gl f x) (gl f y) :=
  fun e he ↦ by rw [eval_map, h e he, map_zero]

lemma holds_map_iff (f : R →+* T) (hf : Function.Injective f) :
    Holds E (gl f x) (gl f y) ↔ Holds E x y := by
  simp_rw [Holds, eval_map, map_eq_zero_iff f hf]

lemma exists_of_closed {s : Set (GL n ℂ × GL m ℂ)}
    (hc : ZClosed s) (hd : DefinedOver ℚ s) :
    ∃ E, ∀ x y, Holds E x y ↔ (x, y) ∈ s := by
  let g := entries (n := n) (m := m) (R := ℂ)
  have hi : ZInducing g :=
    zInducing_sumElim.comp ((zInducing_glEntries (n := n)).prodMap (zInducing_glEntries (n := m)))
  have he : EquivariantOver ℚ g := by
    intro σ _ z
    simp only [g, entries, twist_fst, twist_snd, twist_gl_eq_map, glEntries_map]
    ext (i | i) <;> rfl
  obtain ⟨P, hP⟩ := hi.finite_equations_zClosureOver he s
  rw [hc.zClosureOver_eq hd] at hP
  have hex (p : MvPolynomial (Indices n m) ℚ) :
      ∃ q : MvPolynomial (Indices n m) ℤ, ∀ z : Indices n m → ℂ, aeval z q = 0 ↔ aeval z p = 0 := by
    obtain ⟨d, hd', q, hq⟩ := clear_poly_denoms_int p
    refine ⟨q, fun z ↦ ?_⟩
    rw [← aeval_map_algebraMap ℚ z, hq, map_mul, map_intCast, mul_eq_zero]
    exact or_iff_right (by exact_mod_cast hd')
  choose q hq using hex
  refine ⟨P.toList.map q, fun x y ↦ ?_⟩
  rw [hP]
  simp [Holds, hq, g]

open ACF

/-- The graph over ℂ, or over other fields by transfer. -/
def Cert (c : Cover G) (B : GL (Fin c.m) qbar) (E : Equations n (Fin c.m))
    (w : World) : Prop :=
  ∀ (x : GL n w.K) y, Holds E x y ↔ y * w.gl B ∈ c.fiber x

lemma exists_cert (hg : c.GenericGood) {B} (hB : c.ValidColor B) :
    ∃ E, Cert c B E World.complex := by
  unfold Cert
  simp_rw [World.gl_complex]
  let i := algebraMap qbar ℂ
  let s := {z : GL n ℂ × GL (Fin c.m) ℂ | z.2 * gl i B ∈ c.fiber z.1}
  have h := (hg.isogeny ℂ).toIsHom
  apply exists_of_closed (s := s)
  · have e : s = {z | z.2 * gl i B ∈ c.H.pts ℂ} ∩
        {z | z.1.val = (z.2 * gl i B).val.submatrix c.loc c.loc} := by
      apply Set.ext
      intro z
      refine and_congr_right fun hy ↦ ?_
      rw [Set.mem_ofPred_eq, ← (h.mapsTo hy).val, Units.val_inj, eq_comm]
    rw [e]
    exact (c.H.zClosed.preimage (regular_snd.mul regular_const)).inter
      (Regular.zClosed_eq (by fun_prop) (by fun_prop))
  · intro σ hσ p hp
    let τ : Gal(ℂ/ℚ) := { σ with commutes' := hσ }
    let z := gl i (alpha B (galRes τ))
    have he : gl σ.toRingHom (gl i B) = gl i B * z := by
      unfold z alpha
      rw [← map_mul, mul_inv_cancel_left]
      exact Units.ext (Matrix.ext (fun _ _ ↦ (coe_galRes τ _).symm))
    have hz : z ∈ c.Z ℂ := (hg.isogeny _).map_mem_Z i (hB _)
    have hp' := h.map_fiber σ.toRingHom hp
    rw [map_mul, he, ← mul_assoc] at hp'
    have hp'' := h.mul_Z_fiber hp' (h.inv_mem_Z hz)
    rw [mul_inv_cancel_right] at hp''
    simpa only [s, Set.mem_ofPred_eq, twist_fst, twist_snd, twist_gl_eq_map]

lemma describe_cert [Logic] :
    Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n], finData n ⟶ₑ
      INPUT (G : Model n) (c : Cover G) (B : GL (Fin c.m) qbar) (E : Equations n (Fin c.m)),
        describe (Cert c B E)) := by
  unfold Cert Holds entries Cover.fiber
  acf_eff

def LocalCert (c : Cover G) (B : GL (Fin c.m) qbar) (E : Equations n (Fin c.m)) : Prop :=
  ∀ (p : Nat.Primes) (ι : qbar →+* Qpbar p) (x : GL n (Qpbar p)) y,
    Holds E x y ↔ y * gl ι B ∈ c.fiber x

lemma can_cert [Logic] [EnumQbar] :
    Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n], finData n ⟶ₑ
      INPUT (G : Model n) (c : Cover G) (B : GL (Fin c.m) qbar),
      ALL (_ : c.GenericGood) (_ : c.ValidColor B), FIND E, LocalCert c B E) := by
  eff_intro' n G c B hg hB
  eff_have alg := describe_cert n G c B
  any_goals try eff
  eff_obtain E hE : FIND E, Cert c B E World.complex
  · eff_search
    · exact exists_cert hg hB
    · eff
    · eff_intro E
      eff_apply can_semi_of_decide
      eff_apply (ACF.Closed.decide (algebraMap qbar ℂ))
      eff_apply alg E (World.emb (algebraMap qbar ℂ))
      eff
  eff_have h := alg E
  · eff
  eff_use E
  · eff
  intro p ι
  have he := (ACF.Closed.emb _ ι h.can).mp hE
  simpa only [Cert, World.gl_emb] using he

open Cover

lemma compatible_iff {B E} (hE : LocalCert c B E) {p : Nat.Primes} (hp : c.ModGood p)
    (hi : ∀ ι : qbar →+* Qpbar p, IsInt (gl ι B)) (x : GL n ℤ_[p]) :
    c.Compatible p x B ↔ ∃ y, Holds E x y := by
  constructor
  · intro h
    let ι : qbar →+* Qpbar p := (IsAlgClosed.lift (R := ℚ)).toRingHom
    obtain ⟨k, hk, hk'⟩ := mem_boundary.mp (h ι)
    have hd : delta k = delta (gl ι B) := hk'.trans (funext fun g ↦ loc_alpha ..)
    obtain ⟨y, hy⟩ := of_delta_one ((hp.fiber_int hk).mul (hi ι).inv) (by
      funext g
      rw [Pi.one_apply, delta, map_mul, map_inv, _root_.mul_inv_rev, inv_inv,
        ← mul_assoc, mul_assoc (gl ι B), ← delta, hd, delta, mul_inv_cancel_left, mul_inv_cancel])
    refine ⟨y, (holds_map_iff _ (Zp_Qpbar_injective p)).mp ?_⟩
    rw [hE p ι, hy, inv_mul_cancel_right]
    exact hk
  · rintro ⟨y, hy⟩ ι
    refine mem_boundary.mpr ⟨_, (hE p ι _ _).mp (hy.map _), ?_⟩
    funext g
    rw [locCochain, loc_alpha, delta, delta, map_mul, gal_Zp, _root_.mul_inv_rev,
      mul_assoc, inv_mul_cancel_left]

/-! ### Compactness on congruences -/

variable (p : Nat.Primes)

def redGL (t : ℕ) : GL n ℤ_[p] →* GL n (ZMod (p.val ^ t)) := gl (PadicInt.toZModPow t)

lemma continuous_redGL (t : ℕ) : Continuous (redGL (n := n) p t) :=
  continuous_GLmap _ (PadicInt.continuous_toZModPow t)

lemma surj_redGL (t : ℕ) : Function.Surjective (redGL (n := n) p t) := by
  by_cases h : Subsingleton (ZMod (p.val ^ t))
  · intro B; exact ⟨1, Subsingleton.elim ..⟩
  have : Nontrivial (ZMod (p.val ^ t)) := not_subsingleton_iff_nontrivial.mp h
  intro B
  let f := PadicInt.toZModPow (p := p.val) t
  choose a ha using fun i j ↦ ZMod.ringHom_surjective f (B.val i j)
  let A := Matrix.of a
  have hA : f.mapMatrix A = B.val := Matrix.ext ha
  have := IsLocalHom.of_surjective f (ZMod.ringHom_surjective f)
  have hu : IsUnit A := by
    rw [isUnit_iff_isUnit_det]
    apply isUnit_of_map_unit f
    rw [RingHom.map_det, hA, ← isUnit_iff_isUnit_det]
    exact B.isUnit
  exact ⟨hu.unit, Units.ext hA⟩

local instance : CompactSpace (GL n ℤ_[p]) :=
  letI : CompactSpace (Matrix n n ℤ_[p]) := inferInstanceAs (CompactSpace (n → n → ℤ_[p]))
  inferInstance

lemma holds_redGL {x : GL n ℤ_[p]} {y : GL m ℤ_[p]} (t : ℕ) :
    Holds E (redGL p t x) (redGL p t y) ↔
      ∀ e ∈ E, PadicInt.toZModPow t (aeval (entries (x, y)) e) = 0 := by
  simp_rw [Holds, redGL, eval_map]

lemma holds_of_all {x : GL n ℤ_[p]} {y : GL m ℤ_[p]}
    (h : ∀ t, Holds E (redGL p t x) (redGL p t y)) : Holds E x y := by
  intro e he
  apply PadicInt.ext_of_toZModPow.mp
  intro t
  rw [map_zero]
  exact (holds_redGL p t).mp (h t) e he

lemma holds_prev {x : GL n ℤ_[p]} {y : GL m ℤ_[p]} (t : ℕ) :
    Holds E (redGL p (t+1) x) (redGL p (t+1) y) →
    Holds E (redGL p t x) (redGL p t y) := by
  rw [holds_redGL, holds_redGL]
  intro h e he
  rw [← PadicInt.cast_toZModPow _ _ (Nat.le_succ t), h _ he, ZMod.cast_zero]

lemma lift_pair {F : Equations n m} (h : ∀ t : ℕ, ∃ x : GL n (ZMod (p.val ^ t)),
    (∃ y, Holds E x y) ∧ (∃ z, Holds F x z)) :
    ∃ x : GL n ℤ_[p], (∃ y, Holds E x y) ∧ (∃ z, Holds F x z) := by
  let s t := {w : GL n ℤ_[p] × GL m ℤ_[p] × GL m ℤ_[p] |
    Holds E (redGL p t w.1) (redGL p t w.2.1) ∧ Holds F (redGL p t w.1) (redGL p t w.2.2)}
  have cl t : IsClosed (s t) :=
    ((Set.toFinite {w : GL n (ZMod (p.val ^ t)) ×
        GL m (ZMod (p.val ^ t)) × GL m (ZMod (p.val ^ t)) |
        Holds E w.1 w.2.1 ∧ Holds F w.1 w.2.2}).isClosed.preimage
      ((continuous_redGL p t).prodMap
        ((continuous_redGL p t).prodMap (continuous_redGL p t))))
  have ne t : (s t).Nonempty := by
    obtain ⟨x, ⟨y, hy⟩, z, hz⟩ := h t
    obtain ⟨x, rfl⟩ := surj_redGL p t x
    obtain ⟨y, rfl⟩ := surj_redGL p t y
    obtain ⟨z, rfl⟩ := surj_redGL p t z
    exact ⟨(x, y, z), hy, hz⟩
  obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed s
    (fun t _ hz ↦ ⟨holds_prev p t hz.1, holds_prev p t hz.2⟩) ne (cl 0).isCompact cl
  rw [Set.mem_iInter] at hw
  exact ⟨w.1, ⟨w.2.1, holds_of_all p (fun t ↦ (hw t).1)⟩, w.2.2, holds_of_all p (fun t ↦ (hw t).2)⟩

lemma tests [Logic] [EnumQbar] : Can Tests.task := by
  eff_intro' n G c b hg hm D hD
  -- Equations and a bound on denominators.
  eff_obtain eqns he := can_choose_find D (fun _ ↦ Equations n (Fin c.m))
    (fun B E ↦ LocalCert c B.val E)
  · eff
  · eff_intro B
    eff_apply can_cert n G c B.val hg (hD _ B.property)
    all_goals eff
  eff_obtain d hd : Spread.large (fun _ ι ↦ ∀ B : D, IsInt (gl ι B.val))
  · eff
  -- Accept if denominators aren't safe, or if the graph
  -- has the required point mod the given prime power.
  eff_use fun p t B x ↦ d < p.val → ∃ y, Holds (eqns B) x y
  · unfold Holds entries
    eff
  constructor
  · intro p hp B x h t hd'
    obtain ⟨y, hy⟩ := (compatible_iff (he B) (hm p hp) (fun ι ↦ hd p hd' ι B) x).mp h
    exact ⟨_, hy.map _⟩
  · filter_upwards [eventually_large b, eventually_large d] with p hp hd' B C h
    obtain ⟨x, hB, hC⟩ := lift_pair p (E := eqns B) (F := eqns C) (by
      intro t
      obtain ⟨x, hB, hC⟩ := h t
      exact ⟨x, hB hd', hC hd'⟩)
    exact ⟨x, (compatible_iff (he B) (hm p hp) (fun ι ↦ hd p hd' ι B) x).mpr hB,
      (compatible_iff (he C) (hm p hp) (fun ι ↦ hd p hd' ι C) x).mpr hC⟩

end Graph
end Global

theorem GlobalAlgorithm.assemblyStep [Arith.Hermite] [FrobeniusDensity] [StructureTheory]
    [BoundaryToolkit] [GQOrbit] [ACF.Logic] : GlobalAlgorithm :=
  Global.Tests.suffices_task Global.Graph.tests

end OAI.NumberTheory.Transcendence.MumfordTate.J
