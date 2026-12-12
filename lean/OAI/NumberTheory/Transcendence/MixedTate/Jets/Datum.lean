module

public import OAI.NumberTheory.Transcendence.Groups.Lie.Torus
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.Linear
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.CMAPI

/-!
# Shimura data; coordinates on their domains

We work with **pointed** data throughout. `Datum G x` means the datum with group
`G` and conjugacy class represented by `x`, a Hodge morphism given on complex points.

* `Subdatum`, `domain` (connected component), `mt`.
* `SameAdjoint`, `EmbedsSiegel`, `AbelianLike` (input hypothesis on a datum).
* `Adapter`: matching to a symplectic realization; no choice of maximal torus or roots.
* `Domains` is an assembly node for the domain theory, including existence of
  adapters under the hypothesis.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets

open Groups Matrix Exponential.Siegel
open scoped Matrix.Norms.Elementwise

attribute [local instance 100] LieRing.ofAssociativeRing

abbrev cc : GalC := Complex.conjAe.toRingEquiv

/-- Complex points of Deligne's torus. -/
abbrev Deligne := ℂˣ × ℂˣ

/-- The point i of Deligne's torus. -/
def deligneI : Deligne :=
  (Units.mk0 _ Complex.I_ne_zero, -(Units.mk0 _ Complex.I_ne_zero))

/-- Function space for Hodge morphisms. `HodgeMap G x` says `x` is one. -/
abbrev HMap (n : Type) [Fintype n] [DecidableEq n] := Deligne → GL n ℂ

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Conjugation action on Hodge homomorphisms (on the left). -/
def conjH (a : GL n ℂ) (x : HMap n) : HMap n := fun s => a * x s * a⁻¹

/-- Mumford–Tate group: smallest closed Q-subgroup containing the Hodge morphism. -/
def mt (x : HMap n) : Subgroup (GL n ℂ) :=
  zSubgroupClosureOver ℚ (Set.range x)

/-- A connected reductive linear algebraic group over Q. -/
structure QRed (G : Subgroup (GL n ℂ)) : Prop where
  closed : ZClosed (G : Set (GL n ℂ))
  rational : DefinedOver ℚ (G : Set (GL n ℂ))
  connected : ZConnected (G : Set (GL n ℂ))
  reductive : Reductive G

/-- A homomorphism from the Deligne torus defined over R. -/
structure HodgeMap (G : Subgroup (GL n ℂ)) (x : HMap n) : Prop where
  mem (s) : x s ∈ G
  map_one : x 1 = 1
  map_mul (s t) : x (s * t) = x s * x t
  regular : Regular x
  real (s) : x (twist cc s.swap) = twist cc (x s)

/-- The full G(R)-conjugacy class. -/
def realOrbit (G : Subgroup (GL n ℂ)) (x : HMap n) : Set (HMap n) :=
  {y | ∃ a ∈ G, IsRationalPoint ℝ a ∧ conjH a x = y}

/-- Domain: the connected component. -/
def domain (G : Subgroup (GL n ℂ)) (x : HMap n) : Set (HMap n) :=
  connectedComponentIn (realOrbit G x) x

/-- The SV1 condition: only weights (0,0), (1,-1), (-1,1) in the adjoint. -/
def Grades (G : Subgroup (GL n ℂ)) (x : HMap n) : Prop :=
  ∀ A ∈ lieOf G, A ≠ 0 → ∀ p q : ℤ,
    (∀ s, (x s).val * A * ((x s)⁻¹).val =
      ((s.1 : ℂ) ^ (-p) * (s.2 : ℂ) ^ (-q)) • A) →
    p + q = 0 ∧ -1 ≤ p ∧ p ≤ 1

/-- The Cartan condition (SV2), tested on the derived group. -/
def Cartan (G : Subgroup (GL n ℂ)) (x : HMap n) : Prop :=
  let a := x deligneI
  (a * a ∈ subgroupCenter G) ∧
    IsCompact {u | u ∈ ⁅G, G⁆ ∧ a * twist cc u * a⁻¹ = u}

/-- No non-commutative Q-quotient on which x is trivial (SV3). -/
def NoTrivial (G : Subgroup (GL n ℂ)) (x : HMap n) : Prop :=
  ∀ K ≤ G, ZClosed (K : Set (GL n ℂ)) → DefinedOver ℚ (K : Set (GL n ℂ)) →
    G ≤ Subgroup.normalizer (K : Set (GL n ℂ)) → (∀ s, x s ∈ K) → ⁅G, G⁆ ≤ K

/-- A (pointed) Shimura datum, not requiring weight defined over Q. -/
structure Datum (G : Subgroup (GL n ℂ)) (x : HMap n) : Prop where
  qred : QRed G
  hodge : HodgeMap G x
  grades : Grades G x
  cartan : Cartan G x
  noTrivial : NoTrivial G x

/-- Shimura subdatum of (G,x). -/
structure Subdatum (G : Subgroup (GL n ℂ)) (x : HMap n)
    (H : Subgroup (GL n ℂ)) (y : HMap n) : Prop where
  le : H ≤ G
  datum : Datum H y
  point : y ∈ realOrbit G x

/-- For notation, extend a map out of a subgroup by 1. -/
def extendGL {G : Subgroup (GL n ℂ)} (f : G → GL m ℂ) (u : GL n ℂ) : GL m ℂ :=
  open scoped Classical in if h : u ∈ G then f ⟨u, h⟩ else 1

/-- Projection onto a central quotient over Q. -/
structure CentralProj (G : Subgroup (GL n ℂ)) (H : Subgroup (GL m ℂ)) where
  hom : G →* GL m ℂ
  regular : Regular hom
  rat : RationalOn ℚ hom
  range : hom.range = H
  central : hom.ker ≤ Subgroup.center G

def CentralProj.proj {G : Subgroup (GL n ℂ)} {H : Subgroup (GL m ℂ)}
    (p : CentralProj G H) : GL n ℂ → GL m ℂ :=
  extendGL p.hom

def CentralProj.push {G : Subgroup (GL n ℂ)} {H : Subgroup (GL m ℂ)}
    (p : CentralProj G H) (x : HMap n) : HMap m := p.proj ∘ x

/-- A common central quotient over Q. -/
structure Match (G : Subgroup (GL n ℂ)) (H : Subgroup (GL m ℂ)) where
  index : Type
  [finite : Fintype index]
  [dec : DecidableEq index]
  adj : Subgroup (GL index ℂ)
  qadj : QRed adj
  left : CentralProj G adj
  right : CentralProj H adj

attribute [instance] Match.finite Match.dec

/-- The adjoint data are isomorphic. -/
def SameAdjoint (G : Subgroup (GL n ℂ)) (x : HMap n)
    (H : Subgroup (GL m ℂ)) (y : HMap m) : Prop :=
  ∃ M : Match G H, M.left.hom.ker = Subgroup.center G ∧
    M.right.hom.ker = Subgroup.center H ∧
    M.left.push x ∈ realOrbit M.adj (M.right.push y)

variable {g : ℕ}

/-- Similitude of the standard alternating form. -/
def IsGSp (a : GL (Idx g) ℂ) : Prop :=
  ∃ c : ℂˣ, a.valᵀ * J (Fin g) ℂ * a.val = (c : ℂ) • J (Fin g) ℂ

/-- Hodge homomorphism matrix (homology convention) for complex structure T. -/
def hMatrix (T : Matrix n n ℂ) (s : Deligne) : Matrix n n ℂ :=
  (((s.1 : ℂ) + s.2) / 2) • 1 +
  (((s.1 : ℂ) - s.2) / (2 * Complex.I)) • T

/-- Hodge map for a Siegel point. -/
def symH (τ : Mat g) : HMap (Idx g) :=
  open scoped Classical in fun s =>
    if h : IsUnit (hMatrix (cx (C τ)) s) then h.unit else 1

abbrev symMT (τ : Mat g) : Subgroup (GL (Idx g) ℂ) := mt (symH τ)

/-- A map of data into a Siegel datum. The last condition says the projected
Hodge map gives a positive or negative compatible complex structure. -/
structure IntoSiegel (G : Subgroup (GL n ℂ)) (x : HMap n) where
  genus : ℕ
  hom : G →* GL (Idx genus) ℂ
  regular : Regular hom
  rat : RationalOn ℚ hom
  sim (a) : IsGSp (hom a)
  hodge : ∃ T : EndMat genus, (Valid T ∨ Valid (-T)) ∧
    ∀ s, (extendGL hom (x s)).val = hMatrix (cx T) s

/-- The datum embeds in a product of Siegel data. -/
def EmbedsSiegel (G : Subgroup (GL n ℂ)) (x : HMap n) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (f : ι → IntoSiegel G x),
    Function.Injective (fun a : G => fun i => (f i).hom a)

/-- Hypothesis of the jets theorem on the adjoint datum. -/
def AbelianLike (G : Subgroup (GL n ℂ)) (x : HMap n) : Prop :=
  ∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m)
    (H : Subgroup (GL m ℂ)) (y : HMap m),
    Datum H y ∧ SameAdjoint G x H y ∧ EmbedsSiegel H y

/-- The Lie slice: symplectic part of Lie H. Used for rational H. -/
def IsLieLoc (H : Subgroup (GL (Idx g) ℂ)) (D : Loc g) : Prop :=
  ∀ x : EndMat g, x ∈ D.L ↔ cx x ∈ lieOf H ∧ InfSp x

def emptyLieLoc (g : ℕ) : Loc g where
  L := ⊥
  bracket_closed := by simp
  infSp := by simp [InfSp]
  rational := by rw [eq_bot_iff, Submodule.span_le]; exact fun _ h => h.1

/-- Lie slice, specified by `IsLieLoc` (for rational H). -/
def lieLoc (H : Subgroup (GL (Idx g) ℂ)) : Loc g :=
  open scoped Classical in
  if h : ∃ D, IsLieLoc H D then h.choose else emptyLieLoc g

/-- A symplectic similitude group containing the Hodge morphism. -/
structure SymGroup (H : Subgroup (GL (Idx g) ℂ)) (τ : Mat g) : Prop where
  qred : QRed H
  sim (a) : a ∈ H → IsGSp a
  siegel : IsSiegel τ
  mem (s) : symH τ s ∈ H

/-- Choice of domain realization: match to a symplectic group at the point. -/
structure Realization (G : Subgroup (GL n ℂ)) (x : HMap n) (g : ℕ) where
  datum : Datum G x
  H : Subgroup (GL (Idx g) ℂ)
  base : Mat g
  sym : SymGroup H base
  M : Match G H
  fits : M.left.push x = M.right.push (symH base)

/-- Adapter for the domain. The identification always exists and is unique.
It goes from Siegel coordinates to the domain. -/
structure Adapter (G : Subgroup (GL n ℂ)) (x : HMap n) (g : ℕ)
    extends Realization G x g where
  ident : (loc (lieLoc H)) ≃ₜ domain G x
  ident_fits (t) : M.left.push (ident t).val = M.right.push (symH t.val)

variable {G H : Subgroup (GL n ℂ)} {x y z : HMap n}

abbrev Adapter.D (A : Adapter G x g) : Loc g := lieLoc A.H

/-! ### Elementary topology and conjugation -/

@[simp] lemma conjH_one (x : HMap n) : conjH 1 x = x := by funext; simp [conjH]

lemma conjH_mul (a b : GL n ℂ) (x : HMap n) :
    conjH (a * b) x = conjH a (conjH b x) := by funext; simp [conjH, mul_assoc]

@[simp] lemma conjH_inv_cancel (a : GL n ℂ) (x : HMap n) :
    conjH a⁻¹ (conjH a x) = x := by simp [← conjH_mul]

@[simp] lemma conjH_cancel_inv (a : GL n ℂ) (x : HMap n) :
    conjH a (conjH a⁻¹ x) = x := by simp [← conjH_mul]

lemma continuous_conjH (a : GL n ℂ) : Continuous (conjH a) := by
  unfold conjH
  fun_prop

lemma mem_realOrbit (G : Subgroup (GL n ℂ)) (x : HMap n) : x ∈ realOrbit G x :=
  ⟨1, G.one_mem, isRationalPoint_one, conjH_one x⟩

lemma realOrbit_symm (h : y ∈ realOrbit G x) : x ∈ realOrbit G y := by
  obtain ⟨a, ha, hrat, rfl⟩ := h
  exact ⟨_, G.inv_mem ha, hrat.inv, conjH_inv_cancel a x⟩

lemma realOrbit_trans (hy : y ∈ realOrbit G x) (hz : z ∈ realOrbit G y) : z ∈ realOrbit G x := by
  obtain ⟨a, ha, ha', rfl⟩ := hy
  obtain ⟨b, hb, hb', rfl⟩ := hz
  exact ⟨_, G.mul_mem hb ha, hb'.mul ha', conjH_mul b a x⟩

lemma realOrbit_eq (h : y ∈ realOrbit G x) : realOrbit G x = realOrbit G y :=
  Set.Subset.antisymm (fun _ => realOrbit_trans (realOrbit_symm h))
    fun _ => realOrbit_trans h

lemma realOrbit_mono (h : G ≤ H) : realOrbit G x ⊆ realOrbit H x := by
  rintro _ ⟨a, ha, ha', rfl⟩; exact ⟨_, h ha, ha', rfl⟩

lemma domain_subset : domain G x ⊆ realOrbit G x := connectedComponentIn_subset _ _

lemma mem_domain (G : Subgroup (GL n ℂ)) (x : HMap n) : x ∈ domain G x :=
  mem_connectedComponentIn (mem_realOrbit G x)

lemma domain_eq (hy : y ∈ domain G x) : domain G x = domain G y :=
  (connectedComponentIn_eq hy).trans (by rw [realOrbit_eq (domain_subset hy)]; rfl)

lemma domain_mono (h : G ≤ H) : domain G x ⊆ domain H x :=
  connectedComponentIn_mono _ (realOrbit_mono h)

def conjugateGroup (G : Subgroup (GL n ℂ)) (a : GL n ℂ) : Subgroup (GL n ℂ) :=
  G.map (MulAut.conj a)

lemma mem_conjugateGroup {a b : GL n ℂ} :
    b ∈ conjugateGroup G a ↔ ∃ u ∈ G, a * u * a⁻¹ = b := .rfl

lemma conjH_domain_mapsTo {a : GL n ℂ} (ha : IsRationalPoint ℝ a) (hle : conjugateGroup G a ≤ H) :
    Set.MapsTo (conjH a) (domain G x) (domain H (conjH a x)) := by
  apply Set.image_subset_iff.mp
  have hc : IsPreconnected (domain G x) := isPreconnected_connectedComponentIn
  refine (hc.image _ (continuous_conjH a).continuousOn).subset_connectedComponentIn
    (Set.mem_image_of_mem _ (mem_domain _ _)) ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨b, hb, hb', rfl⟩ := domain_subset hy
  exact ⟨_, hle (mem_conjugateGroup.mpr ⟨_, hb, rfl⟩), (ha.mul hb').mul ha.inv, by
    rw [conjH_mul, conjH_inv_cancel, conjH_mul]⟩

lemma conjugateGroup_le {a : GL n ℂ} (ha : a ∈ H) (h : G ≤ H) : conjugateGroup G a ≤ H := by
  rintro b h'
  obtain ⟨_, hu, rfl⟩ := mem_conjugateGroup.mp h'
  exact H.mul_mem (H.mul_mem ha (h hu)) (H.inv_mem ha)

lemma conjugateGroup_inv_le (G : Subgroup (GL n ℂ)) (a : GL n ℂ) :
    conjugateGroup (conjugateGroup G a) a⁻¹ ≤ G := by
  intro u hu
  obtain ⟨v, hv, rfl⟩ := mem_conjugateGroup.mp hu
  obtain ⟨w, hw, rfl⟩ := mem_conjugateGroup.mp hv
  simpa [mul_assoc]

lemma image_domain {a : GL n ℂ} (ha : IsRationalPoint ℝ a) :
    conjH a '' domain G x = domain (conjugateGroup G a) (conjH a x) := by
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr (conjH_domain_mapsTo ha le_rfl)) ?_
  intro z hz
  have := conjH_domain_mapsTo ha.inv (conjugateGroup_inv_le G a) hz
  rw [conjH_inv_cancel] at this
  exact ⟨_, this, conjH_cancel_inv _ _⟩

lemma conjH_bijOn {a : GL n ℂ} (ha : a ∈ G) (hr : IsRationalPoint ℝ a) :
    Set.BijOn (conjH a) (domain G x) (domain G (conjH a x)) := by
  refine ⟨conjH_domain_mapsTo hr (conjugateGroup_le ha le_rfl),
    (Function.LeftInverse.injective (conjH_inv_cancel a)).injOn, ?_⟩
  intro z hz
  have := conjH_domain_mapsTo hr.inv (conjugateGroup_le (G.inv_mem ha) le_rfl) hz
  rw [conjH_inv_cancel] at this
  exact ⟨_, this, conjH_cancel_inv _ _⟩

lemma conjH_bijOn_self {a : GL n ℂ} (ha : a ∈ G) (hr : IsRationalPoint ℝ a)
    (hy : y ∈ domain G x) (hy' : conjH a y ∈ domain G x) :
    Set.BijOn (conjH a) (domain G x) (domain G x) := by
  simpa only [← domain_eq hy', ← domain_eq hy] using conjH_bijOn (x := y) ha hr

lemma Datum.mt_le (d : Datum G x) : mt x ≤ G :=
  (zSubgroupClosureOver_le_iff d.qred.closed d.qred.rational).mpr
    (Set.range_subset_iff.mpr d.hodge.mem)

lemma SymGroup.mt_le {H : Subgroup (GL (Idx g) ℂ)} {τ} (s : SymGroup H τ) : symMT τ ≤ H :=
  (zSubgroupClosureOver_le_iff s.qred.closed s.qred.rational).mpr
    (Set.range_subset_iff.mpr s.mem)

lemma Subdatum.of_point (h : Subdatum G x H y) (hz : z ∈ domain H y) :
    z ∈ realOrbit G x :=
  realOrbit_trans h.point (realOrbit_mono h.le (domain_subset hz))

/-! ### Domain theory -/

def Adapter.pullback (A : Adapter G x g) (s : Set (HMap n)) : Set (Mat g) :=
  Subtype.val '' {t : loc A.D | (A.ident t).val ∈ s}

lemma Adapter.pullback_subset (A : Adapter G x g) (s : Set (HMap n)) :
    A.pullback s ⊆ loc A.D := by
  rintro _ ⟨t, _, rfl⟩; exact t.property

lemma Adapter.mem_pullback (A : Adapter G x g) (s : Set (HMap n)) (t : loc A.D) :
    t.val ∈ A.pullback s ↔ (A.ident t).val ∈ s := by
  constructor
  · rintro ⟨t', ht', ht⟩
    rwa [← Subtype.ext ht]
  · exact fun h => ⟨_, h, rfl⟩

lemma CentralProj.proj_coe {K : Subgroup (GL m ℂ)} (f : CentralProj G K) (a : G) :
    f.proj a.val = f.hom a := by simp [proj, extendGL, a.property]

/-- Interface to domain theory. Includes the identification of MT subdomains
and CM points in symplectic coordinates. -/
class Domains : Prop where
  datum_of {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)} {x y : HMap n}
      (d : Datum G x) (h : y ∈ realOrbit G x) : Datum G y
  datum_conj {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)} {x : HMap n}
      (d : Datum G x) {a : GL n ℂ} (h : IsRationalPoint ℚ a) :
      Datum (conjugateGroup G a) (conjH a x)
  abelianLike_of {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)} {x y : HMap n}
      (d : Datum G x) (s : AbelianLike G x) (h : y ∈ realOrbit G x) : AbelianLike G y
  torus_conj {n : Type} [Fintype n] [DecidableEq n] {x : HMap n} {a : GL n ℂ}
      (h : IsRationalPoint ℚ a) (t : IsTorus (mt x)) : IsTorus (mt (conjH a x))
  symH_val {g : ℕ} {τ : Mat g} (h : IsSiegel τ) (s) :
      (symH τ s).val = hMatrix (cx (C τ)) s
  symH_I {g : ℕ} {τ : Mat g} (h : IsSiegel τ) :
      (symH τ deligneI).val = cx (C τ)
  lieLoc_spec {g : ℕ} {H : Subgroup (GL (Idx g) ℂ)} (h : DefinedOver ℚ (H : Set (GL (Idx g) ℂ))) :
      IsLieLoc H (lieLoc H)
  sym_loc {g : ℕ} {H : Subgroup (GL (Idx g) ℂ)} {τ} (h : SymGroup H τ) :
      τ ∈ loc (lieLoc H)
  sym_of_loc {g : ℕ} {H : Subgroup (GL (Idx g) ℂ)} {τ z} (h : SymGroup H τ)
      (hz : z ∈ loc (lieLoc H)) : SymGroup H z
  sym_hodge {g : ℕ} {H : Subgroup (GL (Idx g) ℂ)} {τ} (h : SymGroup H τ) :
      HodgeMap H (symH τ)
  sym_transitive {g : ℕ} {H : Subgroup (GL (Idx g) ℂ)} {τ z} (h : SymGroup H τ)
      (hz : z ∈ loc (lieLoc H)) :
      ∃ a ∈ ⁅H, H⁆, IsRationalPoint ℝ a ∧ conjH a (symH τ) = symH z
  sym_domain {g : ℕ} {H : Subgroup (GL (Idx g) ℂ)} {τ} (h : SymGroup H τ) :
      symH '' loc (lieLoc H) = domain H (symH τ)
  sym_transport {g : ℕ} {H : Subgroup (GL (Idx g) ℂ)} {τ} (h : SymGroup H τ)
      {a} (ha : a ∈ ⁅H, H⁆) (hr : IsRationalPoint ℝ a) :
      ∃ z ∈ loc (lieLoc H), conjH a (symH τ) = symH z
  sym_der {g : ℕ} {H : Subgroup (GL (Idx g) ℂ)} {τ} (h : SymGroup H τ)
      {a} (ha : a ∈ ⁅H, H⁆) :
      a.valᵀ * J (Fin g) ℂ * a.val = J (Fin g) ℂ
  sym_mt {g : ℕ} {τ : Mat g} (h : IsSiegel τ) : SymGroup (symMT τ) τ
  cm {g : ℕ} {τ : Mat g} (h : IsSiegel τ) :
      IsCMPoint τ ↔ IsTorus (symMT τ)
  exists_realization {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)} {x}
      (d : Datum G x) (s : AbelianLike G x) : ∃ g, Nonempty (Realization G x g)
  full {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)} {x} {g}
      (r : Realization G x g) : ∃! A : Adapter G x g, A.toRealization = r
  ident_base {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}
      {x} {g} (A : Adapter G x g) (t : loc A.D) (ht : t.val = A.base) : (A.ident t).val = x
  transitive {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}
      {x} {g} (A : Adapter G x g) {y : HMap n} (hy : y ∈ domain G x) :
      ∃ a ∈ ⁅G, G⁆, IsRationalPoint ℝ a ∧ conjH a x = y
  ident_cm {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}
      {x} {g} (A : Adapter G x g) (t : loc A.D) :
      IsCMPoint t.val ↔ IsTorus (mt (A.ident t).val)
  ident_conj {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}
      {x} {g} (A : Adapter G x g) (t u : loc A.D)
      {a b} (ha : a ∈ G) (hb : b ∈ A.H)
      (hab : A.M.left.proj a = A.M.right.proj b) :
      conjH a (A.ident t).val = (A.ident u).val ↔ conjH b (symH t.val) = symH u.val
  ident_mt {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}
      {x} {g} (A : Adapter G x g) (t : loc A.D) :
      A.M.left.proj '' (mt (A.ident t).val : Set (GL n ℂ)) =
        A.M.right.proj '' (symMT t.val : Set (GL (Idx g) ℂ))
  ident_subdomain {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}
      {x} {g} (A : Adapter G x g) {H : Subgroup (GL n ℂ)} {y : HMap n}
      (d : Subdatum G x H y) (hy : y ∈ domain G x) :
      ∃ D : Loc g, A.pullback (domain H y) = loc D
  mt_subdatum {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}
      {x} {g} (A : Adapter G x g) {y : HMap n} (hy : y ∈ domain G x) :
      Subdatum G x (mt y) y
  ident_mt_domain {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}
      {x} {g} (A : Adapter G x g) (t : loc A.D) :
      A.pullback (domain (mt (A.ident t).val) (A.ident t).val) =
        loc (lieLoc (symMT t.val))

lemma Adapter.nonempty (A : Adapter G x g) : (loc A.D).Nonempty := by
  exact (A.ident.symm ⟨_, mem_domain G x⟩).property |> fun h => ⟨_, h⟩

variable [Domains]

lemma Datum.adapter (d : Datum G x) (s : AbelianLike G x) :
    ∃ g, Nonempty (Adapter G x g) := by
  obtain ⟨_, ⟨r⟩⟩ := Domains.exists_realization d s
  obtain ⟨A, _⟩ := (Domains.full r).exists
  exact ⟨_, ⟨A⟩⟩

lemma Adapter.datum_at (A : Adapter G x g) (t : loc A.D) :
    Datum G (A.ident t).val := Domains.datum_of A.datum (domain_subset (A.ident t).property)

lemma Adapter.sym_at (A : Adapter G x g) (t : loc A.D) : SymGroup A.H t.val :=
  Domains.sym_of_loc A.sym t.property

lemma Subdatum.conj (d : Subdatum G x H y) {a} (ha : a ∈ G) (hr : IsRationalPoint ℚ a) :
    Subdatum G x (conjugateGroup H a) (conjH a y) :=
  ⟨conjugateGroup_le ha d.le, Domains.datum_conj d.datum hr,
    realOrbit_trans d.point ⟨a, ha, hr.of_rat ℝ, rfl⟩⟩

lemma Subdatum.change (d : Subdatum G x H y) (hz : z ∈ domain H y) : Subdatum G x H z :=
  ⟨d.le, Domains.datum_of d.datum (domain_subset hz), d.of_point hz⟩

end OAI.NumberTheory.Transcendence.MixedTate.Jets
