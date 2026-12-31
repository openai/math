module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Orders.Law

/-! # Restriction and enlargement of divisor tests -/

@[expose] public section

noncomputable section

open CategoryTheory OAI.NumberTheory.Langlands.FundamentalCurve.Sites

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Orders

variable {k : Type} [CommRing k] {D : Display k} {P : Type} {L : Orders D P}
variable {s t r : L.S} {p q : P} {X Y Z : D.Test}

variable (L) in
lemma pull_pull (s : L.S) (f : X ⟶ Y) (g : Y ⟶ Z) :
    L.pull s g ≫ L.pull s f = L.pull s (f ≫ g) := by
  unfold pull
  erw [Reg.pullO_pullO]
  apply Reg.congr_pullO
  rw [baseMap_comp]; rfl

variable (L) in
lemma pull_id (s : L.S) (X : D.Test) : L.pull s (𝟙 X) = 𝟙 _ := by
  unfold pull
  generalize_proofs h
  revert h
  rw [baseMap_id, unop_id]
  intro h
  rw [Reg.pullO_id, Reg.resO_refl]

variable (L) in
lemma inc_pull (s : L.S) (f : X ⟶ Y) :
    L.inc s Y ≫ L.pull s f = (baseMap f).unop ≫ L.inc s X :=
  Reg.inc_pullO _ _

variable (L) in
lemma val_pull (s : L.S) (f : X ⟶ Y) (x : L.O s Y) :
    Reg.val (L.pull s f x) = (L.patch s).pull f (Reg.val x) := rfl

lemma Bound.pull [Zero P] {x : L.O s Y} (hx : L.Bound s p Y x) (f : X ⟶ Y) :
    L.Bound s p X (L.pull s f x) := by
  refine ⟨hx.fit, ?_⟩
  rw [val_pull]
  exact hx.mult.pull f

lemma Gate.pull {g : Y.base.unop} (hg : L.Gate s p Y g) (f : X ⟶ Y) :
    L.Gate s p X ((baseMap f).unop g) where
  fit := hg.fit
  mem := by
    have := (L.ideal s p).pull_mem f hg.mem
    rw [Display.Patch.pull_algebraMap] at this
    exact this
  small := by
    rw [← (L.patch s).map f]
    exact preim_mono _ hg.small
  large := by
    obtain ⟨t, ht⟩ := hg.large
    use t
    rw [← (L.patch t).map f]
    exact preim_mono _ ht

variable [AddCommGroup P] [Module ℝ P] {N : ℝ} {e : P}

lemma Test.pull {u : (L.O s Y)ˣ} (hu : L.Test s Y N p e u) (f : X ⟶ Y) :
    L.Test s X N p e (unitsMap (L.pull s f) u) where
  fit := hu.fit
  fit_err := hu.fit_err
  pos := hu.pos.pull f
  neg := by
    rw [← map_inv]
    exact hu.neg.pull f

variable [Lattice P] [L.Law]

variable (L) in
lemma patch_anti : Antitone L.patch := Law.patch_anti

variable (L) in
/-- Restriction of sections when enlarging the support. -/
abbrev res (h : s ≤ t) (X : D.Test) : L.O s X ⟶ L.O t X :=
  Reg.resO (L.patch_anti h X)

variable (L) in
lemma pull_res (h : s ≤ t) (f : X ⟶ Y) :
    L.pull s f ≫ L.res h X = L.res h Y ≫ L.pull t f := by
  unfold pull res
  erw [Reg.pullO_resO, Reg.resO_pullO]

variable (L) in
lemma res_res (h : s ≤ t) (h' : t ≤ r) (X : D.Test) :
    L.res h X ≫ L.res h' X = L.res (h.trans h') X :=
  Reg.resO_resO _ _

variable (L) in
lemma inc_res (h : s ≤ t) (X : D.Test) :
    L.inc s X ≫ L.res h X = L.inc t X :=
  Reg.inc_resO _

lemma Bound.res {x : L.O s X} (hx : L.Bound s p X x) (h : s ≤ t) :
    L.Bound t p X (L.res h X x) := by
  refine ⟨hx.fit.mono h, ?_⟩
  have := (hx.mult.image (L.patch_anti h)).mul_right (L.M t)
  rw [Law.enlarge h Fits.zero, Law.enlarge h hx.fit] at this
  exact this

lemma Test.res {u : (L.O s X)ˣ} (hu : L.Test s X N p e u) (h : s ≤ t) :
    L.Test t X N p e (unitsMap (L.res h X) u) where
  fit := hu.fit.mono h
  fit_err := hu.fit_err.mono h
  pos := hu.pos.res h
  neg := by
    rw [← map_inv]
    exact hu.neg.res h


variable {D' : Display k} {P' : Type} [AddCommGroup P'] [Module ℝ P'] {L' : Orders D' P'}
variable {F : DisplayMap D' D} {φ : P →ₗ[ℝ] P'} {t : L'.S} {X : D'.Test}

namespace Transports

variable (a : L.Transports L' F φ s t)

/-- Ring map for transport. -/
abbrev map (X : D'.Test) : L.O s (F.obj X) ⟶ L'.O t X :=
  Reg.resO (a.patch X)

lemma M_eq :
    ((L.M s).restrict F).image a.patch * L'.M t = L'.M t := by
  simpa only [map_zero] using a.ideal Fits.zero

lemma bound {x : L.O s (F.obj X)} (hx : L.Bound s p (F.obj X) x) :
    L'.Bound t (φ p) X (a.map X x) := by
  refine ⟨a.fit hx.fit, ?_⟩
  have := ((hx.mult.restrict F).image a.patch).mul_right (L'.M t)
  rw [a.M_eq, a.ideal hx.fit] at this
  exact this

lemma test {u : (L.O s (F.obj X))ˣ} (hu : L.Test s (F.obj X) N p e u) :
    L'.Test t X N (φ p) (φ e) (unitsMap (a.map X) u) where
  fit := a.fit hu.fit
  fit_err := a.fit hu.fit_err
  pos := by
    rw [← map_sub, ← map_smul]
    exact a.bound hu.pos
  neg := by
    rw [← map_inv, ← map_neg, ← map_sub, ← map_smul]
    exact a.bound hu.neg


omit [L.Law] [Lattice P] in
include a in
lemma enlarge [Lattice P'] [L'.Law] {t' : L'.S} (h : t ≤ t') :
    L.Transports L' F φ s t' where
  fit hp := (a.fit hp).mono h
  patch := (L'.patch_anti h).trans a.patch
  ideal hp := by
    conv => rhs; rw [← Law.enlarge h (a.fit hp), ← a.ideal hp]
    rw [Frac.image_mul, Frac.image_image, mul_assoc, Law.enlarge h Fits.zero]

end Transports

end OAI.NumberTheory.Langlands.HeckeLFunctions.Orders

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Orders

variable {k : Type} [CommRing k] {D : Display k} {P : Type} {L : Orders D P}
variable {s t r : L.S} {p q : P} {X Y Z : D.Test}

open PrimeSpectrum

/-- Denominators. Under `Law` exactly the elements invertible on an allowed deletion. -/
inductive Denom (L : Orders D P) (X : D.Test) : X.base.unop → Prop
  | basic {x : X.base.unop} {s} : (L.patch s).on X ≤ basicOpen x → Denom L X x
  | mul {x y} : Denom L X x → Denom L X y → Denom L X (x * y)
  | dvd {x y} : x ∣ y → Denom L X y → Denom L X x

lemma Denom.one : L.Denom X 1 :=
  .basic (s := ⊥) (by simp)

/-- Saturated submonoid of denominators. -/
def denom (L : Orders D P) (X : D.Test) : Submonoid X.base.unop where
  carrier := {x | L.Denom X x}
  one_mem' := .one
  mul_mem' := .mul

lemma mem_denom {x} : x ∈ L.denom X ↔ L.Denom X x := Iff.rfl

lemma Gate.denom {g} (h : L.Gate s p X g) : L.Denom X g :=
  h.large.elim fun _ hg => .basic hg

lemma Denom.pow {x} (hx : L.Denom X x) (n : ℕ) : L.Denom X (x ^ n) :=
  (L.denom X).pow_mem hx n


lemma Denom.pull {x} (hx : L.Denom Y x) (f : X ⟶ Y) :
    L.Denom X ((baseMap f).unop x) := by
  change L.Denom X (coeff (baseMap f) x)
  induction hx with
  | @basic x s hs =>
    apply basic (s := s)
    rw [← (L.patch s).map f]
    exact preim_mono _ hs
  | mul _ _ ih ih' =>
    rw [map_mul]
    exact .mul ih ih'
  | dvd h _ ih => exact .dvd (map_dvd _ h) ih

variable [AddCommGroup P] [Module ℝ P] [Lattice P]

lemma Comparable.denom {D' : Display k} {P' : Type}
    [AddCommGroup P'] [Module ℝ P'] [Lattice P'] {L' : Orders D' P'}
    {F : DisplayMap D' D} {φ : P →ₗ[ℝ] P'} (h : L.Comparable L' F φ)
    {X : D'.Test} {x} (hx : L.Denom (F.obj X) x) :
    L'.Denom X x := by
  induction hx with
  | @basic x s hs =>
    obtain ⟨t, ht⟩ := h.transports s
    exact .basic ((ht.patch X).trans hs)
  | mul _ _ ih ih' => exact .mul ih ih'
  | dvd h _ ih => exact .dvd h ih

variable [L.Law]

lemma Denom.exists_support {x} (hx : L.Denom X x) :
    ∃ s, (L.patch s).on X ≤ basicOpen x := by
  induction hx with
  | basic hs => exact ⟨_, hs⟩
  | mul _ _ ih ih' =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := ih'
    rw [basicOpen_mul]
    exact ⟨s ⊔ t, le_inf ((L.patch_anti le_sup_left X).trans hs)
      ((L.patch_anti le_sup_right X).trans ht)⟩
  | dvd h _ ih =>
    obtain ⟨_, rfl⟩ := h
    obtain ⟨s, hs⟩ := ih
    exact ⟨s, hs.trans (basicOpen_mul_le_left _ _)⟩

lemma Gates.del (h : L.Gates) (s : L.S) (Y : D.Test) :
    ∃ g, L.Denom Y g ∧ basicOpen g ≤ (L.patch s).on Y := by
  obtain ⟨g, hg⟩ := h Y s 0 .zero le_rfl
  exact ⟨_, hg.denom, hg.small⟩

lemma Gates.exact (h : L.Gates) (f : X ⟶ Y) {x} (hx : L.Denom X x) :
    ∃ y, L.Denom Y y ∧ x ∣ (baseMap f).unop y := by
  obtain ⟨s, hs⟩ := hx.exists_support
  obtain ⟨g, hg, hg'⟩ := h.del s Y
  have : basicOpen (coeff (baseMap f) g) ≤ basicOpen x := by
    rw [← (L.patch s).map f] at hs
    exact (preim_mono _ hg').trans hs
  rw [basicOpen_le_basicOpen_iff, Ideal.mem_radical_iff] at this
  obtain ⟨n, hn⟩ := this
  rw [Ideal.mem_span_singleton, ← map_pow] at hn
  exact ⟨_, hg.pow n, hn⟩

lemma lands_basic {R S : CommAlgCat.{0} k} (f : R ⟶ S) {x : R}
    (hx : IsUnit (f x)) :
    Reg.Lands f (basicOpen x) := by
  obtain ⟨y, hy⟩ := (isUnit_iff_exists_inv.mp hx)
  change ⊤ ≤ basicOpen (f x)
  exact le_trans (by rw [hy, basicOpen_one]) (basicOpen_mul_le_left (f x) y)

lemma Gates.lands (h : L.Gates) (s : L.S) {R : CommAlgCat.{0} k} (f : X.base.unop ⟶ R)
    (hf : ∀ x, L.Denom X x → IsUnit (f x)) :
    Reg.Lands f ((L.patch s).on X) := by
  obtain ⟨g, hg, hg'⟩ := h.del s X
  exact (lands_basic f (hf g hg)).trans (preim_mono _ hg')

end OAI.NumberTheory.Langlands.HeckeLFunctions.Orders
