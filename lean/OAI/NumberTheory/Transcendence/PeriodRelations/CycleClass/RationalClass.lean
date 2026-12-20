module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Cohomology
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.ChernCharacter
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.PrimeCycle
public import OAI.NumberTheory.Transcendence.Geo.Proj.Ample
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension

import OAI.NumberTheory.Transcendence.Geo.Proj.Projective


@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

universe u
variable {k : Type}

def SQP [CommRing k] (X : SchFT k) : Prop :=
  Smooth X.π ∧ IsQuasiProjective X.π

section

variable [CommRing k]

lemma SP.sqp {X : SchFT k} (hx : SP X) : SQP X := by
  have := hx.2
  exact ⟨hx.1, IsProjective.isQuasiProjective _⟩

variable {R : Type} [CommRing R] {H : Coh.{u} k R} {c : H.C1}

lemma Coh.BundleFormula.splitting (h : H.BundleFormula c SP) : H.Splitting c SP where
  toBundleFormula := h
  qp hx := (SP.sqp hx).2
  stable {X} hx {Y} f _ _ := by
    have := hx.1
    have := hx.2
    unfold SP; rw [← f.over]
    exact ⟨inferInstance, inferInstance⟩

lemma Coh.BundleFormula.splitting' (h : H.BundleFormula c SQP) : H.Splitting c SQP where
  toBundleFormula := h
  qp hx := hx.2
  stable {X} hx {Y} f _ _ := by
    have := hx.1
    have := hx.2
    have := IsProjective.isQuasiProjective f.hom
    unfold SQP; rw [← f.over]
    exact ⟨inferInstance, inferInstance⟩

end

variable [Field k]

section

variable (X : SchFT k)

/-- Codimension of a point. -/
def cod (x : X.X) : ℕ := (Order.coheight x).toNat

lemma coheight_eq (x : X.X) : Order.coheight x = cod X x :=
  (ENat.natCast_toNat (X.π.coheight_lt_top x).ne).symm

end

namespace Coh

variable {E : Type} [Field E] (H : Coh.{u} k E) (c : H.C1)

/-- Cycle class map (in a theory on smooth projectives, with
characteristic-zero coefficients, twists trivialized). -/
def cycle : H.Cl := fun X r => (H.ch c X r).comp (K0.cycle X r)

lemma cycle_prime (X : SchFT k) (r : ℕ) (x : X.X) (h : Order.coheight x = r) :
    H.cycle c X r (.prime x h) = H.ch c X r (K0.prime x) :=
  congrArg (H.ch c X r) (K0.cycle_prime X r x h)

lemma cycle_eq (X : SchFT k) (r : ℕ) (Z) :
    H.cycle c X r Z = H.ch c X r (K0.cycle X r Z) := rfl

def totalCycle (X : SchFT k) (r : ℕ) : X.Cycles r →+ H.Total X :=
  (H.incl X _).toAddMonoidHom.comp (H.cycle c X r)

/-- Class of an integral closed subscheme in total cohomology. -/
def prime (X : SchFT k) (x : X.X) : H.Total X :=
  H.totalCycle c X _ (.prime x (coheight_eq X x))

lemma incl_cycle (X : SchFT k) (r : ℕ) (Z) :
    H.incl X _ (H.cycle c X r Z) = H.totalCycle c X r Z := rfl

lemma totalCycle_prime (X : SchFT k) (r : ℕ) (x : X.X) (h : Order.coheight x = r) :
    H.totalCycle c X r (.prime x h) = H.prime c X x := by
  obtain rfl : r = cod X x := by exact_mod_cast h.symm.trans (coheight_eq X x)
  rfl

lemma incl_cycle_prime (X : SchFT k) (r : ℕ) (x : X.X) (h : Order.coheight x = r) :
    H.incl X _ (H.cycle c X r (.prime x h)) = H.prime c X x :=
  H.totalCycle_prime c X r x h

lemma prime_eq_ch (X : SchFT k) (x : X.X) {r : ℕ} (h : Order.coheight x = r) :
    H.prime c X x = H.incl X _ (H.ch c X r (K0.prime x)) := by
  rw [← H.incl_cycle_prime c X r x h, cycle_prime]

lemma totalCycle_mem_alg (X : SchFT k) (r : ℕ) (Z) :
    H.totalCycle c X r Z ∈ H.alg (H.cycle c) X :=
  incl_mem_alg (H.cl_mem_classes _ _ _ _)

lemma prime_mem_alg (X : SchFT k) (x : X.X) :
    H.prime c X x ∈ H.alg (H.cycle c) X :=
  H.totalCycle_mem_alg c X _ _

/-- Line class in total cohomology. -/
def cTotal (X : SchFT k) (L : X.X.Line) : H.Total X :=
  H.incl X 2 (c X L)

/-- Cycle structural package, including exact degrees in the proper push
formula. These push maps are defined by Poincaré duality, using the
trace `tr`. See `Theory`. -/
structure Strong (tr : H.Trace) : Prop extends H.Theory c (H.cycle c) tr where
  /-- Exact push. Here `residueDegree` is 0 if image dimension drops. -/
  push_prime {X Y : SchFT k} (hx : SP X) (hy : SP Y) (f : X ⟶ Y) (x : X.X) :
    H.push tr f (H.prime c X x) =
      f.hom.residueDegree x • H.prime c Y (f.hom x)
  /-- Compatibility of codimension with Chern character. -/
  ch_low {X : SchFT k} (hx : SP X) (x : X.X) (r : ℕ) (hr : r < cod X x) :
    H.ch c X r (K0.prime x) = 0
  /-- All Chern characters are algebraic. -/
  ch_classes {X : SchFT k} (hx : SP X) (r : ℕ) (e : K0 X.X) :
    H.ch c X r e ∈ H.classes (H.cycle c) X r

  fundamental {X : SchFT k} (hx : SP X) (r : ℕ) (I : X.X.IdealSheafData)
      (hI : X.CodimGE r I.support) :
    H.cycle c X r (X.fundamental r I) = H.ch c X r (K0.closed I)
  unit_prime {X : SchFT k} (hx : SP X) (x : X.X) (h : ∀ y : X.X, y ≤ x) :
    H.prime c X x = 1
  trace_prime {X : SchFT k} (hx : SP X) (x : X.X) (closed : IsClosed ({x} : Set X.X)) :
    tr X (H.prime c X x) = 1
  prime_ne_zero {X : SchFT k} (hx : SP X) (x : X.X) : H.prime c X x ≠ 0
  hyper_pow {X : SchFT k} (hx : SP X) (conn : ConnectedSpace X.X)
      {d : ℕ} (hd : SmoothOfRelativeDimension d X.π)
      (L : X.X.Line) (hL : L.IsVeryAmple X.π) :
    ∃ n : ℕ, 0 < n ∧ tr X (H.cTotal c X L ^ d) = (n : E)
  hyper_mix {X : SchFT k} (hx : SP X) (conn : ConnectedSpace X.X)
      {d : ℕ} (hd : SmoothOfRelativeDimension d X.π)
      (L : X.X.Line) (hL : L.IsVeryAmple X.π)
      {ι : Type} [Finite ι] (f : X.X ⟶ PSpace ι)
      (hf : ¬∃ g : Sp k ⟶ PSpace ι, f = X.π ≫ g) :
    ∃ n : ℕ, 0 < n ∧ tr X (H.cTotal c X (f.lineMap (PSpace.O1 ι)) *
      H.cTotal c X L ^ (d-1)) = (n : E)

open Classical in
def canonicalTrace : H.Trace :=
  if h : ∃ tr, H.Strong c tr then h.choose else fun _ => 0

lemma strong_canonical {t} (h : H.Strong c t) :
    H.Strong c (H.canonicalTrace c) := by
  have ht := Exists.intro t h
  rw [canonicalTrace, dite_eq_left ht]
  exact ht.choose_spec

/-- Inputs for the abstract construction. Weak support purity is
formulated just in terms of restriction kernels. We need Künneth
with one projective factor. -/
structure Oriented : Prop extends H.BundleFormula c SQP where
  h0 {X : SchFT k} (hx : SP X) (conn : ConnectedSpace X.X) :
    Bijective (fun a : E => a • H.one X)
  kunneth {X Y Z : SchFT k} (hx : SP X) (hy : SQP Y)
      (f : Z ⟶ X) (g : Z ⟶ Y) (sq : IsPullback f.hom g.hom X.π Y.π) :
    Bijective (H.cross f g)
  ample {X : SchFT k} (hx : SP X) (conn : ConnectedSpace X.X)
      {d : ℕ} (hd : SmoothOfRelativeDimension d X.π) :
    ∃ L : X.X.Line, L.IsVeryAmple X.π ∧ H.cTotal c X L ^ d ≠ 0
  purity {X U : SchFT k} (hx : SP X) (x : X.X) (j : U ⟶ X)
      (hj : IsOpenImmersion j.hom) (hr : Set.range j.hom = (closure {x})ᶜ) :
    (∀ i : ℤ, i < 2*cod X x → Injective (H.pull j i)) ∧
    Module.rank E (LinearMap.ker (H.pull j (2*cod X x))) ≤ 1

  annihilate {X Z U : SchFT k} (hx : SQP X) (hz : SQP Z)
      (i : Z ⟶ X) (j : U ⟶ X)
      (hi : IsClosedImmersion i.hom) (hj : IsOpenImmersion j.hom)
      (hr : Set.range j.hom = (Set.range i.hom)ᶜ)
      {r s : ℤ} (a : H.g X r) (b : H.g X s)
      (ha : H.pull i r a = 0) (hb : H.pull j s b = 0) :
    H.cup X rfl a b = 0

end Coh

class CycleThm : Prop where
  strong {k E : Type} [Field k] [IsAlgClosed k] [Field E] [CharZero E]
      (H : Coh.{u} k E) (c : H.C1) (o : H.Oriented c) :
    H.Strong c (H.canonicalTrace c)

lemma Coh.Oriented.strong [IsAlgClosed k] {E : Type} [Field E] [CharZero E]
    [CycleThm.{u}] {H : Coh.{u} k E} {c : H.C1} (o : H.Oriented c) :
    H.Strong c (H.canonicalTrace c) :=
  CycleThm.strong H c o

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
