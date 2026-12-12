module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalJets.ResidueFields
public import Mathlib.Algebra.MvPolynomial.Degrees
import OAI.NumberTheory.Transcendence.Arith.Diophantine.Ultra

/-!
# Specializing sequences and polynomial coefficients

A sequence specializes at a place if its ultrafilter germ belongs to the
place's domain. A polynomial sequence specializes when its coefficients do.
A uniform total degree bound lets the coefficient lifts use a finite set of
monomials.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalJets
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags RZ Filter

variable {ι F : Type*} {u : Ultrafilter ι} [Field F] (p : Place (UltraGerm u ℂ) F)

/-- UltraGerm maps through the place as indicated. -/
def MapsSeq (z : ι → ℂ) (a : F) : Prop := p.Maps (seqGerm u z) a

namespace MapsSeq

lemma zero : MapsSeq p (fun _ => 0) 0 := p.zero

lemma one : MapsSeq p (fun _ => 1) 1 := p.one

variable {p} {z w : ι → ℂ} {a b : F}

lemma maps (h : MapsSeq p z a) : p.Maps (seqGerm u z) a := h

lemma unique (h : MapsSeq p z a) (k : MapsSeq p z b) : a = b := h.maps.unique k

lemma mem (h : MapsSeq p z a) : seqGerm u z ∈ p.dom := h.maps.mem

lemma of_mem (h : seqGerm u z ∈ p.dom) : ∃ a, MapsSeq p z a :=
  (p.mem_dom).mp h

lemma congr (h : MapsSeq p z a) (e : z =ᶠ[u] w) : MapsSeq p w a := by
  have ee : seqGerm u z = seqGerm u w := Germ.coe_eq.mpr e
  unfold MapsSeq
  exact ee ▸ h.maps

lemma neg (h : MapsSeq p z a) : MapsSeq p (fun i => -z i) (-a) := h.maps.neg

lemma add (h : MapsSeq p z a) (k : MapsSeq p w b) :
    MapsSeq p (fun i => z i + w i) (a + b) := h.maps.add k.maps

lemma sub (h : MapsSeq p z a) (k : MapsSeq p w b) :
    MapsSeq p (fun i => z i - w i) (a - b) := h.maps.sub k.maps

lemma mul (h : MapsSeq p z a) (k : MapsSeq p w b) :
    MapsSeq p (fun i => z i * w i) (a * b) := h.maps.mul k.maps

lemma pow (h : MapsSeq p z a) (n : ℕ) :
    MapsSeq p (fun i => z i ^ n) (a ^ n) := h.maps.pow n

lemma inv (h : MapsSeq p z a) (ha : a ≠ 0) :
    MapsSeq p (fun i => (z i)⁻¹) a⁻¹ := h.maps.inv ha

lemma of_distance (h : MapsSeq p z a) (k : MapsSeq p (fun i => w i - z i) 0) :
    MapsSeq p w a := maps_of_difference _ h.maps k.maps

lemma ne_zero (h : MapsSeq p z a) (hz : ∀ᶠ i in u, z i ≠ 0)
    (hm : seqGerm u (fun i => (z i)⁻¹) ∈ p.dom) : a ≠ 0 := by
  refine nonzero_of_inv_mem _ h.maps (fun e => ?_) hm
  have ez : z =ᶠ[u] fun _ => 0 := Germ.coe_eq.mp e
  obtain ⟨_, hne, eqn⟩ := (hz.and ez).exists
  exact hne eqn

end MapsSeq

/-- Sequences whose germs belong to the domain of the place. -/
def sequenceRing : Subring (ι → ℂ) :=
  p.dom.toSubring.comap (Germ.coeRingHom _)

lemma mem_sequenceRing {z : ι → ℂ} : z ∈ sequenceRing p ↔ seqGerm u z ∈ p.dom := Iff.rfl

/-- Evaluation at an index on the ring of sequences. -/
def sequenceEval (i : ι) : sequenceRing p →+* ℂ :=
  (Pi.evalRingHom _ i).comp (sequenceRing p).subtype

/-- Take the residue of the germ of a sequence. -/
def sequenceResidue : sequenceRing p →+* F :=
  p.toHom.comp (((Germ.coeRingHom _).comp (sequenceRing p).subtype).codRestrict p.dom fun z => z.property)

lemma maps_sequenceResidue (z : sequenceRing p) : MapsSeq p (fun i => sequenceEval p i z) (sequenceResidue p z) :=
  p.maps_eval z.property

lemma sequenceEval_ext {x y : sequenceRing p} (h : ∀ i, sequenceEval p i x = sequenceEval p i y) : x = y :=
  Subtype.ext (funext h)

/-- For constructions needing rational scalars; use locally as required. -/
@[implicit_reducible] def sequenceAlgebra [CharZero F] : Algebra ℚ (sequenceRing p) := by
  refine ((algebraMap ℚ (ι → ℂ)).codRestrict (sequenceRing p) (fun q => ?_)).toAlgebra
  have e : seqGerm u (algebraMap ℚ (ι → ℂ) q) = q :=
    map_ratCast (constGerm u (A := ℂ)) q
  rw [mem_sequenceRing, e]
  exact (maps_ratCast p q).mem

variable {p} {J σ : Type*}

lemma MapsSeq.lift {z : ι → ℂ} {a : F} (h : MapsSeq p z a) :
    ∃ x, z = (fun i => sequenceEval p i x) ∧ a = sequenceResidue p x := by
  let x : sequenceRing p := ⟨z, h.mem⟩
  exact ⟨x, rfl, h.unique (maps_sequenceResidue p x)⟩

lemma MapsSeq.lift_family {z : ι → J → ℂ} {a : J → F}
    (h : ∀ j, MapsSeq p (fun i => z i j) (a j)) :
    ∃ x, z = (fun i => sequenceEval p i ∘ x) ∧ a = sequenceResidue p ∘ x := by
  let x (j : J) : sequenceRing p := ⟨_, (h j).mem⟩
  exact ⟨x, rfl, funext fun j => (h j).unique (maps_sequenceResidue p (x j))⟩

lemma maps_matrixResidue (p : Place (UltraGerm u ℂ) F) (X : Matrix J σ (sequenceRing p)) :
    MapsMat p (matrixGerm u (fun i => X.map (sequenceEval p i))) (X.map (sequenceResidue p)) :=
  fun j k => maps_sequenceResidue p (X j k)

open MvPolynomial

/-- Coefficientwise. -/
def MapsPolySeq (p : Place (UltraGerm u ℂ) F) (f : ι → MvPolynomial σ ℂ)
    (g : MvPolynomial σ F) : Prop :=
  ∀ d, MapsSeq p (fun i => (f i).coeff d) (g.coeff d)

lemma maps_polynomialResidue (p : Place (UltraGerm u ℂ) F) (P : MvPolynomial σ (sequenceRing p)) :
    MapsPolySeq p (fun i => P.map (sequenceEval p i)) (P.map (sequenceResidue p)) := by
  intro d
  simp only [coeff_map]
  exact maps_sequenceResidue p _

namespace MapsPolySeq

variable {f : ι → MvPolynomial σ ℂ} {g g' : MvPolynomial σ F} {n : ℕ}

lemma unique (h : MapsPolySeq p f g) (k : MapsPolySeq p f g') : g = g' :=
  MvPolynomial.ext _ _ fun d => (h d).unique (k d)

variable [Finite σ]

lemma together (hf : ∀ i, (f i).totalDegree ≤ n)
    (hc : ∀ d, seqGerm u (fun i => (f i).coeff d) ∈ p.dom) :
    ∃ P : MvPolynomial σ (sequenceRing p), P.totalDegree ≤ n ∧ f = fun i => P.map (sequenceEval p i) := by
  obtain ⟨P, hd, he⟩ := exists_map_family (sequenceEval p) f n hf fun d =>
    ⟨⟨_, hc d⟩, fun _ => rfl⟩
  exact ⟨P, hd, (funext he).symm⟩

lemma lift (h : MapsPolySeq p f g) (hf : ∀ i, (f i).totalDegree ≤ n) :
    ∃ P : MvPolynomial σ (sequenceRing p), P.totalDegree ≤ n ∧
      f = (fun i => P.map (sequenceEval p i)) ∧ g = P.map (sequenceResidue p) := by
  obtain ⟨P, hd, rfl⟩ := together hf (fun d => (h d).mem)
  exact ⟨P, hd, rfl, h.unique (maps_polynomialResidue p P)⟩

lemma totalDegree (h : MapsPolySeq p f g) (hf : ∀ i, (f i).totalDegree ≤ n) :
    g.totalDegree ≤ n := by
  obtain ⟨P, hd, -, rfl⟩ := h.lift hf
  exact (Arith.td_map_le _ _).trans hd

lemma of_mem (hf : ∀ i, (f i).totalDegree ≤ n)
    (hc : ∀ d, seqGerm u (fun i => (f i).coeff d) ∈ p.dom) :
    ∃ g, MapsPolySeq p f g := by
  obtain ⟨P, -, rfl⟩ := together hf hc
  exact ⟨_, maps_polynomialResidue p P⟩

end MapsPolySeq

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalJets
