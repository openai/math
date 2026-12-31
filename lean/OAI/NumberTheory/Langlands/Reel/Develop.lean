module

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import OAI.NumberTheory.Langlands.Stock
public import OAI.NumberTheory.Langlands.Reel.Baths

/-!
# Tint printing
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Reel

open ArithmeticGeometry.Langlands RepresentationTheory.Langlands
open Set _root_.Filter Multiplicative

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [Stabilizers K]

def Scans (p : Nat.Primes) (t : ℝ) (g : K) : Prop :=
  ∃ x : PlacePt K, x.rational = (FinPlace.ratEquiv.symm p : Place ℚ) ∧
    (ofAdd t,g) ∈ x.D

lemma Scans.inv {p t} {g : K} (h : Scans p t g) : Scans p (-t) g⁻¹ :=
  let ⟨x,r,d⟩ := h
  ⟨x,r,x.D.inv_mem d⟩

lemma Scans.conj {p t} {g : K} (h : Scans p t g) (l : K) :
    Scans p t (l*g*l⁻¹) := by
  obtain ⟨x,r,d⟩ := h
  let z : TimeGroup K := (1,l)
  refine ⟨z • x, (x.rational_smul z).trans r,?_⟩
  change (ofAdd t,g) • x = x at d
  change _ • _ = _
  rw [show (ofAdd t,l*g*l⁻¹) = z*(ofAdd t,g)*z⁻¹ by ext <;> simp [z]]
  rw [mul_smul,inv_smul_smul,mul_smul,d]

lemma scans (O : Origins K) (p) : Scans p (logPrime p) (O.lift p) := by
  refine ⟨_,O.rational p,?_⟩
  have t := (O.point p).displacement_mem
  rw [O.rational, Place.period, FinPlace.q_rat,show (FinPlace.ratEquiv.symm p).p = p from
    FinPlace.ratEquiv.apply_symm_apply p] at t
  exact t

variable {n ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ} {D : Hub}
    {S : OpenSubgroup (AbsGal ℚ)}
    {X : FRep (QpBar ℓ) S} {P : Param (galMask K S)} {w : ℤ}

/-- Matrix model of the mask representation in integral coordinates. -/
def Models (j : Port D ι) (X : FRep (QpBar ℓ) S)
    (m : MatRep (integers D.K) S (Fin n)) : Prop :=
  ∃ b : Module.Basis (Fin n) (QpBar ℓ) X,
    ∀ g, X.toMatrix b g = (m g).map j.int

def ink (m : MatRep (integers D.K) S (Fin n)) : Ink D S where
  ι := Fin n
  mat := m

variable {j : Port D ι} {m : MatRep (integers D.K) S (Fin n)}

lemma Models.poly (h : Models j X m) (g) :
    (m g).charpoly.map j.int = X.charpoly g := by
  obtain ⟨b,e⟩ := h
  rw [← Matrix.charpoly_map, ← e,FRep.toMatrix_apply,LinearMap.charpoly_toMatrix];rfl


lemma Models.quiet (h : Models j X m) (r : Matched ι w X P) :
    ∀ᶠ p in cofinite, (ink m).Quiet K p := by
  obtain ⟨b,e⟩ := h
  filter_upwards [r.unram] with p hp x hx g hg
  obtain ⟨q,u⟩ := hp x hx g hg
  refine ⟨q, ?_⟩
  change m _ = 1
  suffices z : (m ⟨_,q⟩).map j.int = (m 1).map j.int by
    rw [← map_one m]
    exact Matrix.map_injective j.int_injective z
  rw [← e,← e,FRep.toMatrix_apply,FRep.toMatrix_apply,u,map_one X.ρ]

variable {C : Reel K}

structure Printed (τ : C.Tint D n) (w : ℤ) (P : Param (galMask K S))
    (m : MatRep (integers D.K) S (Fin n)) : Prop where
  wt : τ.w = w
  char (k : galMask K S) : (τ.T (C.base.proj k)).trace = P.char k
  red (k) (g : S) : τ.V k ((C.F k).proj g) = (m g).map (Word.mk k)

/-- Printing one slot. Choose requested number field, cost, good primes
and base first. At any width and packet recording the slot matrix, apply. -/
def Develops (ι : QpBar ℓ ≃+* ℂ) (n : ℕ) (w : ℤ) (X : FRep (QpBar ℓ) S)
    (P : Param (galMask K S)) (E : IntermediateField ℚ (QpBar ℓ)) (d : ℕ)
    (s : Set Nat.Primes) (q : LieQuotient K) : Prop :=
  ∀ {D} (j : Port D ι) {m : MatRep (integers D.K) S (Fin n)},

    (E : Set _) ⊆ range j.num → Models j X m →
    ∀ (C : Reel K) {O}, C.Reads S → C.Realizes O →
      (∀ k, (ink m).Hit k (C.F k)) → C.good ⊆ s → q ≤ C.base →
      ∃ τ : C.Tint D n, Printed τ w P m ∧ ∀ d' ≥ d, τ.Valid d'

omit [Stabilizers K] in
private lemma color (r : C.Reads S) (k) (h : (ink m).Hit k (C.F k)) :
    ∃ V : C.A k → Matrix (Fin n) (Fin n) (D.W k),
      (∀ g : S, V ((C.F k).proj g) = (m g).map (Word.mk k)) ∧
      V 1 = 1 ∧
      (∀ a, C.dye k a ≠ 1 → V a = 0) ∧
      ∀ a, C.dye k a = 1 → ∀ b, V (a*b) = V a * V b := by
  obtain ⟨V,e,z⟩ := descend (fun g : S => (C.F k).proj g) (m.map (Word.mk k)) h
  have z' a (ha : C.dye k a ≠ 1) : V a = 0 := by
    refine z a ?_
    rintro ⟨g,rfl⟩
    exact ha ((r.dye ..).mpr g.property)
  refine ⟨V,e,by simpa using e 1, z', fun a ha b => ?_⟩
  by_cases hb : C.dye k b = 1
  · obtain ⟨g,rfl⟩ := r.dye_surj k ha
    obtain ⟨g',rfl⟩ := r.dye_surj k hb
    rw [e g,e g',← map_mul,← map_mul]
    exact e (g*g')
  rw [z' b hb,z' _ (by simpa [ha] using hb),mul_zero]

theorem Matched.develop (h : Matched ι w X P) (dim : X.dim = n) :
    ∃ E : IntermediateField ℚ (QpBar ℓ), FiniteDimensional ℚ E ∧
      ∃ d s q, s ∈ cofinite ∧ Develops ι n w X P E d s q := by
  obtain ⟨q,neg⟩ := exists_negative P (h.dim.trans dim) h.simple
  obtain ⟨E,fd,b,s⟩ := h.frobs
  refine ⟨E,fd,w.natAbs+1+b*n,_,q,s, ?_⟩
  intro D j m e model C O r rz hit good base
  obtain ⟨T,t⟩ := neg C base r
  choose V red one zero mul using fun k => color r k (hit k)
  let τ : C.Tint D n := ⟨w,T,V⟩
  refine ⟨τ,⟨rfl,t.1,red⟩,fun d cost => ?_⟩
  have M {p} (hp : p ∈ C.split) k {z} (hz : |z| = logPrime p) {g}
      (a : C.paint (C.base.proj g) = 1) (h : Scans p z g) :
      τ.Match d p z k ((C.q k).proj g) := by
    obtain ⟨x,r',s'⟩ := h
    let y : galMask K S := ⟨g, (r.paint g).mp a⟩
    let v := galMask.gal K S y

    exact match_of_agrees (x := y) j e r t (m v) (model.poly v) (red k v) dim
      (by omega : b*n ≤ d) (good hp.1 x r' z hz y s')
  have z p (hp : p ∈ C.split) g :
      C.paint (C.base.proj (g*C.lift p*g⁻¹)) = 1 ∧
      Scans p (logPrime p) (g*C.lift p*g⁻¹) :=
    ⟨by simpa [phiBase] using hp.2, by rw [rz.lift]; exact (scans O p).conj g⟩
  refine {
    toArch := t.2 _ rfl
    budget := (by change w.natAbs < _; omega)
    V_one := one, V_zero := fun k => zero k _, V_mul := fun k => mul k _
    forward := ?_, backward := ?_
  }
  · intro p hp k l
    obtain ⟨g,rfl⟩ := (C.q k).proj_surjective l
    obtain ⟨a,b⟩ := z p hp g
    simpa [phi] using M hp k (abs_of_pos (logPrime_pos p)) a b
  · intro p hp k l
    obtain ⟨g,rfl⟩ := (C.q k).proj_surjective l
    obtain ⟨a,b⟩ := z p hp g
    simpa [phi] using M hp k (by rw [abs_neg, abs_of_pos (logPrime_pos p)])
      (by rw [map_inv,map_inv,a,inv_one]) b.inv

end OAI.NumberTheory.Langlands.Reel
