module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.LayerAd
public import OAI.NumberTheory.Transcendence.MumfordTate.J.CoverSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.J.OrbitSpec
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RepresentationTheory.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.Layer

open Matrix Groups

variable {n : Type} [DecidableEq n] [Fintype n]

section
variable {R S : Type} [CommRing R] [CommRing S]

abbrev Eqn (n R : Type) [CommRing R] :=
  MvPolynomial (Bool × n × n) R

def atGL (f : Eqn n R) (x : GL n R) : R :=
  MvPolynomial.eval (glEntries x) f

lemma atGL_map (φ : R →+* S) (f : Eqn n R) (x : GL n R) :
    atGL (MvPolynomial.map φ f) (GeneralLinearGroup.map φ x) = φ (atGL f x) := by
  rw [atGL, glEntries_map]
  exact (MvPolynomial.map_eval ..).symm

def entry (i : Bool × n × n) : Matrix n n R →ₗ[R] R :=
  if i.1 then - Matrix.entryLinearMap _ _ i.2.1 i.2.2 else
    Matrix.entryLinearMap _ _ i.2.1 i.2.2

omit [Fintype n] [DecidableEq n] in
lemma entry_apply (i : Bool × n × n) (U : Matrix n n R) :
    entry i U = if i.1 then - U i.2.1 i.2.2 else U i.2.1 i.2.2 := by
  unfold entry
  split <;> rfl

omit [Fintype n] [DecidableEq n] in
lemma entry_map (φ : R →+* S) (i) (U : Matrix n n R) :
    entry i (U.map φ) = φ (entry i U) := by simp [entry_apply, apply_ite φ]

def lin (f : Eqn n R) : Matrix n n R →ₗ[R] R :=
  ∑ i, atGL (MvPolynomial.pderiv i f) 1 • entry i

lemma lin_apply (f : Eqn n R) (U : Matrix n n R) :
    lin f U = ∑ i, atGL (MvPolynomial.pderiv i f) 1 * entry i U := by
  simp [lin,LinearMap.sum_apply]

lemma lin_map (φ : R →+* S) (f : Eqn n R) (U : Matrix n n R) :
    lin (MvPolynomial.map φ f) (U.map φ) = φ (lin f U) := by
  rw [lin_apply, lin_apply, map_sum, ← map_one (GeneralLinearGroup.map (n := n) φ)]
  simp only [MvPolynomial.pderiv_map, atGL_map, entry_map, map_mul]

lemma lin_C (c : R) : lin (n := n) (MvPolynomial.C c) = 0 := by
  simp [lin,atGL]

lemma lin_X (j) : lin (n := n) (R := R) (MvPolynomial.X j) = entry j := by
  rw [lin, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [atGL]
  · intro i _ h
    simp [atGL,MvPolynomial.pderiv_X,Pi.single_eq_of_ne h.symm]

lemma lin_add (f g : Eqn n R) : lin (f + g) = lin f + lin g := by
  simp [lin,atGL,add_smul,Finset.sum_add_distrib]

lemma lin_mul (f g : Eqn n R) (U : Matrix n n R) :
    lin (f * g) U = lin f U * atGL g 1 + atGL f 1 * lin g U := by
  simp only [lin_apply,MvPolynomial.pderiv_mul,atGL,map_add,map_mul,
    Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

def tangent {a : Type} (eqns : a → Eqn n R) : Submodule R (Matrix n n R) :=
  ⨅ j, (lin (eqns j)).ker

lemma mem_tangent {a : Type} (eqns : a → Eqn n R) (U) :
    U ∈ tangent eqns ↔ ∀ j, lin (eqns j) U = 0 := by rw [tangent, Submodule.mem_iInf]; rfl

def weightSum {a : Type} [Fintype a] (c : a → R) (wt : a → ℤ) : R :=
  ∑ i, c i * (wt i : R)

lemma weightSum_map {a : Type} [Fintype a] (φ : R →+* S) (c : a → R) (wt : a → ℤ) :
    weightSum (φ ∘ c) wt = φ (weightSum c wt) := by simp [weightSum]

def dsum {a : Type} [Fintype a] (χ : a → Eqn n R) (c : a → R) :
    Matrix n n R →ₗ[R] R :=
  ∑ i, c i • lin (χ i)

lemma dsum_apply {a : Type} [Fintype a] (χ : a → Eqn n R) (c : a → R) (U) :
    dsum χ c U = ∑ i, c i * lin (χ i) U := by simp [dsum,LinearMap.sum_apply]

lemma dsum_map {a : Type} [Fintype a] (φ : R →+* S) (χ : a → Eqn n R) (c : a → R) (U) :
    dsum (fun i => MvPolynomial.map φ (χ i)) (φ ∘ c) (U.map φ) = φ (dsum χ c U) := by
  simp [dsum_apply,lin_map]

end

variable {k : Type} [Field k]
  {S : Set (GL n k)} {L W : Submodule k (Matrix n n k)}

def Stable (S : Set (GL n k)) (L : Submodule k (Matrix n n k)) : Prop :=
  ∀ x ∈ S, ∀ U ∈ L, adj x U ∈ L

def PowersCommute (B : ℕ) (S : Set (GL n k)) (L W : Submodule k (Matrix n n k)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ U ∈ L, adj (x^B * y^B) U - adj (y^B * x^B) U ∈ W

def ClosedBrackets (L W : Submodule k (Matrix n n k)) : Prop :=
  ∀ X ∈ W, ∀ Y ∈ L, X * Y - Y * X ∈ W

variable {r a m : ℕ}

def Detected (wt : Fin r → Fin m → ℤ) (χ : Fin m → Eqn n k)
    (W : Submodule k (Matrix n n k)) : Prop :=
  ∃ c : Fin m → k, (∀ U ∈ W, dsum χ c U = 0) ∧ ∃ j, weightSum c (wt j) ≠ 0

def Char (G : Model n) (f : Eqn n k) : Prop :=
  atGL f 1 = 1 ∧ ∀ x ∈ G.pts k, ∀ y ∈ G.pts k, atGL f (x*y) = atGL f x * atGL f y

lemma Char.ne {G : Model n} {f : Eqn n k} (hf : Char G f) (hg : G.IsGroup k)
    {x : GL n k} (hx : x ∈ G.pts k) : atGL f x ≠ 0 :=
  left_ne_zero_of_mul_eq_one <| by rw [← hf.2 _ hx _ (hg.inv_mem hx), mul_inv_cancel, hf.1]

def Detection (B : ℕ) (S : Set (GL n k)) (wt : Fin r → Fin m → ℤ)
    (χ : Fin m → Eqn n k) (L : Submodule k (Matrix n n k)) : Prop :=
  ∀ W ≤ L, Stable S W →
    ClosedBrackets L W ∧ (PowersCommute B S L W → W ≠ L → Detected wt χ W)

/-- Algebraic certificate for generation detected via the labeled weights.

`B` is an exponent in the commuting-powers criterion (we'll use a
Jordan bound); `d` is the expected Lie-algebra dimension. -/
@[mk_iff]
structure Cert (G : Model n) (ν : Fin r → Cochar n k) (B d : ℕ)
    (wt : Fin r → Fin m → ℤ)
    (eqns : Fin a → Eqn n k) (χ : Fin m → Eqn n k) : Prop where
  isGroup : G.IsGroup k
  mem : ∀ j t, (ν j).hom t ∈ G.pts k
  equations : ∀ i, ∀ x ∈ G.pts k, atGL (eqns i) x = 0
  char : ∀ i, Char G (χ i)
  weight : ∀ j i t, atGL (χ i) ((ν j).hom t) = (t ^ wt j i).val
  stable : Stable (G.pts k) (tangent eqns)
  rank : Module.finrank k (tangent eqns) = d
  detection : Detection B (G.pts k) wt χ (tangent eqns)

class CertExistence : Prop where
  exists_cert {n : Type} [DecidableEq n] [Fintype n]
      {G : Model n} {μ : Cochar n qbar} {r B : ℕ}
      {l : Fin r → Cochar n qbar}
      (hg : Generating G μ) (hl : IsOrbit μ l) (hB : 0 < B) :
    ∃ d a m wt eqns χ, Cert (a := a) (m := m)
      G (fun j => (l j).base ℂ) B d wt eqns χ

/-! ## Quotient action -/

lemma Stable.mono (h : Stable S L) {T} (hle : T ⊆ S) : Stable T L :=
  fun x hx => h x (hle hx)

variable {H : Subgroup (GL n k)}
  (hl : Stable H L) (hw : Stable H W)

local notation "V" => (L ⧸ W.submoduleOf L)

def subrep (hl : Stable H L) : Representation k H L :=
  Representation.subrepresentation (adj.comp H.subtype) L (fun g _ hu => hl _ g.prop _ hu)

def qAdj (hl : Stable H L) (hw : Stable H W) : H →* V ≃ₗ[k] V :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv k V).toMonoidHom.comp
    ((subrep hl).quotient (W.submoduleOf L) (fun g _ hu => hw _ g.prop _ hu)).asGroupHom

lemma qAdj_mk (g : H) (U : L) :
    qAdj hl hw g (Submodule.Quotient.mk U) =
      Submodule.Quotient.mk (⟨adj g.val U.val, hl _ g.prop _ U.prop⟩ : L) := rfl

lemma qAdj_eq (g h : H) :
    qAdj hl hw g = qAdj hl hw h ↔
    ∀ U ∈ L, adj g.val U - adj h.val U ∈ W := by
  rw [DFunLike.ext_iff, (W.submoduleOf L).mkQ_surjective.forall, Subtype.forall]
  exact forall_congr' fun U => forall_congr' fun hu =>
    (Submodule.Quotient.eq _)

lemma qAdj_one (g : H) :
    qAdj hl hw g = 1 ↔ ∀ U ∈ L, adj g.val U - U ∈ W := by
  rw [← map_one (qAdj hl hw), qAdj_eq]
  simp

lemma powersCommute_iff (B : ℕ) :
    PowersCommute B H L W ↔ ∀ x y : H, Commute (qAdj hl hw x ^ B) (qAdj hl hw y ^ B) := by
  simp only [Commute, SemiconjBy, ← map_pow, ← map_mul, qAdj_eq, Subtype.forall]
  rfl

end OAI.NumberTheory.Transcendence.MumfordTate.J.Layer
