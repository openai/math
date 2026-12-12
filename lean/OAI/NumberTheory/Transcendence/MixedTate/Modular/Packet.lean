module

public import OAI.NumberTheory.Transcendence.Groups.RSys.WeightDefs
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Extension
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform

/-!
# Modular generators (Paper four)

Here we describe:

* Packets, with systems in frames adapted to (i) the extension 0 → V → E → 1 → 0,
  (ii) the choices of lifts of 1: real-Frobenius-invariant lift on Betti side,
  F⁰ lift on de Rham side, (iii) real Frobenius eigenspaces (plus then minus).
  These data are of interest **under the additional hypothesis**
  that E is geometric.
  We require only some broad properties: the kernel has the right weight,
  and we have the regulator formula up to invertible algebraic matrix.
* Choice: a set of indices each with one such packet.
* A detailed witness for the kernel being the (twisted) modular homology.
  This uses the period-lattice description.
* The precise regulator normalization in the presence of that witness,
  following ML equations zeta-minus and zeta-positive.

Here ML is that citation of Paper four. Existence results, geometric conditions,
Nori motives etc. are elsewhere. Throughout, n = m+2.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

open Groups Matrix
open scoped ComplexConjugate MatrixGroups

/-- The Tate period. -/
def tau : ℂ := 2 * Real.pi * Complex.I

lemma tau_ne_zero : tau ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

/-- Weight of the kernel. -/
def wt (m : ℕ) : ℤ := -(2 * (m : ℤ) + 3)

namespace Orbit

variable (O : Orbit)

instance : DecidableEq O := Classical.typeDecidableEq _

/-- L-values on an orbit. -/
def L (m : ℕ) (f : O) : ℂ := f.val.L (m+2)

/-- Index for the kernel of the modular zeta extension, plus and minus.
The individual coordinates need not correspond to the coefficient embeddings:
we simply use them to index **rational** bases. -/
abbrev Ax := O ⊕ O

/-- Index for the whole extension. -/
abbrev ExtAx := O.Ax ⊕ Unit

/-- Real Frobenius in these coordinates. -/
def c : GL O.Ax ℂ := glSum (1, -1)

end Orbit

/-- Broad data of a modular zeta packet (geometricity to be imposed separately).
We specify only difference vector and kernel; the rest is given by the adapted-frame
conditions: see `Packet.E`. -/
structure Packet (O : Orbit) (m : ℕ) where
  /-- Kernel. -/
  V : HSys O.Ax
  /-- de Rham lift minus Betti lift, in Betti coordinates. -/
  u : O.Ax → ℂ
  pureWeight : V.PureWeight id (wt m)
  /-- Reality condition. -/
  cu : O.c.val *ᵥ u = conj ∘ u
  /-- The minus coordinates give the L-values after an invertible algebraic
  change of basis and a Tate factor. -/
  regulator : ∃ A : GL O ℂ, IsRationalPoint qbar A ∧
    A.val *ᵥ (u ∘ Sum.inr) = (tau ^ wt m) • (O.L m)

namespace Packet

variable {O : Orbit} {m : ℕ} (p : Packet O m)

/-- Plus coordinates (first half of u). -/
def plus (f : O) : ℂ := p.u (.inl f)

/-- Minus coordinates. -/
def minus (f : O) : ℂ := p.u (.inr f)

/-- Extension in adapted frames.
Thus P inverse (comparison de Rham to Betti) is the block upper triangular
matrix with V.P inverse and 1 on the diagonal and u above the diagonal.
Centering says the last column (u,1) has Hodge type (0,0).
This corresponds to the condition that the de Rham lift is in F⁰:
when F⁰ of the kernel vanishes (as in the modular case),
a lift in F⁰ must be this invariant lift. -/
def E : HSys O.ExtAx := p.V.centeredExtension p.u

lemma E_P_inv : p.E.P⁻¹ = glAffine p.V.P⁻¹ p.u := RSys.centeredExtension_P_inv ..

end Packet

/-- A (possibly partial) choice of packets. -/
structure Choice where
  S : Set (Orbit × ℕ)
  pkt (i : S) : Packet i.val.1 i.val.2

namespace Choice

variable (c : Choice)

/-- Choice on all the indices. -/
def Full : Prop := c.S = Set.univ

/-- Index for modular values, one slot per  (newform, n) in scope. -/
abbrev idx := Σ i : c.S, i.val.1.Member

/-- All the plus coordinates from this choice. -/
def plus (j : c.idx) : ℂ := (c.pkt j.1).plus j.2

/-- All the L-values in scope. -/
def L (j : c.idx) : ℂ := j.1.val.1.L j.1.val.2 j.2

/-- All modular values from this choice. -/
def coords : c.idx ⊕ c.idx → ℂ := Sum.elim c.plus c.L

end Choice

/-! ## Period-lattice description

For the pure system we are interested in H₁ of the modular factor, twisted by
m+1. If given by an abelian variety, this is like the standard period-lattice
description: realize rational homology as the rational span of vectors of
periods, integrating invariant holomorphic differentials. Here one uses
the orbit eigendifferentials ω_f = 2πi f dz, thus the lattice is the image
of homology of X₁(N), given explicitly using paths from i to γi.

Our witness asks for exactly this realization, together with some properties:

* compatibility with real Frobenius (ω_f goes to ω_bar(f), path conjugation
  z ↦ −conj z) and with Hodge type;
* coefficient plane decomposition (viewed via tests by these rows);
* for the model over ℚ, compatibility with that decomposition.

Throughout, the test by ω_f is in **untwisted** coordinates; we identify
Betti spaces after Tate twist via the standard Betti generator. -/

open CongruenceSubgroup

/-- Modular period lattice, rationalized. -/
def Orbit.lattice (O : Orbit) : Submodule ℚ (O → ℂ) :=
  Submodule.span ℚ {v | ∃ γ : SL(2, ℤ), γ ∈ Gamma1 O.level ∧ v = fun f => f.val.period γ}

/-- A matrix on one sign of homology detects rank-one factors indexed
by coefficient embeddings. -/
structure DetectsEmbeddings (O : Orbit) (s : Matrix O O ℂ) : Prop where
  inv : s.det ≠ 0
  proj (σ : Gal(ℂ/ℚ)) (f : O) :
    ∃ r : ℂ, r ≠ 0 ∧ ∀ i, σ (s f i) = r * s (O.gal σ f) i

/-- Type seen by holomorphic differentials. -/
def holType (m : ℕ) : ℤ × ℤ := (-((m : ℤ) + 2), -((m : ℤ) + 1))

abbrev conjGal : GalC := Complex.conjAe.toRingEquiv

/-- A detailed witness that V (geometricity separate) realizes twisted
modular homology in period-lattice presentation. -/
structure PureWitness (O : Orbit) (m : ℕ) (V : RSys ⊥ HT O.Ax) where
  /-- Test matrix for Betti homology: one row per ω_f. -/
  test : Matrix O O.Ax ℂ
  lattice : Set.range (fun v : O.Ax → ℚ => test *ᵥ fun j => (v j : ℂ)) =
    (O.lattice : Set (O → ℂ))
  real (f : O) : conj ∘ test f =
    ((-1 : ℂ) ^ (m+1)) • ((test * O.c.val) (O.bar f))
  hol (t : HT) : test * (V.T t).val = hodgeChar (holType m) t • test
  anti (t : HT) : (test * O.c.val) * (V.T t).val =
    hodgeChar (holType m).swap t • (test * O.c.val)
  splitPlus : DetectsEmbeddings O (test.submatrix id Sum.inl)
  splitMinus : DetectsEmbeddings O (test.submatrix id Sum.inr)
  jump_conj : V.jump conjGal = O.c
  jump_plane (σ : GalC) (f : O) (x : O.Ax → ℂ) :
    (test *ᵥ x) f = 0 → ((test * O.c.val) *ᵥ x) f = 0 →
    (test *ᵥ ((V.jump σ).val *ᵥ x)) f = 0 ∧
    ((test * O.c.val) *ᵥ ((V.jump σ).val *ᵥ x)) f = 0

namespace PureWitness

variable {O : Orbit} {m : ℕ} {V : RSys ⊥ HT O.Ax} (W : PureWitness O m V)

/-- Test matrix on de Rham homology. -/
def dR : Matrix O O.Ax ℂ := (tau ^ (m+1)) • (W.test * (V.P⁻¹).val)

/-- μ-model convention (q-expansion rationality). -/
def MuModel : Prop :=
  ∀ (σ : Gal(ℂ/ℚ)) (f : O) (j : O.Ax), σ (W.dR f j) = W.dR (O.gal σ f) j

/-- Convention for level point 1/N, obtained from μ-model convention by Fricke.
This is the convention we use to state the regulator formula. -/
def PointModel : Prop :=
  ∀ (σ : Gal(ℂ/ℚ)) (u : ℕ), (∀ z : ℂ, z ^ O.level = 1 → σ z = z ^ u) →
    ∀ (f : O) (j : O.Ax),
      σ (W.dR f j) = ((O.gal σ f).val.eps u)⁻¹ * W.dR (O.gal σ f) j

end PureWitness

/-! ## Exact normalization -/

/-- Regulator factor in the f-plane, in ML normalization.
Equivalently L'(f,-m)/(-τ) by the functional equation. -/
def Newform.regulator (f : Newform) (m : ℕ) : ℂ :=
  f.w * m.factorial * (m+1).factorial * (f.level : ℂ) ^ (m+1) *
    tau ^ wt m * f.bar.L (m+2)

namespace PureWitness

variable {O : Orbit} {m : ℕ} {V : RSys ⊥ HT O.Ax} (W : PureWitness O m V)

/-- Tests on the minus eigenspace. -/
def testMinus : Matrix O O ℂ := W.test.submatrix id Sum.inr

/-- The coordinates x give a minus generator: rational, with nonvanishing
component on each plane. -/
def MinusGenerator (x : O → ℂ) : Prop :=
  IsRationalPoint ℚ x ∧ ∀ f : O, (W.testMinus *ᵥ x) f ≠ 0

/-- Exact ML regulator formula, with point-model convention. -/
def ExactFormula (x : O → ℂ) (u : O.Ax → ℂ) : Prop :=
  ∀ f : O, (W.testMinus *ᵥ (u ∘ Sum.inr)) f =
    f.val.regulator m * (W.testMinus *ᵥ x) f

end PureWitness

/-! ## Basic lemmas -/

namespace Orbit

variable (O : Orbit)

lemma c_mulVec (x : O.Ax → ℂ) :
    O.c.val *ᵥ x = Sum.elim (x ∘ Sum.inl) (-(x ∘ Sum.inr)) := by
  rw [c, glSum_val, Units.val_one, Units.val_neg, Units.val_one]
  have e : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) :=
    funext fun i => by cases i <;> rfl
  nth_rw 1 [e]
  rw [fromBlocks_mulVec_sumElim_diag, one_mulVec, neg_mulVec, one_mulVec]

lemma c_mulVec_inl (x : O.Ax → ℂ) (i : O) : (O.c.val *ᵥ x) (.inl i) = x (.inl i) := by
  rw [c_mulVec]; rfl

lemma c_mulVec_inr (x : O.Ax → ℂ) (i : O) : (O.c.val *ᵥ x) (.inr i) = -x (.inr i) := by
  rw [c_mulVec]; rfl

lemma bar_L [GaloisTheory] (m : ℕ) (f : O) :
    O.L m (O.bar f) = conj (O.L m f) := by
  rw [L, bar_val, Newform.bar_L]; rfl

end Orbit

namespace Packet

variable {O : Orbit} {m : ℕ} (p : Packet O m)

lemma conj_plus (f : O) : conj (p.plus f) = p.plus f :=
  (congrFun p.cu (.inl f)).symm.trans (O.c_mulVec_inl _ _)

lemma conj_minus (f : O) : conj (p.minus f) = -(p.minus f) :=
  (congrFun p.cu (.inr f)).symm.trans (O.c_mulVec_inr _ _)

end Packet

namespace Choice

/-- Empty choice. -/
def empty : Choice where
  S := ∅
  pkt i := False.elim i.property

/-- Choice from a family of packets. -/
def all (p : ∀ O m, Packet O m) : Choice where
  S := Set.univ
  pkt i := p i.val.1 i.val.2

variable (c : Choice)

lemma conj_plus (j : c.idx) : conj (c.plus j) = c.plus j :=
  Packet.conj_plus ..

def bar : Equiv.Perm c.idx := Equiv.sigmaCongrRight (fun i => i.val.1.bar)

lemma bar_L [GaloisTheory] (j : c.idx) :
    c.L (c.bar j) = conj (c.L j) := Orbit.bar_L ..

def barCoords : Equiv.Perm (c.idx ⊕ c.idx) := Equiv.sumCongr (Equiv.refl _) c.bar

lemma coords_barCoords [GaloisTheory] (i : c.idx ⊕ c.idx) :
    c.coords (c.barCoords i) = conj (c.coords i) := by
  cases i with
  | inl i => exact (c.conj_plus i).symm
  | inr i => exact c.bar_L i

def indexOf (f : Newform) (m : ℕ) (h : (f.orbit, m) ∈ c.S) : c.idx :=
  ⟨⟨_, h⟩, ⟨f, rfl⟩⟩

lemma indexOf_self (j : c.idx) :
    ∃ h, c.indexOf j.2.val j.1.val.2 h = j := by
  rcases j with ⟨⟨⟨O, m⟩, hm⟩, ⟨f, hf⟩⟩
  change f.orbit = O at hf
  subst O
  exact ⟨hm, rfl⟩

variable {c}

lemma Full.mem (h : c.Full) (i : Orbit × ℕ) : i ∈ c.S := h.symm ▸ Set.mem_univ i

/-- For full choices, reindex modular values by newform and m-direction directly. -/
def Full.indexEquiv (h : c.Full) : Newform × ℕ ≃ c.idx where
  toFun p := c.indexOf p.1 p.2 (h.mem _)
  invFun j := (j.2.val, j.1.val.2)
  left_inv _ := rfl
  right_inv j := (c.indexOf_self j).choose_spec

lemma Full.L_indexEquiv (h : c.Full) (f : Newform) (m : ℕ) :
    c.L (h.indexEquiv (f, m)) = f.L (m+2) := rfl

end Choice
end OAI.NumberTheory.Transcendence.MixedTate.Modular
