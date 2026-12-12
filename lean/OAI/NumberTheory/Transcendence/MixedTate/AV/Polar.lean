module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.AV
public import OAI.NumberTheory.Transcendence.MixedTate.AV.ExtExp

/-!
# Polarizations and semiabelian construction: interfaces

Two stronger variants of Riemann forms: one with Weil pairing
compatibility for division points; one with de Rham compatibility
for periods in universal vector extensions.

Also a construction input for semi-abelian groups used in a Jacobian
argument.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

section Division

variable {S : Scheme.{0}} {A : AGp S} {s : S.pt ℂ}

/-- The n-division point of a period. -/
def divide (n : ℕ) (v : A.lattice s) : A.pt s :=
  A.exp s ((n : ℂ)⁻¹ • v.val)

/-- Cyclotomic value. -/
def Riemann.cyclo (P : A.Riemann s) (n : ℕ) (v w : A.lattice s) : ℂ :=
  Complex.exp (P.intForm v w * (tatePeriod / n))

/-- Weil pairing Galois compatibilty (for complex automorphisms
fixing the complex point of the base). -/
def Riemann.Weil (P : A.Riemann s) : Prop :=
  ∀ (σ : ℂ ≃+* ℂ) (e : s.map σ.toRingHom = s) (n : ℕ) (_ : 0 < n)
    (v w v' w' : A.lattice s),
    A.map σ.toRingHom e (divide n v) = divide n v' →
    A.map σ.toRingHom e (divide n w) = divide n w' →
    σ (P.cyclo n v w) = P.cyclo n v' w'

end Division

variable {k : Type} [Field k] {A : AGp (Sp k)} {s : (Sp k).pt ℂ}

/-- De Rham pairing over k on a vector extension E. -/
structure DRPair (P : A.Riemann s) (E : A.VecExt) where
  form : E.total.Lie s →ₗ[ℂ] E.total.Lie s →ₗ[ℂ] ℂ
  alt (v : E.total.Lie s) : form v v = 0
  defined (v w : E.total.ratLie) :
    form (E.total.extend s v) (E.total.extend s w) ∈ Set.range s.toRingHom
  period (v w : E.total.latticeQ s) :
    form v w = tatePeriod * P.form (E.p.d s v) (E.p.d s w)

lemma DRPair.liftQ [ExpTheory] {P : A.Riemann s} {E : A.VecExt} (B : DRPair P E)
    (v w : A.latticeQ s) :
    B.form (E.liftQ s v) (E.liftQ s w) = tatePeriod * P.ratForm v w := by
  rw [B.period, E.d_liftQ, E.d_liftQ, ← P.ratForm_cast, Complex.ofReal_ratCast]

class WeilTheory : Prop where
  exists_weil {k : Type} [Field k] {A : AGp (Sp k)} (h : A.AbVar) (s : (Sp k).pt ℂ) :
    ∃ P : A.Riemann s, P.Weil

class PairTheory : Prop where
  exists_pair {k : Type} [Field k] {A : AGp (Sp k)} (h : A.AbVar) (s : (Sp k).pt ℂ) :
    ∃ P : A.Riemann s, ∀ E : A.VecExt, E.Universal → Nonempty (DRPair P E)

export WeilTheory (exists_weil)
export PairTheory (exists_pair)

/-! ### Building a semiabelian extension with prescribed periods -/

section Semi
variable {S : Scheme.{0}} {T : AGp S} {x : S.pt ℂ}

/-- After a choice of Lie coordinate `t`, an extension by Gm can
encode a real-linear map `θ`: its lattice has a period above each `v`
with last coordinate `θ(v)`. -/
structure SemiLift (c : T.TorusCoords Unit) (B : AGp S) (θ : B.Lie x →ₗ[ℝ] ℂ) where
  G : AGp S
  i : T ⟶ G
  p : G ⟶ B
  seq : Extension i p
  e : G.Lie x ≃ₗ[ℂ] B.Lie x × ℂ
  proj (v) : (e v).1 = p.d x v
  tor (v) : e (i.d x v) = (0,c.lie x v ())
  period (v : B.Lie x) (hv : v ∈ B.lattice x) :
    e.symm (v, θ v) ∈ G.lattice x

class SemiLiftTheory : Prop where
  exists_semiLift {B T : AGp (Sp ℂ)} (h : B.AbVar) (c : T.TorusCoords Unit)
      (θ : B.ratLie →ₗ[ℝ] ℂ) :
    Nonempty (SemiLift c B θ)
export SemiLiftTheory (exists_semiLift)

namespace SemiLift
variable {c : T.TorusCoords Unit} {B : AGp S} {θ : B.Lie x →ₗ[ℝ] ℂ}
  (L : SemiLift c B θ)

def semiData (h : B.AbVar) : L.G.SemiData :=
  ⟨B, T, L.i, L.p, h, c.isTorus, L.seq⟩

@[simp] lemma p_symm (v : B.Lie x) (a : ℂ) :
    L.p.d x (L.e.symm (v,a)) = v := by rw [← L.proj]; simp

lemma periodQ (v : B.Lie x) (hv : v ∈ B.latticeQ x) :
    L.e.symm (v,θ v) ∈ L.G.latticeQ x := by
  obtain ⟨n,hn,hnv⟩ := mem_latticeQ.mp hv
  refine mem_latticeQ.mpr ⟨n,hn,?_⟩
  rw [← map_nsmul]
  simpa only [map_nsmul, Prod.smul_mk] using L.period _ hnv

lemma periodQ_add_rat [ExpTheory] (v : B.Lie x) (hv : v ∈ B.latticeQ x) (q : ℚ) :
    L.e.symm (v,θ v + q * tatePeriod) ∈ L.G.latticeQ x := by
  have : L.e.symm (0, tatePeriod) ∈ L.G.latticeQ x := by
    have hv := d_lattice L.i _ (c.lattice x (fun _ => 1)).property
    apply lattice_le_latticeQ
    nth_rw 1 [← L.e.symm_apply_apply (L.i.d _ _)] at hv
    simpa [L.tor] using hv
  rw [show (v, θ v + q * tatePeriod) = (v,θ v) + q • ((0 : B.Lie x),tatePeriod) by
      simp [Rat.smul_def], map_add, map_rat_smul]
  exact add_mem (L.periodQ _ hv) (Submodule.smul_mem _ _ this)

end SemiLift
end Semi

end OAI.NumberTheory.Transcendence.AGp
