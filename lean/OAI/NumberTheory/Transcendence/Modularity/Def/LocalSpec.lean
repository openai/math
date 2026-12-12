module

public import OAI.NumberTheory.Transcendence.Arith.LocalCoh.Defs
public import OAI.NumberTheory.Transcendence.Modularity.Galois


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Def.LocalEP

open Representation Module Filter Function
open scoped Topology
open Arith Arith.LocalCoh

open Matrix Arith.Local IsLocalRing

abbrev sl (A : Type) [CommRing A] :=
  LinearMap.ker (traceLinearMap (Fin 2) A A)

variable (p : Nat.Primes)
local notation "k" => ZMod p
variable {A : Type} [CommRing A] [Algebra (ZMod p) A]

/-- Adjoint representation. -/
def ad (r : GR (GQp p) A) : Representation k (GQp p) (sl A) where
  toFun g := ((LinearMap.mulLeftRight A ((r g).val,(r g)⁻¹.val) |>.restrict
    (p := sl A) (q := sl A)
    (fun x hx => (trace_units_conj (r g) x).trans hx)).restrictScalars k)
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_assoc]

lemma ad_apply (r : GR (GQp p) A) (g) (x) :
    (ad p r g x).val = (r g).val * x.val * (r g)⁻¹.val := rfl

/-- Relations for coinvariants after inverse cyclotomic twist. -/
def relations {M : Type} [AddCommGroup M] [Module k M]
    (μ : Representation k (GQp p) M) : Submodule k M :=
  Submodule.span k {y | ∃ g x, μ g x - (cycRed p g).val • x = y}

/-- Dimension formulas for Z¹ and H². -/
structure EP {M : Type} [AddCommGroup M] [Module k M]
    (μ : Representation k (GQp p) M) : Prop where
  finiteZ : Finite (Z μ)
  finiteH : Finite (H μ)
  dimH : finrank k (H μ) = finrank k (M ⧸ relations p μ)
  dimZ : finrank k (Z μ) = 2 * finrank k M + finrank k (H μ)

def inverseCyclo : Representation k (GQp p) k :=
  line (cycRed p)⁻¹

/-- Input for the wild ring argument. -/
class Theory : Prop where
  residual (p : Nat.Primes) (hp : p.val ≤ 5) (r : GR (GQp p) (ZMod p)) (hr : Continuous r) :
    EP p (ad p r)
  finite_ring (p : Nat.Primes) (hp : p.val ≤ 5)
    {A : Type} [CommRing A] [Algebra (ZMod p) A] [Finite A] [IsLocalRing A]
    (u : GR (GQp p) A) (hu : IsLocallyConstant u)
    (r : GR (GQp p) (ZMod p))
    (h : u.map (residue A) = r.map ((residue A).comp (algebraMap _ A))) :
    EP p (ad p u)
  inverse (p : Nat.Primes) (hp : p.val ≤ 5) :
    Finite (Z (inverseCyclo p)) ∧ finrank (ZMod p) (Z (inverseCyclo p)) ≤ 3

lemma ad_smul (r : GR (GQp p) A) (g) (a : A) (x) :
    ad p r g (a • x) = a • ad p r g x := by
  apply Subtype.ext
  simp [ad_apply]

lemma relations_smul (r : GR (GQp p) A) (a : A) {x} (hx : x ∈ relations p (ad p r)) :
    a • x ∈ relations p (ad p r) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,x,rfl⟩ := hx
    exact Submodule.subset_span ⟨g, a • x, by rw [smul_sub, ad_smul, smul_comm _ a]⟩
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add x y _ _ h j => rw [smul_add]; exact Submodule.add_mem _ h j
  | smul b x _ h => rw [smul_comm a]; exact Submodule.smul_mem _ _ h

lemma sl_dim [Finite A] :
    finrank k (sl A) = 3 * finrank k A := by
  have h := (traceLinearMap (Fin 2) k A).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr trace_surjective, Module.finrank_matrix, Fintype.card_fin,
    finrank_top] at h
  change finrank k A + finrank k (sl A) = _ at h
  omega

end OAI.NumberTheory.Transcendence.Modularity.Def.LocalEP
