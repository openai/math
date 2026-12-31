module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
public import OAI.NumberTheory.Langlands.AG.FiniteRoot

/-!
# Root-coordinate model interface

A finite-type model enclosing chosen functions, with a uniform
Frobenius index, étale in the raw coordinates off the special locus.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb

open _root_.CategoryTheory AG Space

open Wall

abbrev P (k : Type) [CommRing k] (ι : Type) := CommAlgCat.of k (MvPolynomial ι k)

section
variable {k : Type} [CommRing k] {ι : Type} {A : CommAlgCat.{0} k}

def var (i : ι) : P k ι := MvPolynomial.X i

def poly (v : ι → A) : P k ι ⟶ A :=
  CommAlgCat.ofHom (MvPolynomial.aeval v)

@[simp]
lemma poly_var (v : ι → A) (i : ι) : (poly v).hom (var i) = v i :=
  MvPolynomial.aeval_X ..

lemma poly_ext {a b : P k ι ⟶ A} (h : ∀ i, a.hom (var i) = b.hom (var i)) :
    a = b :=
  CommAlgCat.hom_ext (MvPolynomial.algHom_ext h)

def plane (k : Type) [CommRing k] (ι : Type) :
    Spec (P k ι) ⟶ AffSpace (pt k) ι :=
  ⟨fun (y : _ ⟶ _) => ((), fun i => y.hom (var i)), fun _ _ => rfl⟩

instance : IsIso (plane k ι) := by
  rw [Space.isIso_iff_bijective]
  intro B
  refine ⟨fun _ _ e => poly_ext (congrFun (congrArg Prod.snd e)), ?_⟩
  rintro ⟨_, v⟩
  exact ⟨poly v, Prod.ext rfl (funext (poly_var _))⟩
end

variable {G : Ground} {σ ρ : Type}

/-- A root-coordinate model without its geometric witnesses. -/
structure Root (D : Raw G σ ρ) where
  B : G.Alg
  e : ℕ
  raw : P G.k (I σ ρ) ⟶ B
  pre : ρ → B
  send : B ⟶ D.R
  fg : Algebra.FiniteType G.k B
  rooted : RootedIn G.p send
  reaches (i) : send.hom (pre i ^ G.p) = D.S i
  power (i) : send.hom (raw.hom (var i)) ^ (G.p ^ e) = join D.t D.w D.z i

namespace Root

variable {D : Raw G σ ρ} (M : Root D)

def q := G.p ^ M.e

lemma pos : 0 < M.q := pow_pos (Fact.out : G.p.Prime).pos _

def s := M.raw.hom (var none)

def u (i : σ) := M.raw.hom (var (some (.inl i)))

def v (i : ρ) := M.raw.hom (var (some (.inr i)))

def new (i : ρ) := M.pre i ^ G.p + M.s ^ M.q * M.v i

def adjusted : P G.k (I σ ρ) ⟶ M.B :=
  poly (join M.s M.u M.new)

lemma pow_s : M.send.hom M.s ^ M.q = D.t := M.power none

/-- Compatibility with raw meadow calibration. -/
structure FieldView (H : Geometry D) where
  proj : G.meadow (I σ ρ) ⟶ Spec (P G.k (I σ ρ))
  power : proj ≫ Spec.map (poly (fun i => var i ^ M.q)) ≫ plane G.k _ = G.meadowFlat _
  foot : H.U ⟶ Spec (AwayAlg M.s)
  over : IsPullback H.j foot (Spec.map M.send) (Spec.map (toAway M.s))
  square : IsPullback H.chart foot proj (Spec.map (M.raw ≫ toAway M.s))
  etale : Etale (Spec.map (M.raw ≫ toAway M.s))
  dense : Function.Injective (toAway M.s).hom

end Root

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
