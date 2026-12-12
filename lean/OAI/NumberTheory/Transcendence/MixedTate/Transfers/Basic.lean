module

public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
public import OAI.NumberTheory.Transcendence.Geo.Point.Residue
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension

/-!
# Effective finite correspondences

Between separated finite-type schemes over a field, we consider
multivalued maps on geometric points (using a large fixed algebraically
closed extension, serving as a universal domain for finite-type schemes).
The map is required to split, after a finite cover, into ordinary morphisms.

This allows a transparent construction of rational finite correspondences
over smooth schemes in characteristic zero. For now the objects need not be
smooth and the characteristic is arbitrary.
-/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Transfers

section Big
open Cardinal
variable (k : Type) [Field k]

structure BigDatum where
  carrier : Type
  [fld : Field carrier]
  [alg : Algebra k carrier]
  [acl : IsAlgClosed carrier]
  big : ℵ₀ ≤ Algebra.trdeg k carrier

lemma BigDatum.nonempty : Nonempty (BigDatum k) := by
  let A := MvPolynomial ℕ k
  let K := FractionRing A
  let L := AlgebraicClosure K
  refine ⟨{ carrier := L, big := ?_ }⟩
  exact calc
    ℵ₀ = Algebra.trdeg k A := by simp [A, MvPolynomial.trdeg_of_isDomain]
    _ ≤ Algebra.trdeg k K :=
      trdeg_le_of_injective (IsScalarTower.toAlgHom k A K)
        (IsFractionRing.injective A K)
    _ ≤ Algebra.trdeg k L :=
      trdeg_le_of_injective (IsScalarTower.toAlgHom k K L) (algebraMap K L).injective

def BigDatum.get : BigDatum k := (BigDatum.nonempty k).some

/-- Fixed algebraically closed extension of infinite transcendence degree. -/
def BigField : Type := (BigDatum.get k).carrier

instance : Field (BigField k) := (BigDatum.get k).fld
instance : Algebra k (BigField k) := (BigDatum.get k).alg
instance : IsAlgClosed (BigField k) := (BigDatum.get k).acl
lemma big_trdeg : ℵ₀ ≤ Algebra.trdeg k (BigField k) := (BigDatum.get k).big

instance [CharZero k] : CharZero (BigField k) :=
  charZero_of_injective_algebraMap (algebraMap k _).injective

def bigPt : (Sp k).pt (BigField k) :=
  Sp.pt (algebraMap k (BigField k))

end Big

variable {k : Type} [Field k]

/-- Geometric points. -/
abbrev GP (S : SchFT k) : Type := S.pt (bigPt k)

open Cardinal in
lemma trdeg_res_lt (S : SchFT k) (x : S.X) :
    letI := (S.π.pt (S.X.ptRes x)).toRingHom.toAlgebra
    Algebra.trdeg k (S.X.residueField x) < ℵ₀ := by
  let := (S.π.pt (S.X.ptRes x)).toRingHom.toAlgebra
  apply toENat_ne_top.mp
  have h := S.π.height_lt_top x
  rw [S.π.height_eq_trdeg] at h
  exact h.ne

lemma GP.support_surjective (S : SchFT k) :
    Function.Surjective (fun s : GP S => s.val.support) := by
  intro x
  let := (S.π.pt (S.X.ptRes x)).toRingHom.toAlgebra
  obtain ⟨f⟩ : Nonempty (S.X.residueField x →ₐ[k] BigField k) :=
    Fields.algHom_trdeg (Cardinal.lift_le.mpr ((trdeg_res_lt S x).le.trans (big_trdeg k)))
  refine ⟨⟨(S.X.ptRes x).map f.toRingHom, ?_⟩, ?_⟩
  · rw [Scheme.pt.pt_map, ← Sp.pt_toRingHom (S.π.pt _), Sp.pt_map, bigPt]
    exact congrArg Sp.pt (RingHom.ext (f.commutes ·))
  · exact (Scheme.pt.support_map ..).trans (Scheme.pt.support_ptRes _)

variable {S T X Y : SchFT k}

/-- Criterion: a multivalued map splits after some finite cover.
The cover is given componentwise (through any given geometric point,
in particular any generic point).
-/
def IsCycle (c : GP S → Multiset (GP X)) : Prop :=
  ∀ s : GP S, ∃ (T : SchFT k) (p : T ⟶ S),
    IsFinite p.hom ∧ s ∈ Set.range p.pt ∧
    ∃ fs : Multiset (T ⟶ X), ∀ t : GP T, c (p.pt t) = fs.map (·.pt t)

/-- Effective finite correspondence, as a multivalued map. -/
structure Cycle (S X : SchFT k) where
  toFun : GP S → Multiset (GP X)
  valid : IsCycle toFun

namespace Cycle

instance : FunLike (Cycle S X) (GP S) (Multiset (GP X)) where
  coe := toFun
  coe_injective := by rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl

lemma isCycle (c : Cycle S X) : IsCycle c := c.valid

@[simp] lemma mk_apply (c : GP S → Multiset (GP X)) (h : IsCycle c) (s : GP S) :
    (mk c h) s = c s := rfl

@[ext] lemma ext {c d : Cycle S X} (h : ∀ s : GP S, c s = d s) : c = d :=
  DFunLike.ext _ _ h

end Cycle

end OAI.NumberTheory.Transcendence.MixedTate.Transfers
