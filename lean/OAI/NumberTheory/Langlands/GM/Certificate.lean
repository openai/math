module

public import OAI.NumberTheory.Langlands.GM.Up
public import OAI.NumberTheory.Langlands.GM.Image
public import OAI.NumberTheory.Langlands.LocalWD.Realization
public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.OpenNumberField
public import OAI.NumberTheory.Langlands.FRep.LocalWDGlobal

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM

variable [PeriodRings] [LocalWDData]
  {F : Type} [Field F] [NumberField F]
  {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime]

open Module LocalWD

variable {S : Type} [CommRing S] [Algebra (QpBar p) S]

/-- A convention is valid if giving the actual local functor via frame maps,
and testing smoothness in the small and Weil action along the standard map.

Our group-model property quantifies over *all* valid conventions. In
particular these include the concrete ring/operator choices made by the
project in defining the WD functor (see endpoint theorem). -/
structure Valid (C : Comparison (QpBar p) (AbsGal K) (LocalWeil K) S) : Prop where
  compatible : Nonempty (C.Compatible (Local.extract K p) FRep.LocalGeometric)
  tendsto : Filter.Tendsto C.τ C.small (nhds 1)
  eq (w) : C.π w = LocalWeil.toGalois K w

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Algebraic group model and models of all its modules.

`Stable` means Galois-stable in these coordinates, and `Model` means the
algebraic action admits Galois-equivariant matrices in some basis, i.e. the
group equations and module formulas can be written over B (see `Forms`). -/
structure Models (B : Subfield (QpBar p)) (J : Subgroup (Gl n (QpBar p))) : Prop where
  stable : Stable B J
  model (V : FRep (QpBar p) J) (hv : V.Algebraic) : Model B V

/-- Every algebraic module has a local pair; and in tensor coordinates
there is a group-valued representative over B.

Read as follows:
* The local pairs are exactly `localWD`, since validity includes comparison
  frames to precisely these pairs.
* The coordinates `c` furnished by `hasGood` have an `iso` (linear
  isomorphism from local pair to original space) for each algebraic
  module, compatible with tensor, intertwiners, component periods.
* The furnished representative is `c.r` and the nilpotent matrix whose
  exponential curve is `c.read` (inr). See `Coordinates` and `Evaluation`
  for verification, conjugacy and evaluation on all modules.
-/
structure At {J : Subgroup (Gl n (QpBar p))}
    (B : Subfield (QpBar p)) (q : AbsGal K →* J) : Prop where
  geometric (V : FRep (QpBar p) J) (hv : V.Algebraic) :
    (V.comp q).LocalGeometric
  hasGood {S : Type} [CommRing S] [Algebra (QpBar p) S]
      {C : Comparison (QpBar p) (AbsGal K) (LocalWeil K) S}
      (h : Valid C) : HasGood C q B

/-- Uniformity: for any H ≤ J ≤ G, a model over B; for any localization
(in particular after finite extension) landing in J, a rational representative
as in `At`. -/
structure Certificate (U : FRep (QpBar p) (AbsGal F)) (b : Basis n (QpBar p) U)
    (B : Subfield (QpBar p)) : Prop where
  models {J} (hj : J ≤ image U b) (hi : idComp (QpBar p) (image U b) ≤ J) :
    Models B J
  localize {J} (hj : J ≤ image U b) (hi : idComp (QpBar p) (image U b) ≤ J)
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (l : ClosureHom F K) {q : AbsGal K →* J}
    (hq : ∀ g, (q g).val = action U b (l.galMap g)) : At B q

/-- Core theorem (see also specialization to family labels). -/
def CertificateTheorem : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (U : FRep (QpBar p) (AbsGal F)), U.Geometric → U.Semisimple →
    ∃ (b : Basis (Fin U.dim) (QpBar p) U) (B : Subfield (QpBar p)),
      NF B ∧ Certificate U b B

variable {C : Comparison (QpBar p) (AbsGal K) (LocalWeil K) S}

/-- The comparison realizing the actual WD functor. -/
def Valid.compat (v : Valid C) : C.Compatible (Local.extract K p) FRep.LocalGeometric :=
  Classical.choice v.compatible

def Valid.frame (v : Valid C) {X : FRep (QpBar p) (AbsGal K)} (hx : X.LocalGeometric) :
    C.Frame X X.localWD :=
  v.compat.frame hx

theorem Valid.map (v : Valid C) {X Y : FRep (QpBar p) (AbsGal K)}
    (hx : X.LocalGeometric) (hy : Y.LocalGeometric) (f : X.Hom Y) :
    (v.frame hx).map (v.frame hy) f = X.localWDMap f :=
  (v.compat.map_eq hx hy f).symm

variable {B : Subfield (QpBar p)} {U : FRep (QpBar p) (AbsGal F)}
  {b : Basis n (QpBar p) U}

/-- At a finite extension and finite place, with J the corresponding algebraic
monodromy subgroup. Its identity component is H. -/
theorem Certificate.extension (h : Certificate U b B)
    {E : Type} [Field E] [NumberField E] (f : ClosureHom F E) (w : FinPlace E) :
    let J := image (U.galRes f) b
    J ≤ image U b ∧
    idComp (QpBar p) J = idComp (QpBar p) (image U b) ∧
    Models B J ∧
    At B ((gal (U.galRes f) b).comp w.loc.galMap.toMonoidHom) := by
  have ⟨hi,hj⟩ := image_comp U b f.galMap.toMonoidHom inferInstance
  exact ⟨hj,idComp_eq hj hi,h.models hj hi,
    h.localize hj hi (w.loc.comp f) (fun g => by
      rw [ClosureHom.comp_galMap_apply]; exact Units.ext rfl)⟩

end OAI.NumberTheory.Langlands.GM
