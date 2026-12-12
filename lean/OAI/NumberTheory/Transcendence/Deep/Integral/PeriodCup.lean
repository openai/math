module

public import OAI.NumberTheory.Transcendence.Deep.Integral.Period
public import OAI.NumberTheory.Transcendence.Deep.CDGASh.DiagramPairing
public import OAI.NumberTheory.Transcendence.Deep.Et.Cup

/-! Compatibility of the period evaluation with cup products and constants. -/

@[expose] public section
noncomputable section
open CategoryTheory
open AlgebraicGeometry
open scoped TensorProduct MonoidalCategory

namespace OAI.NumberTheory.Transcendence

variable {J : Type*} [Category* J]
variable {i j k : ℤ} {X Y : Cell J}

attribute [local irreducible] CxSh.Arrow.rg CxSh.sectionCx CxSh.god

namespace CDGACoeffs.ConstMap

variable {S : Sites J} {A : CDGACoeffs S}
variable {R : Type*} [CommRing R] (c : A.ConstMap R)

lemma over_cup {U : Sites J} (g : S.Map U) :
    (Coeffs.Pairing.const U (Cx.single.mul R)).MapsArrow A.cup
      (c.over g) (c.over g) (c.over g) := by
  rw [c.over_comp]
  exact c.single_cup.arrow.comp (Coeffs.Pairing.mapsArrow_const g
    (fun _ _ _ _ _ _ => rfl))

variable {F : J ⥤ Scheme.{0}} (g : S.Map (etSites.pre F))

lemma fromEtCx_cup :
    (Et.viaCup F AddMonoidHom.mul).Maps A.cup.rg
      (c.fromEtCx g) (c.fromEtCx g) (c.fromEtCx g) :=
  (c.over_cup g).rg

lemma fromEt_cross [CartesianMonoidalCategory J]
    (h : i+j=k) (x : X.HEX F R i) (y : Y.HEX F R j) :
    c.fromEt g (X ⊗ Y) k (Cell.crossEX F R h x y) =
      (A.cup.rg.cross.cell X Y).H h (c.fromEt g X i x) (c.fromEt g Y j y) :=
  (c.fromEtCx_cup g).cross.cell.H h x y

end CDGACoeffs.ConstMap

namespace CDGASh.ConstMap

variable {S : Site} {A : CDGASh S} {U : Scheme.{0}}
variable {R : Type*} [CommRing R] (c : A.ConstMap R)
attribute [local semireducible] CxSh.sectionCx
variable (g : Geom S (EtSite U))

lemma over_constClass (r : R) (z : A.cx.globalCx.E 0)
    (h : ∀ p, (A.cx.sectionEval (Sh.const _ Unit) p ()).f 0 z = (c.app p r).val) :
    (c.over g).rg.H 0 (Et.constClass U r) =
      A.cx.Rsections.cl (A.cx.intoRsections.f 0 z) := by
  rw [← Et.cl_aug, Cx.Hom.H_cl _ (Et.cycle_aug _), Et.aug_def, Et.augMap,
    Cx.Hom.comp_f, AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply,
    ← Cx.Hom.comp_f (c.over g).rg,
    ← CxSh.Arrow.intoRsections, Cx.Hom.comp_f, AddMonoidHom.comp_apply]
  have e : (c.over g).global.f 0 ((Et.coeffConst U R).f 0 (Cx.single.mk 0 r)) = z :=
    CxSh.section_ext fun p _ => (h p).symm
  rw [e]

lemma over_constClass_one :
    (c.over g).rg.H 0 (Et.constClass U (1 : R)) =
      A.cx.Rsections.cl (A.cx.intoRsections.f 0 A.one) :=
  over_constClass c g _ _ fun p => by rw [map_one]; rfl

end CDGASh.ConstMap

namespace Cell

open Deep

variable {p : ℕ} [Fact p.Prime] {n : ℕ}
variable {M D : Type*} [CommRing M] [CommRing D]
  [Algebra ℤ_[p] M] [Algebra ℤ_[p] D]
variable (F : J ⥤ Scheme.{0})
variable (σ : ZMod (p^n) →+* D) (q : M →+* D)

lemma record_tensorPair [CartesianMonoidalCategory J]
    (h : i+j=k) (x : M ⊗[ℤ_[p]] X.ETZX F p i) (y : M ⊗[ℤ_[p]] Y.ETZX F p j) :
    (X ⊗ Y).record F k σ q (tensorPair M (crossETZX F p h) x y) =
      crossEX F D h (X.record F i σ q x) (Y.record F j σ q y) := by
  induction x with
  | add x x' hx hx' =>
    rw [map_add, LinearMap.add_apply, map_add, hx, hx', map_add, map_add, LinearMap.add_apply]
  | tmul a x =>
    induction y with
    | add y y' hy hy' => rw [map_add, map_add, hy, hy', map_add, map_add]
    | tmul b y =>
      rw [tensorPair_tmul, record_tmul, record_tmul, record_tmul, map_mul, mul_smul,
        map_smul (crossEX F D h), LinearMap.smul_apply, map_smul, ← coeffEX_crossEX]
      rfl

lemma singleEX_record_tm (j : J) (a : M) (x : (single j).ETZX F p i) :
    singleEX F D i j ((single j).record F i σ q (a ⊗ₜ[ℤ_[p]] x)) =
      q a • (Et.post (F.obj j) σ.toAddMonoidHom).H i
        (singleEX F _ i j (x n)) := by
  rw [record_tmul, map_smul, coeffEX_apply, singleEX_postEX]

lemma singleEX_record_const (j : J) (a : M) (x : (single j).ETZX F p 0)
    (hx : singleEX F _ 0 j (x n) = Et.constClass (F.obj j) 1) :
    singleEX F D 0 j ((single j).record F 0 σ q (a ⊗ₜ[ℤ_[p]] x)) =
      Et.constClass (F.obj j) (q a) := by
  rw [singleEX_record_tm, hx, Et.post_constClass, show σ.toAddMonoidHom 1 = 1 from map_one σ,
    ← Et.constClass_smul, smul_eq_mul, mul_one]

end Cell

namespace Deep.PM

attribute [local irreducible] tray TraySh.U TraySh.U.map TraySh.U.base

variable (p : ℕ) [Fact p.Prime] (s : Cut) (n : ℕ)
variable {G : J ⥤ PairScheme} [Admissible p G]
variable {R : Type} [CommRing R] [FontaineBase p R]
variable (u : ValBase G R)

section Cross
variable [CartesianMonoidalCategory J]

lemma ét_cross (h : i+j=k)
    (x : X.HEX (left G) (PD p R s.len n) i)
    (y : Y.HEX (left G) (PD p R s.len n) j) :
    ét p s n u (X ⊗ Y) k (Cell.crossEX (left G) _ h x y) =
      ((vPlus p s n G).cdga.cup.rg.cross.cell X Y).H h
        (ét p s n u X i x) (ét p s n u Y j y) :=
  (scalPlus p s n u).fromEt_cross (toEt G) h x y

lemma period_tensorPair (h : i+j=k)
    (x : Periods p s G R X i) (y : Periods p s G R Y j) :
    period p s n u (X ⊗ Y) k
        (tensorPair _ (Cell.crossETZX (left G) p h) x y) =
      ((vPlus p s n G).cdga.cup.rg.cross.cell X Y).H h
        (period p s n u X i x) (period p s n u Y j y) := by
  rw [period_eq, period_eq, period_eq, Cell.record_tensorPair, ét_cross]

end Cross

open Cell

lemma period_single_tm (j : J) (a : PD p R s.len ⊤)
    (x : (single j).ETZX (left G) p i) :
    (cohSingleIso (vPlus p s n G).cdga.cx.Rsections j).hom.H i
        (period p s n u (single j) i (a ⊗ₜ[ℤ_[p]] x)) =
      (((scalPlus p s n u).app j).over ((toEt G).app j)).rg.H i
        (PD.lower le_rfl (le_top : (n : ℕ∞) ≤ _) a •
          (Et.post ((left G).obj j) (PD.zmod p R s.len n).toAddMonoidHom).H i
            (singleEX (left G) _ i j (x n))) := by
  refine ((scalPlus p s n u).single_fromEt (toEt G)
    ((single j).record (left G) i (PD.zmod p R s.len n) (PD.lower le_rfl le_top)
      (a ⊗ₜ[ℤ_[p]] x))).trans ?_
  exact congrArg _ (singleEX_record_tm (left G) (PD.zmod p R s.len n)
    (PD.lower le_rfl le_top) j a x)

lemma period_single_const (j : J) (a : PD p R s.len ⊤)
    (x : (single j).ETZX (left G) p 0)
    (hx : singleEX (left G) _ 0 j (x n) = Et.constClass ((left G).obj j) 1) :
    (cohSingleIso (vPlus p s n G).cdga.cx.Rsections j).hom.H 0
        (period p s n u (single j) 0 (a ⊗ₜ[ℤ_[p]] x)) =
      (((scalPlus p s n u).app j).over ((toEt G).app j)).rg.H 0
        (Et.constClass ((left G).obj j) (PD.lower le_rfl le_top a)) := by
  refine ((scalPlus p s n u).single_fromEt (toEt G)
    ((single j).record (left G) 0 (PD.zmod p R s.len n) (PD.lower le_rfl le_top)
      (a ⊗ₜ[ℤ_[p]] x))).trans ?_
  exact congrArg _ (singleEX_record_const (left G) (PD.zmod p R s.len n)
    (PD.lower le_rfl le_top) j a x hx)

end Deep.PM
end OAI.NumberTheory.Transcendence
