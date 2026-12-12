module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.FiniteRec
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtAction
public import OAI.NumberTheory.Transcendence.MumfordTate.E.OracleDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.A.IntegralEff
public import OAI.NumberTheory.Transcendence.Eff.Tensor
public import OAI.NumberTheory.Transcendence.Eff.AlgebraLinearMap

/-!
# Finite-image algorithm for the integral adelic representation

We produce cylinder algorithms and as a corollary the finite images themselves.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry Matrix Module

namespace OAI.NumberTheory.Transcendence.Effective.FiniteGal
open Cell Groups

/-- Modulus-by-modulus cylinder computation. -/
def galData {K : IntermediateField ℚ ℂ}
    {n : Type} [Fintype n] [DecidableEq n] [ERep n]
    (ρ : GK K →* GL n ZHat) : ETask :=
  INPUT m : ℕ, ALL [NeZero m],
    cylinder Subtype.val fun σ => getE (GeneralLinearGroup.map (ZHat.mod m) (ρ σ))

scoped macro "GLDIM " n:ident ", " t:term : term =>
  `(ALL ($n:ident : Type) [Fintype $n] [DecidableEq $n] [ERep $n],
    finData $n ⟶ₑ $t)

lemma rhoData [GQOrbit] : Can (ALL K : IntermediateField ℚ ℂ, nfData K ⟶ₑ
    GLDIM n, ALL ρ : GK K →* GL n ZHat, galData ρ ⟶ₑ MumfordTate.E.rhoData ρ) := by
  eff_intro K _
  eff_intro n _ _ _ _ ρ h m _
  eff_apply cylinder.imageGK
  · eff
  · eff
  · eff_apply h m
    eff

lemma tate [EnumQbar] : Can (ALL K : IntermediateField ℚ ℂ, galData (tateAction K)) := by
  eff_intro K m _
  eff_obtain z hz : FIND z : qbar, z ^ m = 1 ∧
      Function.Injective (fun i : ZMod m => z ^ i.val)
  · eff_search
    · have h := isPrimitiveRoot_tateRoot m
      exact ⟨_,h.pow_eq_one,fun _ _ he =>
        ZMod.val_injective _ (h.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) he)⟩
    · eff
    · unfold Function.Injective; eff
  eff_apply cylinder.map (GK K) Subtype.val (fun σ => getE (σ.val z))
  · eff_apply cylinder.observe; eff
  eff_intro σ _
  rw [mod_tateAction]
  eff_have : getE (modCyc m σ.val)
  · eff_search_eq fun u => z ^ u.val.val = σ.val z
    · intro u
      rw [modCyc_spec _ hz.1]
      exact ⟨fun h => Units.ext (hz.2 h), by rintro rfl; rfl⟩
    · eff
    · eff
  eff_split
  · eff_intro i j
    eff_change getE (modCyc m σ.val).val
    eff
  · eff_intro i j
    eff_change getE (modCyc m σ.val).inv
    eff

abbrev castMod (X : Cell (SchFT ℚ)) (i : ℤ) (m : ℕ) :=
  X.castB ptC i ℤ (ZMod m)

class ModCompat : Prop where
  exists_lift (X : Cell (SchFT ℚ)) (i : ℤ) (K : IntermediateField ℚ ℂ)
    (σ : GK K) (m : ℕ) [NeZero m] (x : X.HB ptC ℤ i) :
    ∃ y, castMod X i m y = X.modTrans S S σ.val m i (castMod X i m x)
  entry (X : Cell (SchFT ℚ)) (i : ℤ) (K : IntermediateField ℚ ℂ)
    {n : Type} [Fintype n] [DecidableEq n] (b : Basis n ℚ (X.HB ptC ℚ i))
    (hb : X.IntegralBasis ptC i b)
    (σ : GK K) (m : ℕ) [NeZero m] {x y}
    (h : castMod X i m y = X.modTrans S S σ.val m i (castMod X i m x))
    {j : n} (hx : hb.coords x = Pi.single j 1) (l : n) :
    ZHat.mod m ((X.etAction K b σ).val l j) = (hb.coords y l : ZMod m)

lemma can_castMod :
    Can (ECELL ℚ X, INPUT (i : ℤ) (m : ℕ), ALL [NeZero m], getE (castMod X i m)) := by eff

variable [AnSA] [CellAPI] [FullMapAPI]
variable [BettiCompute] [IntegralEff] [FiniteMod] [ModCompat]

attribute [local effect high] computeHB can_castMod

scoped macro "QBASIS " X:ident ppSpace i:ident ppSpace n:ident ppSpace b:ident ", " t:term : term =>
  `(ECELL ℚ $X, INPUT $i:ident : ℤ, GLDIM $n,
    INPUT $b:ident : Basis $n ℚ (HB $X ptC ℚ $i),
      ALL _ : Cell.IntegralBasis $X ptC $i $b, $t)

lemma can_entry :
    Can (QBASIS X i n b, ALL K : IntermediateField ℚ ℂ,
      INPUT m : ℕ, ALL [NeZero m], INPUT l j : n,
        cylinder Subtype.val fun σ =>
          getE (ZHat.mod m ((X.etAction K b σ).val l j))) := by
  eff_intro' X i n b hb K m l j
  eff_have : getE (⇑hb.coords)
  · eff
  eff_have : enumerate (X.HB ptC ℤ i)
  · eff
  eff_obtain x hx : FIND x, hb.coords x = Pi.single j 1
  · eff_search
    · exact hb.coords_surjective _
    · eff
    · eff
  eff_apply cylinder.map (GK K) Subtype.val
    (fun σ => getE (X.modTrans S S σ.val m i (castMod X i m x)))
  · eff_apply cylinder.comp GQ id
      (fun σ => getE (X.modTrans S S σ m i (castMod X i m x))) (GK K) Subtype.val
    eff_apply FiniteMod.action; all_goals eff
  eff_intro σ _
  eff_obtain y hy : FIND y,
      castMod X i m y = X.modTrans S S σ.val m i (castMod X i m x)
  · eff_search
    · exact ModCompat.exists_lift X i K σ m x
    · eff
    · eff
  rw [ModCompat.entry X i K b hb σ m hy hx l]
  eff

lemma can_etAction :
    Can (QBASIS X i n b, ALL K, galData (X.etAction K b)) := by
  eff_intro' X i n b hb K m
  let ρ (σ : GK K) := GeneralLinearGroup.map (ZHat.mod m) (X.etAction K b σ)
  eff_apply cylinder.map (GK K) Subtype.val (fun σ => getE (ρ σ).val)
  · eff_apply cylinder.finite _ _ n (fun σ l => getE ((ρ σ).val l))
    · eff
    eff_intro l
    eff_apply cylinder.finite _ _ n (fun σ j => getE ((ρ σ).val l j))
    · eff
    eff_intro j
    eff_apply can_entry X i n b hb K m l j; all_goals eff
  eff_intro σ _
  eff_change getE (ρ σ)
  eff_search_eq fun g => g.val = (ρ σ).val
  · exact fun _ => Units.ext_iff.symm
  · eff
  · eff

/-- Finite Galois algorithm for cell plus dual Tate. -/
class FiniteGamma : Prop where
  plus : Can (QBASIS X i n b, ALL K, galData (X.etPlus K b))

theorem FiniteGamma.assemblyStep [EnumQbar] : FiniteGamma where
  plus := by
    eff_intro' X i n b hb K m
    eff_apply cylinder.map₂ (GK K) Subtype.val
      (fun σ => getE (GeneralLinearGroup.map (ZHat.mod m) (X.etAction K b σ)))
      (fun σ => getE (GeneralLinearGroup.map (ZHat.mod m) (tateAction K σ)))
    · eff_apply can_etAction X i n b hb K m; all_goals eff
    · eff_apply tate K m; eff
    · eff_intro σ _ _
      rw [etPlus_apply, map_glSum, map_glDual]
      eff

end OAI.NumberTheory.Transcendence.Effective.FiniteGal
