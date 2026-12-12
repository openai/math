module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPEvalAction
public import OAI.NumberTheory.Transcendence.Deep.Absolute.WeaveEt
public import OAI.NumberTheory.Transcendence.Deep.Integral.PeriodCup
public import OAI.NumberTheory.Transcendence.Deep.Integral.PrimitiveSpec

/-! Integral periods preserve operations when recorded in plus. -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.Deep.Period

open Arith.Local PM Weave Cell

attribute [local irreducible] PM.tray TraySh.U TraySh.U.map TraySh.U.base
attribute [local irreducible] CxSh.Arrow.rg CxSh.god

variable (p : ℕ) [Fact p.Prime]

abbrev batch (n : ℕ) : (periodsZ p).Map (plusH p n) :=
  fun L => PM.period p (fine L) n (baseO p)

attribute [local irreducible] Et.pull Et.post CxSh.sectionCx

private lemma pullzet {S T : Scheme.{0}} {u : S ⟶ T} {X : Cell (SFT S)} {Y : Cell (SFT T)}
    (f : Along X Y u) {i : ℤ} (x : Y.ETZ p i)
    (y : (Y.map (SFT.baseChangeFunctor u)).ETZ p i)
    (e : Y.mapETZX (SFT.baseChangeFunctor u) (SFT.forget S) p i y =
      Y.natETZX p i (SFT.cartNat (𝟭 _) u).toNat x) :
    f.pullETZ p i x = pullETZX (SFT.forget S) p i f.hom y := by
  apply ATower.Lim.ext; intro n
  change (f.pull (Et.bc u (ZMod (p^n)))).H i (x n) = _
  rw [Along.pull_eq, Cx.Hom.comp_H, cohAlong, Cx.Hom.comp_H]
  refine congrArg ((Cell.pull _ f.hom).H i) ?_
  refine (Cx.isoH (Y.cohMapIso _ _) i).symm_apply_eq.mpr ?_
  exact congrArg (fun t => t n) e.symm

variable {p} {L K n : ℕ} {X Y : Cell (Sch p)} {i : ℤ} (h : (K : ℕ∞) ≤ L) (g : GQp p)

private lemma res_v (f : Along X Y (Sp.map g.toRingHom)) (w : (V p n L).hcell Y i) :
    (vAct p n).ops.res h g f w =
      (V p n K).hpull f.hom i
        (((V p n K).hpre (bc g) Y i).symm ((moveV n h g).hcell Y i w)) := by
  change (f.pull ((vAct p n).res h g)).H i w = _
  rw [Along.pull_eq, Cx.Hom.comp_H, cohAlong, Cx.Hom.comp_H]
  rfl

open PP

attribute [local irreducible] Coeffs.Arrow.hcell

private lemma pull_lower {J : Type*} [Category* J] {Y : Cell J}
    {G H : J ⥤ PairScheme} [Admissible p G] [Admissible p H]
    {R : Type} [CommRing R] [FontaineBase p R]
    {u : ValBase G R} {v : ValBase H R}
    {s t : Cut} (k : t ≤ s) (η : G ⟶ H) (σ : R →+* R)
    (w : v.pull η = u.pre σ)
    (a : PD p R s.len ⊤) (x : Y.ETZX (left H) p i) :
    ((pullPlus p t n η).arrow.comp
      (lowerPlus p H k (le_refl n)).arrow).hcell Y i
        (period p s n v Y i (a ⊗ₜ[ℤ_[p]] x)) =
      period p t n u Y i (PD.lower (Cut.len_mono k) le_rfl (PD.map p _ _ σ a)
        ⊗ₜ[ℤ_[p]] Y.natETZX p i (leftMap η) x) := by
  rw [TrayCoeffs.Arrow.hcell_comp_apply, TrayCoeffs.Map.arrow_hcell,
    TrayCoeffs.Map.arrow_hcell, PM.lower_period, PM.pull_period
      _ _ _ _ _ _ _ w, tensorCoeff_tmul, LinearMap.baseChange_tmul,
    tensorCoeff_tmul, PD.mapAlg_apply, PD.lowerAlg_apply, ← PD.lower_map]

private lemma move_batch_tm (a : PC p L) (x : Y.ETZ p i) :
    (moveV n h g).hcell Y i (batch p n L Y i (a ⊗ₜ[ℤ_[p]] x)) =
      PM.period p (fine K) n ((baseO p).reindex (bc g)) Y i
        (pushPC h le_rfl g a ⊗ₜ[ℤ_[p]] Y.natETZX p i (leftMap (twist g)) x) := by
  exact pull_lower (fine_le h) (twist g) (PP.onInt g)
    (baseO_twist g) a x

private lemma res_batch_tm (f : Along X Y (Sp.map g.toRingHom)) (a : PC p L) (x : Y.ETZ p i) :
    (vAct p n).ops.res h g f (batch p n L Y i (a ⊗ₜ[ℤ_[p]] x)) =
      batch p n K X i (pushPC h le_rfl g a ⊗ₜ[ℤ_[p]] f.pullETZ p i x) := by
  obtain ⟨y, hy⟩ := (Y.mapETZX (bc g) (left (arith p)) p i).surjective
    (Y.natETZX p i (leftMap (twist g)) x)
  let z := pushPC h le_rfl g a ⊗ₜ[ℤ_[p]] y
  have e : (moveV n h g).hcell Y i (batch p n L Y i (a ⊗ₜ[ℤ_[p]] x)) =
      (V p n K).hpre (bc g) Y i (batch p n K _ i z) := by
    rw [move_batch_tm]
    symm
    refine (PM.hpre_period p (fine K) n (baseO p) (bc g) Y z).trans ?_
    apply congrArg (period p (fine K) n ((baseO p).reindex (bc g)) Y i)
    dsimp only [z]
    rw [LinearMap.baseChange_tmul, LinearEquiv.coe_coe, hy]
  rw [res_v, e, AddEquiv.symm_apply_apply, batch]
  refine (PM.hpull_period _ _ _ _ _ _).trans ?_
  apply congrArg (period p (fine K) n (baseO p) X i)
  dsimp only [z]
  rw [LinearMap.baseChange_tmul, pullzet p f x y hy]; rfl

variable (p)

lemma batch_morph (n : ℕ) :
    Morph (periodsZOps p) (vAct p n).ops (batch p n) where
  shift h x := (PM.shift_period p (fine _) n (baseO p) h x).symm
  cross h x y := PM.period_tensorPair p (fine _) n (baseO p) h x y
  res {L K X Y i} h g f x := by
    change PC p L ⊗[ℤ_[p]] Y.ETZ p i at x
    induction x with
    | add _ _ ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
    | tmul a x =>
      rw [res_batch_tm]
      apply congrArg
      change tensorCoeff _ (((f.pullETZ p i).baseChange _) (a ⊗ₜ[ℤ_[p]] x)) = _
      rw [LinearMap.baseChange_tmul, tensorCoeff_tmul]

lemma goodBase (X : Cell (Sch p)) : PM.Good (baseO p) X :=
  fun i => ⟨arSpace.toBase (incl p) (X.X i),
    inferInstanceAs (IsSFT (X.X i).π),
    inferInstanceAs (IsProper (𝟙 (Sp (O p)))), rfl⟩

/-- The comparison relation from arithmetic U to integral periods.
Match evaluations in plus at every precision. -/
def Stamp : (ASeries p).coh.Rel (periodsZ p) :=
  fun L X i a z => ∀ n, eval p n L X i a = batch p n L X i z

def Cash : (ASeries p).coh.Rel (periods p) :=
  fun L X i a t => ∃ z, Stamp p L X i a z ∧ pay L z = t

variable [PM.Primitive.{1,0}]

lemma correct (s : Cut) (X : Cell (Sch p)) (i : ℤ) :
    Correct p s (baseO p) X i :=
  Primitive.correct p s (goodBase p X) i

lemma stamp_good : Weave.Good (aAct p).ops (periodsZOps p) (Stamp p) :=
  Weave.Good.span (eval_morph p) (batch_morph p) (fun L X i x => by
    obtain ⟨z,h⟩ := (correct p (fine L) X i).realize
      (fun n => eval p n L X i x) (fun h => eval_compat h x)
    exact ⟨z, fun n => (h n).symm⟩)
    (fun L X i _ _ h => (correct p (fine L) X i).unique h)

lemma cash_good : Weave.Good (aAct p).ops (periodsOps p) (Cash p) :=
  (stamp_good p).comp (pay_morph p).good

end OAI.NumberTheory.Transcendence.Deep.Period
