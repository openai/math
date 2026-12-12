module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.PolarizationOperations
public import OAI.NumberTheory.Transcendence.Groups.RSys.ChevalleyDefs
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Spec
import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.Operations
import OAI.NumberTheory.Transcendence.PeriodBounds.PeriodDetection.Detection.GlobalInvariants
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SubspaceSystems
import OAI.NumberTheory.Transcendence.Groups.Hodge.Encoding
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VFlag
import OAI.NumberTheory.Transcendence.Groups.Group.Basic
import OAI.NumberTheory.Transcendence.Groups.RSys.SubGroup
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# The shadow of a period

Compare the Hodge actions at two points modulo algebraic monodromy.

Uses/adapts our library throughout. Especially `Glow` and `PolarizationLaws` patterns;
expression induction like `GeometricPeriods/Rope/PriceUltralimit` (but here just
for a IntegralVariation).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.PeriodDetection.FourierArray

open MarkedSystems Groups Matrix OAI.NumberTheory.Transcendence.MumfordTate.Spec

variable {p : ℕ} [Fact p.Prime] {H : Hall}
  {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  {X : HodgeSystem p H n} {Y : HodgeSystem p H m}

local notation "up" => GeneralLinearGroup.map (algebraMap ℚ ℂ)

/-! ## Cost of an integral turn -/

lemma shift_mul {v : n → ℂ} (hv : v ≠ 0) (hq : IsRationalPoint ℚ v)
    (hi : X.BettiIntegral)
    {x y : H.Mark} (e : H.loc x = H.loc y)
    (h : (up (X.shift x y e)).val *ᵥ v ∈ ℂ ∙ v) :
    ∃ c : ℤ, (up (X.shift x y e)).val *ᵥ v = (c : ℂ) • v := by
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp h
  have ga : IsRationalPoint ℚ (up (X.shift x y e)).val :=
    isRationalPoint_matrix_iff_range.mpr ⟨_, rfl⟩
  have ra : IsRationalPoint ℚ a := by
    intro σ hσ
    apply smul_left_injective ℂ hv
    calc
      _ = twist σ (a • v) := by rw [twist_smul, hq σ hσ]
      _ = _ := by rw [ha, twist_matrix_mulVec, ga σ hσ, hq σ hσ]; exact ha.symm
  have ia : IsIntegral ℤ a := by
    obtain ⟨g,hg⟩ := hi x y e
    have gm : g.val.map (algebraMap ℤ ℂ) = (up (X.shift x y e)).val := by
      rw [← hg]; ext; exact IsScalarTower.algebraMap_apply ℤ ℚ ℂ _
    refine ⟨_, g.val.charpoly_monic, ?_⟩
    rw [← Polynomial.eval_map, ← charpoly_map, gm, ← charpoly_toLin']
    exact (Module.End.hasEigenvalue_iff_isRoot_charpoly ..).mp
      (Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨Module.End.mem_eigenspace_iff.mpr ha.symm, hv⟩)
  obtain ⟨b,rfl⟩ := isRationalPoint_iff.mp ra
  obtain ⟨c,rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (isIntegral_algebraMap_iff.mp ia)
  exact ⟨c, by rw [← ha, ← IsScalarTower.algebraMap_apply, eq_intCast]⟩

variable {w : ℤ} {B : Pairing n}

open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS

lemma shadow_energy (g : X.Polar w B)
    {x y : H.Mark} (e : H.loc x = H.loc y)
    (v : n → ℂ) :
    (g.anti y).1.flag.energy ((up (X.shift x y e)).val *ᵥ v) =
      (g.anti x).1.flag.energy v := by
  let b := (up (X.shift x y e)).val
  have gb : B.Isom b := g.isom x y e
  have f : push b (X.fiber x).F = (X.fiber y).F := by
    funext i
    have t := (X.morph x y e).strictF i
    change push b _ _ = LinearMap.range b.mulVecLin ⊓ _ at t
    rwa [LinearMap.range_eq_top.mpr (mat_surj gb.isUnit), top_inf_eq] at t
  have mass i :
      (g.anti y).1.flag.mass i (b *ᵥ v) =
        (g.anti x).1.flag.mass i v := by
    rw [Flag.mass, Flag.mass, ← (g.anti y).1.gr_mulVec, ← (g.anti x).1.gr_mulVec]
    rw [← f, mulVec_mulVec, (g.anti x).1.gr_push gb, ← mulVec_mulVec]
    change _ * (star _ ⬝ᵥ B.Q *ᵥ _).re = _
    rw [gb.dot]
    rfl
  exact Finset.sum_congr rfl (fun i _ => congrArg (B.model.weight i * ·) (mass i))

/-! ## The cost buys us action constancy -/

lemma shadow_piece (g : X.Polar w B) (v : n → ℂ) (x : H.Mark) (i : ℤ) :
    (g.anti x).1.flag.Q i v ∈ (X.fiber x).piece (i, w-i) := by
  have a := (g.anti x).1.flag.Q_mem i v
  have b := ((g.anti x).2 (i+1) _).mpr a.2
  rw [show w - (i+1) + 1 = w - i by omega] at b
  have h : (g.anti x).1.flag.Q i v ∈ (X.fiber x).W (i + (w-i)) := by simp [g.weight]
  exact ⟨⟨h, a.1⟩, Submodule.mem_sup_left ⟨h,b⟩⟩

/-- On any rational line stabilized by the monodromy, the Deligne-torus action
(valued in the whole space) does not move. -/
public lemma shadow_const [Resolution] (h : X.IntegralVariation w)
    {v : n → ℂ} (r : IsRationalPoint ℚ v)
    (l : ∀ x y e, (up (X.shift x y e)).val *ᵥ v ∈ ℂ ∙ v)
    (x y : H.Mark) (t : HT) :
    ((X.fiber x).action t).val *ᵥ v = ((X.fiber y).action t).val *ᵥ v := by
  by_cases hv : v = 0
  · simp [hv]
  obtain ⟨B,g⟩ := h.polar
  let F := fun z => (g.anti z).1.flag
  have hi x y (e : H.loc x = H.loc y) : (F x).energy v = (F y).energy v := by
    obtain ⟨c,hc⟩ := shift_mul hv r h.bettiIntegral e (l _ _ e)
    obtain ⟨d,hd⟩ := shift_mul hv r h.bettiIntegral e.symm (l _ _ e.symm)
    have one : (c : ℂ) * d = 1 := smul_left_injective ℂ hv (by
      change _ • v = _ • v
      rw [one_smul, mul_smul, ← hd, ← mulVec_smul, ← hc,
        mulVec_mulVec, ← Units.val_mul, X.shift_symm x y e, map_inv,
        inv_mul_cancel, Units.val_one, one_mulVec])
    have cu : IsUnit c := isUnit_iff_exists_inv.mpr ⟨d, by exact_mod_cast one⟩
    change ((g.anti x).1.flag.energy v) = _
    rw [← shadow_energy g e, hc, ← Complex.ofReal_intCast,
      Complex.coe_smul, Flag.energy_smul]
    rcases Int.isUnit_iff.mp cu with rfl | rfl <;> simp [F]
  have q (i) : (F x).Q i v = (F y).Q i v :=
    fixed (F := F) (fun hp => h.horizontal _ _ hp.cont hp.hol) hi i x y
  rw [← (F x).sum_Q v, mulVec_sum, mulVec_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have a z : ((X.fiber z).action t).val *ᵥ (F z).Q i v =
      hodgeChar (i,w-i) t • (F z).Q i v :=
    MHS.mem_piece _ |>.mp (shadow_piece g v z i) t
  rw [a x, q i, a y]

/-! ## Evaluating tensor expressions in weight zero -/

private lemma val_map (a : GL n ℚ) :
    (GeneralLinearGroup.map (algebraMap ℚ ℂ) a).val =
      a.val.map (algebraMap ℚ ℂ) := rfl

public lemma glow_sum {A : Mat n} {B : Mat m}
    (a : X.Glow w A) (b : Y.Glow w B) :
    (X.sum Y).Glow w (fromBlocks A 0 0 B) where
  fiber x := by
    refine ⟨(MHS.sys_hasMHS _).isMHS, ?_, ?_⟩ <;> rw [HodgeSystem.sum_fiber, MHS.sum_sys]
    · exact (a.fiber x).pure.sum (b.fiber x).pure
    · exact (a.fiber x).polar.sum (b.fiber x).polar
  isom x y e := by
    dsimp only
    rw [HodgeSystem.sum_toRod, ArithmeticSystem.sum_shift, ← val_map, map_glSum, glSum_val]
    simp [fromBlocks_conjTranspose, fromBlocks_multiply, a.isom x y e, b.isom x y e]

section

variable [PolarizationLaws]

public lemma waltz_sum (a : X.IntegralVariation w) (b : Y.IntegralVariation w) :
    (X.sum Y).IntegralVariation w := by
  obtain ⟨_,q⟩ := a.polar
  obtain ⟨_,r⟩ := b.polar
  exact (glow_sum q.glow r.glow).waltz (a.horizontal.sum b.horizontal)
    (Tool.sum.integral a.integral b.integral)
    (Tool.sum.betti a.bettiIntegral b.bettiIntegral)

public lemma waltz_unit : (HodgeSystem.powers p H Unit 0).IntegralVariation 0 := by
  obtain ⟨B,b⟩ := RSys.unit_polarizable ⊤ weilParam
  have g : (HodgeSystem.powers p H Unit 0).Glow 0 B :=
    { fiber := fun _ => by
        change View.Still MHS.unit.sys 0 B
        refine ⟨(MHS.sys_hasMHS _).isMHS, ?_, ?_⟩ <;> rw [MHS.unit_sys]
        · exact RSys.unit_pureWeight _ _
        · rwa [View.line_zero]
      isom := by simp }
  exact g.waltz (HodgeSystem.Horizontal.powers ..) ArithmeticSystem.powers_integral ArithmeticSystem.powers_betti

lemma interpret (a : X.IntegralVariation 0) (e : TensorExpr) :
    ∃ Q : HodgeSystem p H (e.idx n), Q.IntegralVariation 0 ∧
      (∀ x y h, Q.shift x y h = e.eval (X.shift x y h)) ∧
      ∀ t, Q.fiber t = (X.fiber t).eval e := by
  induction e with
  | x => exact ⟨_,a, fun _ _ _ => rfl, fun _ => rfl⟩
  | one => exact ⟨_,waltz_unit, fun _ _ _ => rfl, fun _ => rfl⟩
  | plus _ _ ih jh =>
    obtain ⟨_,a,b,c⟩ := ih
    obtain ⟨_,d,e,f⟩ := jh
    exact ⟨_,waltz_sum a d,
      fun x y h => congrArg₂ (fun g h => glSum (g,h)) (b x y h) (e x y h),
      fun t => congrArg₂ MHS.sum (c t) (f t)⟩
  | tens _ _ ih jh =>
    obtain ⟨_,a,b,c⟩ := ih
    obtain ⟨_,d,e,f⟩ := jh
    exact ⟨_,a.tensor d,
      fun x y h => congrArg₂ (fun g h => glTens (g,h)) (b x y h) (e x y h),
      fun t => congrArg₂ MHS.tens (c t) (f t)⟩
  | dual _ ih =>
    obtain ⟨_,a,b,c⟩ := ih
    exact ⟨_,a.dual, fun x y h => congrArg glDual (b x y h), fun t => congrArg MHS.dual (c t)⟩

variable [Resolution] [Chevalley]
  {G : Subgroup (GL n ℂ)} (hz : ZClosed (SetLike.coe G)) (hd : DefinedOver ℚ (SetLike.coe G))
  (hs : ∀ a b e, up (X.shift a b e) ∈ G)

include hz hd hs

/-- The Hodge action doesn't move modulo algebraic monodromy. -/
public lemma ratio (h : X.IntegralVariation 0) (x y : H.Mark) (t : HT) :
    (X.fiber x).action t * ((X.fiber y).action t)⁻¹ ∈ G := by
  obtain ⟨e,v,r,-,test⟩ := Chevalley.line ℚ G hz hd
  obtain ⟨_,a,b,c⟩ := interpret h e
  have eq := shadow_const a r (fun x y p => by
    rw [b, TensorExpr.map_eval]
    exact (test _).mp (hs x y p)) y x t⁻¹
  rw [c,c,MHS.eval_action,MHS.eval_action] at eq
  rw [test, map_mul, Units.val_mul, ← mulVec_mulVec,
    ← map_inv, eq, mulVec_mulVec, ← Units.val_mul, map_inv, map_inv, mul_inv_cancel]
  simp

/-- Hodge action on a path matrix from any markings (source or target
can even project to a different base point from the original path). -/
public lemma turn (h : X.IntegralVariation 0) (x y : H.Mark) (t : HT)
    (a b : H.Mark) (e : H.loc a = H.loc b) :
    (X.fiber y).action t * up (X.shift a b e) * ((X.fiber x).action t)⁻¹ ∈ G := by
  have c : up (X.shift a b e) * (X.fiber a).action t =
      (X.fiber b).action t * up (X.shift a b e) :=
    Units.ext ((X.morph _ _ e).comm t)
  have h1 := ratio hz hd hs h y b t
  have h2 := ratio hz hd hs h a x t
  have k := G.mul_mem (G.mul_mem h1 (hs a b e)) h2
  rwa [← mul_assoc, mul_assoc _ (up _), c,
    ← mul_assoc _ ((X.fiber b).action t), inv_mul_cancel_right] at k

end

/-! ## The basepoint-free shadow -/

-- like GeometricPeriods/GermGeometry/Pair
public lemma slide {a b : H.Mark} (e : H.loc a = H.loc b) (x : H.Mark) :
    ∃ y, ∃ e' : H.loc x = H.loc y, X.shift a b e = X.shift x y e' := by
  obtain ⟨d,hd,rfl⟩ := (Hom.id H).through a b e
  have r u : H.loc u = H.loc (d.lift u) :=
    by rw [d.loc_lift, hd]; rfl
  exact ⟨_,r x, X.shift_eq (.id _) d.lift r a x⟩

@[expose] public def turns (X : HodgeSystem p H n) : Subgroup (GL n ℚ) where
  carrier := {g | ∃ a b e, g = X.shift a b e}
  one_mem' := ⟨H.zero, H.zero, rfl, (X.shift_rfl _).symm⟩
  inv_mem' := by rintro _ ⟨a,b,e,rfl⟩; exact ⟨_,_,e.symm, (X.shift_symm _ _ e).symm⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,e,rfl⟩ ⟨x,y,f,rfl⟩
    obtain ⟨z,t,r⟩ := slide (X := X) e y
    rw [r]
    exact ⟨_,_,f.trans t, (X.shift_trans _ _ _ f t).symm⟩

variable [Resolution] [Chevalley] [PolarizationLaws]

public lemma z_turn (h : X.IntegralVariation 0)
    (x y : H.Mark) (t : HT) {g} (hg : g ∈ turns X) :
    (X.fiber y).action t * up g * ((X.fiber x).action t)⁻¹ ∈
      zClosure (SetLike.coe ((turns X).map up)) := by
  obtain ⟨a,b,e,rfl⟩ := hg
  refine mem_zSubgroupClosure.mp
    (turn (zClosed_zSubgroupClosure _) ?_ ?_ h _ _ _ _ _ _)
  · rw [coe_zSubgroupClosure]
    apply DefinedOver.zClosure
    rintro σ hσ _ ⟨g,hg,rfl⟩
    have r : IsRationalPoint ℚ (up g) := isRationalPoint_gl_iff_range.mpr ⟨_,rfl⟩
    rw [r σ hσ]; exact ⟨_,hg,rfl⟩
  · intro a b e
    exact subset_zSubgroupClosure _ ⟨_, ⟨a,b,e,rfl⟩, rfl⟩

/-- The space of path matrices — here tested by containment in any
given subspace — is closed under the Hodge action, from any marked
source to any marked target. -/
public lemma in_shadow (h : X.IntegralVariation 0)
    (x y : H.Mark) (t : HT) {g} (hg : g ∈ turns X)
    (S : Submodule ℂ (Mat n)) (hS : ∀ g ∈ turns X, (up g).val ∈ S) :
    ((X.fiber y).action t).val * (up g).val * (((X.fiber x).action t)⁻¹).val ∈ S := by
  have c : ZClosed {a : GL n ℂ | a.val ∈ S} :=
    (zClosed_mat_subspace S).preimage regular_units_val
  have k := z_turn h x y t hg
  exact zClosure_minimal (by rintro _ ⟨m,hm,rfl⟩; exact hS m hm) c k

end OAI.NumberTheory.Transcendence.PeriodBounds.PeriodDetection.FourierArray
