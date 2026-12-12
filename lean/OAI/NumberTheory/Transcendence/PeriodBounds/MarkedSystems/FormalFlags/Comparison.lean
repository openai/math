module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.IntegralFrames
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Basic
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import OAI.NumberTheory.Transcendence.Groups.RSys.Biprod
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.LatticeGerms

/-!
# The two pictures

For *Arithmetic estimates* Lemma 8.11. Two views of a flag over a field:

* by extension of scalars from a flag over the fraction field of R;
* by exhibiting a frame in R adapted to the flag, even invertible
  at the center under a simple factorization condition on R.

Here and throughout: project credits; in particular vector spans,
pivot lemma, FlagInterpolation tape. Includes adaptation of a denominator lemma
from Darts; see `clearBoard`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open Function Matrix FormalFlags Groups

variable {m n K L : Type} [Field K] [Field L] (σ : K →+* L)

namespace FormalFlags.ModuleFlag

variable [Fintype m] [Fintype n] (F : ModuleFlag K m) (G : ModuleFlag K n) (A : Matrix n m K)

lemma scale_injective : Injective (vecScale (n := m) σ) :=
  fun _ _ h => funext fun i => vecSpan_injective σ (congrFun h i)

lemma scale_good : (F.vecScale σ).Good ↔ F.Good := by
  constructor
  · intro h
    exact ⟨fun _ _ e => (vecSpan_le_vecSpan_iff σ).mp (h.anti e),
      h.top.imp fun _ e => vecSpan_injective σ (e.trans (vecSpan_top σ).symm),
      h.bot.imp fun _ e => vecSpan_injective σ (e.trans (vecSpan_bot σ).symm)⟩
  · intro h
    exact ⟨fun _ _ e => vecSpan_mono σ (h.anti e),
      h.top.imp fun i e => by simp [vecScale,e],
      h.bot.imp fun i e => by simp [vecScale,e]⟩

omit [Fintype n] in
lemma scale_map : (F.map A).vecScale σ = (F.vecScale σ).map (A.map σ) :=
  funext fun _ => vecSpan_map ..

lemma scale_comap : (G.comap A).vecScale σ = (G.vecScale σ).comap (A.map σ) :=
  funext fun _ => vecSpan_comap ..

lemma plus_inf [DecidableEq m] [DecidableEq n] :
    F.plus G = F.comap (matFst m n K) ⊓ G.comap (matSnd m n K) := by
  ext i x
  simp only [mem_plus, Pi.inf_apply, Submodule.mem_inf, mem_comap, matFst_mulVec, matSnd_mulVec]

lemma scale_plus : (F.plus G).vecScale σ = (F.vecScale σ).plus (G.vecScale σ) := by
  classical
  rw [plus_inf,plus_inf]
  funext i
  simp only [vecScale,comap,Pi.inf_apply,vecSpan_inf,vecSpan_comap,map_matFst,map_matSnd]

lemma scale_frame (M : Matrix n n K) (d : n → ℤ) :
    (framed M d).vecScale σ = framed (M.map σ) d := by
  funext i
  change vecSpan σ ((FlagInterpolation.std d i).map _) = _
  rw [vecSpan_map,FlagInterpolation.vecSpan_std]
  rfl

lemma frame_good [DecidableEq n] {M : Matrix n n K} (h : IsUnit M) (d : n → ℤ) :
    (framed M d).Good := by
  have e : FlagInterpolation.Shows (framed M d) d M := ⟨h,rfl⟩
  obtain ⟨a,b,c⟩ := e.finite
  exact ⟨a,c,b⟩

lemma frame_smul {a : K} (ha : a ≠ 0) (M : Matrix n n K) (d : n → ℤ) :
    framed (a • M) d = framed M d := by
  have e : (a • M).mulVecLin = a • M.mulVecLin :=
    LinearMap.ext fun _ => smul_mulVec ..
  funext i
  rw [framed,e,Submodule.map_smul _ _ _ ha]
  rfl

end FormalFlags.ModuleFlag

namespace Limits

variable {R : Type} [CommRing R] [IsDomain R]

/-- Away from zero all elements are powers times (local) units. -/
def Soft (r : R →+* K) : Prop :=
  ∃ t : R, ∀ a : R, a ≠ 0 → ∃ (p : ℕ) (b : R), r b ≠ 0 ∧ a = t^p * b

omit [IsDomain R] in
private lemma Soft.divides {r : R →+* K} [(RingHom.ker r).IsPrime] (h : Soft r)
    (x y : Localization.AtPrime (RingHom.ker r)) : x ∣ y ∨ y ∣ x := by
  obtain ⟨t,ht⟩ := h
  let S := Localization.AtPrime (RingHom.ker r)
  have factor (z : S) (hz : z ≠ 0) : ∃ p : ℕ, Associated z (algebraMap R S t ^ p) := by
    obtain ⟨⟨a,u⟩,e⟩ := IsLocalization.surj (RingHom.ker r).primeCompl z
    have h : Associated z (algebraMap R S a) := by
      rw [← e]
      exact associated_mul_unit_right _ _ (IsLocalization.map_units S u)
    obtain ⟨p,b,hb,rfl⟩ := ht a (ne_zero_of_map (h.ne_zero_iff.mp hz))
    rw [map_mul,map_pow] at h
    refine ⟨p,h.trans (associated_mul_unit_right _ _ ?_).symm⟩
    exact (IsLocalization.AtPrime.isUnit_to_map_iff S (RingHom.ker r) b).mpr hb
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  obtain ⟨p,hp⟩ := factor x hx
  obtain ⟨q,hq⟩ := factor y hy
  rcases le_total p q with le|le
  · exact .inl (hp.dvd.trans ((pow_dvd_pow _ le).trans hq.symm.dvd))
  · exact .inr (hq.dvd.trans ((pow_dvd_pow _ le).trans hp.symm.dvd))

variable [Fintype m] [Fintype n]

-- Opening lines adapted from Darts (OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.Cost.Darts, lemma clearM).
omit [IsDomain R] in
lemma clearBoard [DecidableEq n] {S : Type} [CommRing S] [Algebra R S]
    (q : Submonoid R) [IsLocalization q S] {A : Matrix n n S} (ha : IsUnit A) :
    ∃ (B : Matrix n n R) (c : S), IsUnit c ∧
      B.map (algebraMap R S) = c • A ∧ IsUnit (algebraMap R S B.det) := by
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples_of_finite q
    (fun p : n × n => A p.1 p.2)
  choose f hf using h
  let B := Matrix.of fun i j => f (i,j)
  have e : B.map (algebraMap R S) = algebraMap R S d.val • A :=
    Matrix.ext fun i j => (hf (i,j)).trans (Algebra.smul_def _ _)
  have u := IsLocalization.map_units S d
  refine ⟨B,_,u,e,?_⟩
  rw [RingHom.map_det,RingHom.mapMatrix_apply,e,det_smul]
  exact (u.pow _).mul ((isUnit_iff_isUnit_det _).mp ha)

local notation "P" => FractionRing R
local notation "ι" => algebraMap R (FractionRing R)

private lemma Soft.frame [DecidableEq n] {r : R →+* K} (h : Soft r)
    {F : ModuleFlag P n} (hF : F.Good) :
    ∃ (M : Matrix n n R) (d : n → ℤ), r M.det ≠ 0 ∧ framed (M.map ι) d = F := by
  have := RingHom.ker_isPrime r
  let S := Localization.AtPrime (RingHom.ker r)
  obtain ⟨U,d,hU⟩ := hF.exists_integral_frame S h.divides
  obtain ⟨M,c,u,e,v⟩ := clearBoard (RingHom.ker r).primeCompl U.isUnit
  refine ⟨M,d,(IsLocalization.AtPrime.isUnit_to_map_iff S (RingHom.ker r) _).mp v, ?_⟩
  let g := algebraMap S P
  have a : M.map ι = (M.map (algebraMap R S)).map g :=
    Matrix.ext fun _ _ => IsScalarTower.algebraMap_apply R S P _
  have b : (c • U.val).map g = g c • U.val.map g :=
    Matrix.ext fun _ _ => map_mul g _ _
  rw [a,e,b,ModuleFlag.frame_smul (u.map g).ne_zero,hU]

/-- Passage from the coefficient ring to a field. -/
structure Aspect (R K : Type) [CommRing R] [Field K] where
  val : R →+* K
  inj : Injective val

namespace Aspect

variable (A : Aspect R K)

def lift : P →+* K := IsFractionRing.lift A.inj

lemma lift_ι (a : R) : A.lift (ι a) = A.val a := IsFractionRing.lift_algebraMap ..

omit [Fintype n] [Fintype m] in
lemma lift_mat (B : Matrix n m R) : (B.map ι).map A.lift = B.map A.val :=
  Matrix.ext fun _ _ => A.lift_ι _

omit [IsDomain R] in
lemma unit [DecidableEq n] {M : Matrix n n R} (h : M.det ≠ 0) :
    IsUnit (M.map A.val) := by
  rw [isUnit_iff_isUnit_det]
  exact (A.val.map_det M) ▸ isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ A.inj).mpr h)

/-- The flag is good, and comes from a flag over the smaller field. -/
structure Display (F : ModuleFlag K n) : Prop where
  good : F.Good
  lift : ∃ G : ModuleFlag P n, G.vecScale A.lift = F

lemma scale_frame (M : Matrix n n R) (d : n → ℤ) :
    (framed (M.map ι) d).vecScale A.lift = framed (M.map A.val) d := by
  rw [ModuleFlag.scale_frame,A.lift_mat]

lemma display_frame [DecidableEq n] {M : Matrix n n R} (h : M.det ≠ 0) (d : n → ℤ) :
    A.Display (framed (M.map A.val) d) :=
  ⟨ModuleFlag.frame_good (A.unit h) d, _, A.scale_frame ..⟩

lemma Display.bright_frame {A : Aspect R K} [DecidableEq n] {F : ModuleFlag K n}
    (h : A.Display F) {r : R →+* L} (hr : Soft r) :
    ∃ (M : Matrix n n R) (d : n → ℤ), r M.det ≠ 0 ∧ framed (M.map A.val) d = F := by
  obtain ⟨G,rfl⟩ := h.lift
  obtain ⟨M,d,e,rfl⟩ := hr.frame ((ModuleFlag.scale_good ..).mp h.good)
  exact ⟨M,d,e,(A.scale_frame ..).symm⟩

end Aspect

end Limits

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
