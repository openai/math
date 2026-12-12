module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.KugaPole
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.DetectorTateSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.DetectorPairs
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.KugaExt
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import OAI.NumberTheory.Transcendence.Geo.Log.StrictSmooth
import OAI.NumberTheory.Transcendence.Geo.Log.VB
import OAI.NumberTheory.Transcendence.Geo.Log.WedgeSh
import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion

/-!
# Cubic formula and detector readings

`Cubic.exists_sheet`: existence of a closed middle form for
the rational cusp form input, satisfying the cubic formula
on the affine chart. Application of the pole criterion.

`AnnulusTest.reading`: the reading attached to that sheet
recovers the q-expansion (given a scaling property for
multiplication-by-level applied to the form; we will
verify it analytically).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms

open AlgebraicGeometry CategoryTheory
open Detector MixedTate.Elliptic Geo

variable {M n : ℕ} {T : KSModel M}

namespace Kuga.Cubic

variable {R : Type} [CommRing R]

/-- Cubic formula over a possibly non-local ring. -/
lemma IsKS.globalEval_eq {X : SchFT ℚ} {A : Input T n} {j : (T.kuga n).X ⟶ X.X}
    [IsOpenImmersion j] {s : (gforms X).E (n+1)} (hs : IsKS (fam X) A j s)
    {w : (T.kuga n).X.pt R} (hw : Good T w) :
    ((globalEval X (j.pt w)).f (n+1) s).val = atKS A (ad R) w := by
  let x := j.pt w
  let b := pointBase X x
  apply adRaw_injective b
  rw [adRaw_globalEval]
  funext z
  let D := (aff b).diff.stalk z
  let g := ((Sp R).ptOs z).toRingHom
  let l : (ad R).cdga.Hom D.cdga := (CDGA.familyEval _ z).comp (adRaw b)
  change _ = l.f _
  have hl (r) : l.f ((ad R).of r) = D.of (g r) := by
    change (adRaw b).f _ z = _
    rw [adRaw_of]
    rfl
  rw [LogFam.Map.raw_apply, map_atKS A (ad R) D g l hl hw]
  refine hs.map (R := (Sp R).Os z) D (x.hom z) (x.hom.mapOs z) _ (Diff.Allows.map_of _) (hw.map g) ?_
  change j.pt (w.map ((Sp R).ptOs z).toRingHom) =
    (X.X.ptOs (x.hom z)).map (x.hom.mapOs z)
  rw [Scheme.pt.pt_map, ← Scheme.pt.pt_hom, Sp.pt_toRingHom, Scheme.pt_ptOs]

section

variable {P : Prelog R} (D : Diff P)

private lemma eval_dx (v : D.Omega →ₗ[R] R) (l) (x)
    (h : ∀ y ∈ l, y (D.dx x) = 0) (a) :
    D.eval (v :: l) (D.Dx x * a) = v (D.dx x) * D.eval l a :=
  D.eval_cons_of_forall_zero _ _ _ h _

private lemma eval_fiber
    (s : R) (v : Fin n → D.Omega →ₗ[R] R) (x y : Fin n → R)
    (hy : ∀ i, IsUnit (y i))
    (hx : ∀ i j, v j (D.dx (x i)) = if i = j then s * y i else 0) :
    D.eval (List.ofFn v) (wed D (List.ofFn fun i => (x i, y i))) = s ^ n := by
  induction n with
  | zero => simp [wed]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, wed_cons, fiber, smul_mul_assoc, map_smul,
      eval_dx, hx, ite_eq_left rfl]
    · rw [ih (fun i => v i.succ) (fun i => x i.succ) (fun i => y i.succ) (fun i => hy _)]
      · rw [smul_eq_mul, ← mul_assoc, mul_comm s, ← mul_assoc,
          Ring.inverse_mul_cancel _ (hy _), one_mul, pow_succ']
      · simp [hx]
    · intro z hz
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
      rw [hx, ite_eq_right (Fin.succ_ne_zero i).symm]

/-- Listening to a cubic expression evaluates its beta in the
base direction, times the scaling factor in each fiber. -/
lemma eval_ks
    (b : D.Omega →ₗ[R] R) (v : Fin n → D.Omega →ₗ[R] R)
    (s c p q h : R) (x y : Fin n → R)
    (hd : IsUnit (disc p q)) (hy : ∀ i, IsUnit (y i))
    (hp : ∀ i, v i (D.dx p) = 0) (hq : ∀ i, v i (D.dx q) = 0)
    (hb : c * (2 * p * b (D.dx q) - 3 * q * b (D.dx p)) = disc p q * s ^ 2)
    (hx : ∀ i j, v j (D.dx (x i)) = if i = j then s * y i else 0) :
    D.eval (b :: List.ofFn v) (ks D c p q h x y) = h * s ^ (n+2) := by
  rw [ks, beta, smul_mul_assoc, sub_mul, smul_mul_assoc, smul_mul_assoc, map_smul,
    map_smul, map_sub, map_smul, map_smul, eval_dx, eval_dx, eval_fiber D s v x y hy hx]
  · simp only [smul_eq_mul]
    trans h * ((Ring.inverse (disc p q) *
      (c * (2 * p * b (D.dx q) - 3 * q * b (D.dx p)))) * s ^ n)
    · ring
    rw [hb, ← mul_assoc (Ring.inverse _), Ring.inverse_mul_cancel _ hd, one_mul,
      pow_add, mul_comm (s^2)]
  · simpa using hp
  · simpa using hq

end

end Kuga.Cubic

namespace Detector.Tate.AnnulusTest

open Kuga.Cubic Vertex UpperHalfPlane ModularForm

variable {B : Box n} (a : AnnulusTest T B)
variable {X : SchFT ℚ}

def pre : (T.kuga n).X.pt (B.R (full n)) :=
  T.kAbs a.base a.preE

lemma pre_base : Kuga.Cubic.base T a.pre = a.base :=
  T.kAbs_base ..

lemma pre_proj (i) : proj T a.pre i = (a.preE i).val :=
  T.kAbs_proj ..

lemma good : Good T a.pre where
  aff i := by rw [pre_proj]; exact a.affine i
  unit i := by rw [pre_proj]; exact a.unit_y i

def pt (j : T.kuga n ⟶ X) : X.X.pt (B.R (full n)) :=
  j.hom.pt ((T.kScale (fun _ => M)).hom.pt a.pre)

lemma pt_faces (j : T.kuga n ⟶ X) : B.Faces (a.pt j) := by
  intro b f g
  unfold pt pre
  rw [T.kScale_kAbs, ← Scheme.pt.pt_map, ← Scheme.pt.pt_map]
  refine congrArg j.hom.pt (T.kuga_hom_pt_ext ?_ ?_)
  · rw [Scheme.pt.pt_map, Scheme.pt.pt_map, T.kAbs_base, a.base_faces f g]
  · intro i
    rw [Scheme.pt.pt_map, Scheme.pt.pt_map, T.kAbs_proj, natCast_zsmul, a.faces f g]

lemma active : (full n).active = List.ofFn id := by
  rw [Vertex.active, List.ofFn_id, ← Fin.sort_univ]
  simp [Vertex.rem, full]

lemma Reval (A : Input T n) :
    B.Reval (atKS A (ad _) a.pre) = a.base.ev A.h * a.scale ^ (n+2) := by
  rw [Box.Reval, active, List.map_ofFn, Function.comp_id, atKS, pre_base,
    Subsingleton.elim (T.Y.π.pt a.base).toRingHom (algebraMap ℚ _)]
  simp only [pre_proj]
  refine eval_ks _ _ _ _ _ _ _ _ _ _ (unit_disc T _) a.unit_y ?_ ?_ ?_ ?_
  · simpa using a.Dbase T.p T.reg_p
  · simpa using a.Dbase T.q T.reg_q
  · simpa only [Box.Rvec_dx, disc] using a.beta
  · simpa using a.Dx

/-- The coefficient reading is the q-expansion, up to the factor
from multiplying the test point by M. -/
lemma reading {j : T.kuga n ⟶ X} [IsOpenImmersion j.hom]
    {A : Input T n} {s : (gforms X).E (n+1)} (hs : IsKS (fam X) A j.hom s)
    (hscale :
      ((NΓ ℚ).map (T.kScale (fun _ => M) ≫ j).op).f _ s =
        (M ^ n) • ((NΓ ℚ).map j.op).f _ s)
    (m : ℕ) :
    (B.reading X (a.pt j) s m : ℂ) = (M : ℂ) ^ n * (qExpansion 1 A.f).coeff m := by
  rw [Box.reading_apply, pt, ← Scheme.pt.pt_comp, ← SFT.comp_hom, ← globalEval_map,
    hscale, map_nsmul, globalEval_map]
  change (B.Rread m ((M^n) • ((globalEval X (j.hom.pt a.pre)).f _ s).val) : ℂ) = _
  rw [map_nsmul, hs.globalEval_eq a.good, nsmul_eq_mul, Rat.cast_mul, Rat.cast_natCast,
    Nat.cast_pow, Box.Rread_apply, Reval, a.extract (n+2) A.f A.h A.reg A.eqn]

end Detector.Tate.AnnulusTest

namespace Kuga.Cubic

variable {X : SchFT ℚ} [Smooth X.π]
variable (j : T.kuga n ⟶ X) [IsDominant j.hom]

include j

lemma integral : IsIntegral X.X := by
  have : IrreducibleSpace X.X := by
    apply (irreducibleSpace_def _).mpr
    change IsIrreducible (Set.univ : Set X.X)
    rw [← j.hom.denseRange.closure_range, ← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ _).image _ j.hom.continuous.continuousOn).closure
  have := Smooth.isReduced X.π
  exact isIntegral_of_irreducibleSpace_of_isReduced _

variable [IsOpenImmersion j.hom]

lemma dim (x : X.X) : X.π.rdim x = n + 1 := by
  refine j.hom.denseRange.induction_on x
    (isClosed_eq X.π.isLocallyConstant_rdim.continuous continuous_const) ?_
  intro y
  have h := T.dim_kuga y
  rwa [← j.over, Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale, zero_add] at h

private lemma subsingleton : Subsingleton ((fam X).secCx.E (n+1+1)) where
  allEq a b := by
    apply (fam X).rawVal_injective
    funext x
    have := (fam X).piece_subsingleton_of_strict
      (LogSch.unitsMap_strict X.π x) (X.π.smoothAt x)
      (i := n+1+1) (by change (X.π.rdim x : ℤ) < _; rw [dim j x]; omega)
    exact congrArg (fun z => z.val) (Subsingleton.elim
      (⟨_, (fam X).rawVal_deg a x⟩ : ((fam X).diff.stalk x).cdga.Piece (n+1+1))
      ⟨_, (fam X).rawVal_deg b x⟩)

lemma exists_sheet (A : Input T n) :
    ∃ s : Sheet X (n+1), IsKS (fam X) A j.hom s.val := by
  have : IsIntegral (fam X).X := integral j
  have reg := X.π.isRegularLocalRing
  have vb := (fam X).vb_of_strict (LogSch.unitsMap_strict _) (inferInstanceAs (Smooth X.π))
  have normal (x : X.X) : IsIntegrallyClosed (X.X.Os x) := by
    have : IsRegularLocalRing (X.X.Os x) := reg x
    have : IsDomain (X.X.Os x) := IsRegularLocalRing.isDomain _
    have : UniqueFactorizationMonoid (X.X.Os x) :=
      IsRegularLocalRing.uniqueFactorizationMonoid _
    infer_instance
  obtain ⟨s, hs⟩ := exists_isKS (fam X) A j.hom
    (fun x => inferInstanceAs (IsNoetherianRing (X.X.Os x))) normal vb.piece
    (fun x => (X.π.pt (X.X.ptOs x)).toRingHom)
  exact ⟨⟨s, (subsingleton j).allEq ((fam X).secCx.d rfl s) 0⟩, hs⟩

end Kuga.Cubic
end OAI.NumberTheory.Transcendence.MumfordTate.CForms
