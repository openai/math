module

public import OAI.NumberTheory.Transcendence.Deep.Integral.PrimitiveSpec
public import OAI.NumberTheory.Transcendence.Deep.Integral.PrimitiveLift
public import OAI.NumberTheory.Transcendence.Deep.TraySh.Compare
public import OAI.NumberTheory.Transcendence.Deep.Et.FiniteCell
public import OAI.NumberTheory.Transcendence.Deep.Et.Continuity
public import OAI.NumberTheory.Transcendence.Deep.Primitive.ValCoherence
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Proof of the integral period comparison

Combine extension of primitive comparison through period coefficients
with adic strictness, finiteness and extension of scalars.
-/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry Function

namespace OAI.NumberTheory.Transcendence

attribute [local irreducible] CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg

namespace CDGASh.only

variable {S : Site} (R : RingSh S)

def ofSingle : (R.toAbSh.single 0).Hom (only R).cx where
  app q := CDGA.only.ofSingle (R.stalk q)
  map _ _ _ h := h

def toSingle : (only R).cx.Hom (R.toAbSh.single 0) where
  app q := CDGA.only.toSingle (R.stalk q)
  map _ _ _ h := h

lemma toSingle_comp : (toSingle R).comp (ofSingle R) = .id _ := rfl

lemma ofSingle_comp : (ofSingle R).comp (toSingle R) = .id _ := rfl

lemma ofSingle_rg : (ofSingle R).rg.Qiso := by
  intro i
  refine bijective_iff_has_inverse.mpr ⟨(toSingle R).rg.H i, fun x => ?_, fun x => ?_⟩
  · rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← CxSh.Hom.rg_comp,
      toSingle_comp, CxSh.Hom.rg_id, Cx.Hom.id_H]; rfl
  · rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← CxSh.Hom.rg_comp,
      ofSingle_comp, CxSh.Hom.rg_id, Cx.Hom.id_H]; rfl

end CDGASh.only

namespace Deep.PD

variable (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [FontaineBase p R] (L N : ℕ∞)

lemma adic_complete : IsAdicComplete (IsLocalRing.maximalIdeal ℤ_[p]) (PD p R L N) := by
  rw [← IsAdicComplete.map_algebraMap_iff (S := PD p R L N),
    PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast,
    ← Whole.iff]
  exact whole ..

lemma flat_complete : Module.Flat ℤ_[p] (PD p R L ⊤) := by
  suffices Module.IsTorsionFree ℤ_[p] (PD p R L ⊤) by infer_instance
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  intro x m h
  by_cases hx : x = 0
  · exact .inl hx
  have reg : IsRegular (algebraMap ℤ_[p] (PD p R L ⊤) x) := by
    rw [PadicInt.unitCoeff_spec hx, map_mul, map_pow, map_natCast]
    exact (((PadicInt.unitCoeff hx).isUnit.map _).isRegular).mul ((regular p R L).pow _)
  exact .inr (reg.1 (show _ * m = _ * 0 by rw [mul_zero, ← Algebra.smul_def, h]))

end Deep.PD

namespace Deep.PM

attribute [local irreducible] TraySh.U TraySh.U.map TraySh.U.base

universe u v
variable {J : Type u} [Category.{v} J] {G : J ⥤ PairScheme}
variable (p : ℕ) [Fact p.Prime] (s : Cut) (n : ℕ) [Admissible p G]
variable {R : Type} [CommRing R] [FontaineBase p R] (u : ValBase G R)

/-- Identify the comparison arrow at each vertex before RG. -/
lemma over_scal (j : J) :
    ((scal p s n u).app j).over ((toEt G).app j) =
      (CDGASh.only.ofSingle ((testPD p (u.π j) s n).val)).arrow.comp
        (testPD p (u.π j) s n).cx :=
  CxSh.Arrow.ext (Geom.comp_id _).symm (fun _ => .refl _)

lemma étRaw_of_pass (W : Cell J)
    (h : ∀ x, (testPD p (u.π (W.X x)) s n).Pass) (i : ℤ) : Bijective (étRaw p s n u W i) := by
  refine W.qiso_cohNat (f := (scal p s n u).fromEtCx (toEt G)) (fun x => ?_) i
  rw [CDGACoeffs.ConstMap.fromEtCx_app, over_scal]
  let A := testPD p (u.π (W.X x)) s n
  change ((CDGASh.only.ofSingle A.val).arrow.comp A.cx).rg.Qiso
  rw [CxSh.Arrow.rg_comp, CxSh.Hom.rg_arrow]
  exact (CDGASh.only.ofSingle_rg _).comp (h x)

attribute [local irreducible] tray

lemma ét_of_raw [Tray.Poincare.{0}] (W : Cell J) (i : ℤ)
    (h : Bijective (étRaw p s n u W i)) : Bijective (ét p s n u W i) := by
  rw [show ⇑(ét p s n u W i) =
    (basePlus p s n G).hcell W i ∘ étRaw p s n u W i from funext (ét_eq_raw p s n u)]
  exact ((TrayCoeffs.plusBase_fq (vCoeffs_at p s n G)
    (vCoeffs_safe p s n G _)).bijective_hcell W i).comp h

lemma correct_of_red [Tray.Poincare.{0}] (W : Cell J) (i : ℤ)
    [∀ n, Finite (W.etTowerX (left G) p i n)]
    (cs : ∀ x, CohCompactSite.{1,0,0} (EtSite ((left G).obj (W.X x))))
    (ct : ∀ x, CohCompactSite.{1,0,0} (ValSite (G.obj (W.X x))))
    (red : ∀ x, (testRed p (u.π (W.X x))).Pass) :
    Correct p s u W i := by
  have raw (n) := étRaw_of_pass p s n u W
    (fun x => pass_PD p _ (cs x) (ct x) (red x) s n) i
  have bij (n) := ét_of_raw p s n u W i (raw n)
  have := PD.flat_complete p R s.len
  have := PD.adic_complete p R s.len ⊤
  have recd := W.isRecordLimit (left G) i (PD.zmod p R s.len) PD.proj
    (fun e => PD.lower le_rfl (by exact_mod_cast e))
    cs (W.strict_etTowerX _ p i) PD.proj_surj
    (fun _ _ h => by
      obtain ⟨b, rfl⟩ := (PD.proj_zero _).mp h
      exact ⟨b, by rw [nsmul_eq_mul, Nat.cast_pow]⟩)
    (fun _ => PD.proj_lower _)
  refine ⟨raw, bij, ?_, ?_, ?_⟩
  · intro n x
    rw [period_eq, map_eq_zero_iff _ (bij n).1]
    exact recd.kernel n x
  · intro x y h
    exact recd.unique (fun n => (bij n).1 (h n))
  · intro y h
    choose f hf using fun n => (bij n).2 (y n)
    obtain ⟨x, hx⟩ := recd.surj f (fun {m n} e => (bij m).1
      ((lower_ét p u (le_refl s) e (f n)).symm.trans (by rw [hf, h, hf])))
    exact ⟨x, fun n => (congrArg (ét p s n u W i) (hx n)).trans (hf n)⟩

/-! ## Geometry and conclusion -/

section
variable {K : Type} [Field K] {V : ValuationSubring K}
variable {u : ValBase G V} {W : Cell J}

omit [Admissible p G] in
lemma Good.sft (h : Good u W) (x : W.ι) :
    ∃ f : (left G).obj (W.X x) ⟶ Sp K, IsSFT f := by
  obtain ⟨f, hf, -⟩ := h x
  exact ⟨f.left, hf⟩

omit [Admissible p G] in
lemma Good.qcqs (h : Good u W) (x : W.ι) : PairQCQS (G.obj (W.X x)) := by
  obtain ⟨f, hl, hr, -⟩ := h x
  have : IsAffine (valBase V).left := inferInstanceAs (IsAffine (Sp K))
  have : IsAffine (valBase V).right := inferInstanceAs (IsAffine (Sp V))
  exact ⟨(quasiCompact_iff_compactSpace f.left).mp inferInstance,
    quasiSeparatedSpace_of_quasiSeparated f.left,
    (quasiCompact_iff_compactSpace f.right).mp inferInstance,
    quasiSeparatedSpace_of_quasiSeparated f.right⟩

omit [Admissible p G] in
lemma Good.red [CharZero K] [IsAlgClosed K] [PrimitiveComparison]
    (h : Good u W) (x : W.ι) : (testRed p (u.π (W.X x))).Pass := by
  obtain ⟨f, hl, hr, e⟩ := h x
  rw [Test.Pass, testRed_cx, ← e]
  exact PrimitiveComparison.qiso f p (NeZero.ne p)

end

theorem Primitive.assemblyStep [PrimitiveComparison] [ValCompactness]
    [SiteTower.Continuity.{1,1,0,0,0}] [Tray.Poincare.{0}] [EtFinite] : Primitive.{u,v} where
  correct {K} _ _ _ {V} p _ s {J} _ {G} _ {u} {W} h i := by
    have := W.finite_etTowerX (left G) p i h.sft
    refine correct_of_red p s u W i (fun x => ?_) (fun x => (h.qcqs x).cohCompactSite)
      (Good.red p h)
    obtain ⟨_, _, -⟩ := h.qcqs x
    exact EtSite.cohCompactSite (G.obj (W.X x)).left

end Deep.PM
end OAI.NumberTheory.Transcendence
