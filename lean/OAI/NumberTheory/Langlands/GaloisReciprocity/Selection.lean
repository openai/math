module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.ReciprocityProof
public import OAI.NumberTheory.Langlands.GaloisReciprocity.LiftFactors
public import OAI.NumberTheory.Langlands.GeoWeightsPurity

import OAI.NumberTheory.Langlands.LocOps
import OAI.NumberTheory.Langlands.FRep.SimpleBase

/-!
# Matching with multiplicities

Isobars in this file can mix weights (so we take multisets of
*real* twists of cuspidals, not just the unitary isobars of P6).
Selection of constituents, deduced already from weak lifting.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open GlobalLanglandsGroup Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {X Y : FRep (QpBar p) (AbsGal F)} {P Q : Param (ZF K e)}

variable (F) in
structure RealFactor where
  rank : ℕ
  pos : 0 < rank
  cusp : RealCusp F rank

instance (σ : RealFactor F) : NeZero σ.rank := ⟨σ.pos.ne'⟩

def realSum (s : Multiset (RealFactor F)) (v : FinPlace F) :=
  (s.map fun σ : RealFactor F => σ.cusp.params.finite v).sum

/-- The polynomial criterion at almost all places. -/
def Joint (ι : QpBar p ≃+* ℂ) (X : FRep (QpBar p) (AbsGal F)) (s : Multiset (RealFactor F)) :
    Prop :=
  ∀ᶠ v : FinPlace F in cofinite,
    (realSum s v).rep.euler ((WeilDegree.frob _)⁻¹, 1) =
      (X.euler v.gFrob).map ι.toRingHom

variable [PeriodRings]

/-- Matching a simple constituent. -/
def Partner (ι : QpBar p ≃+* ℂ) (σ : RealFactor F) (u : FRep.Irr (QpBar p) (AbsGal F)) : Prop :=
  IrredGeom σ.rank u.out ∧ Reciprocal ι u.out σ.cusp ∧
    ∃ w : ℤ, -u.out.arithWeight = ↑w ∧ σ.cusp.exponent = -(w : ℝ)/2

variable (F ι) in
structure ConstituentSelection : Prop where
  paired {s : Multiset (RealFactor F)} {X : FRep (QpBar p) (AbsGal F)} :
    X.Geometric → Joint ι X s →
    ∃ m : Multiset (RealFactor F × FRep.Irr (QpBar p) (AbsGal F)),
      m.map Prod.fst = s ∧ m.map Prod.snd = X.factors ∧ ∀ z ∈ m, Partner ι z.1 z.2
  unique {s : Multiset (RealFactor F)} {X Y : FRep (QpBar p) (AbsGal F)} :
    X.Geometric → Y.Geometric → Joint ι X s → Joint ι Y s → X.ss.Iso Y.ss

omit [PeriodRings] in
private lemma pair_maps {A B C : Type*} (f : A → C) (g : B → C)
    (s : Multiset A) (t : Multiset B) (h : s.map f = t.map g) :
    ∃ m : Multiset (A × B),
      m.map Prod.fst = s ∧ m.map Prod.snd = t ∧ ∀ z ∈ m, f z.1 = g z.2 := by
  induction s using Multiset.induction generalizing t with
  | empty =>
    obtain rfl : t = 0 := by simpa using h.symm
    exact ⟨0, by simp⟩
  | cons a s ih =>
    rw [Multiset.map_cons] at h
    have : f a ∈ t.map g := by rw [← h];simp
    obtain ⟨b, hb, he⟩ := Multiset.mem_map.mp this
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hb
    rw [Multiset.map_cons, he, Multiset.cons_inj_right] at h
    obtain ⟨m, hm, hm', hz⟩ := ih t h
    exact ⟨(a, b) ::ₘ m, by simpa [hm, hm', he] using hz⟩

omit [PeriodRings] in
private lemma pair_rel {A B C : Type*} (f : A → C) (g : B → C)
    (s : Multiset A) (t : Multiset B) (h : s.map f = t.map g)
    (r : A → B → Prop) (hr : ∀ a b, b ∈ t → f a = g b → r a b) :
    ∃ m : Multiset (A × B),
      m.map Prod.fst = s ∧ m.map Prod.snd = t ∧ ∀ z ∈ m, r z.1 z.2 := by
  obtain ⟨m, hm, rfl, hz⟩ := pair_maps f g s t h
  exact ⟨m, hm, rfl, fun z hu => hr _ _ (Multiset.mem_map.mpr ⟨_, hu, rfl⟩) (hz z hu)⟩

variable [HasCoeff K] [ParamCorr K] [RealCuspCorr K] [LocCompatible K]
variable (K e)

omit [PeriodRings] in
lemma joint_iff (s : Multiset (RealFactor F)) :
    Joint ι X s ↔ Satake ι X (s.map fun σ : RealFactor F => σ.cusp.coeff K e).sum := by
  have he v : realSum s v = (s.map fun σ : RealFactor F => σ.cusp.coeff K e).sum.locFin v := by
    unfold realSum
    induction s using Multiset.induction with
    | empty => simp
    | cons σ s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons, ih,
        realCusp_params K e]
      simp
  simp_rw [Joint, he, euler_map_eq_roots_iff, Satake, Param.gFrobRoots_eq]
  rfl

include K e

private lemma partner_factor [GeoAPI] [GeoWeightPurity] [SatakeAPI K]
    (hl : Liftable K e ι X) {σ : RealFactor F} {u : FRep.Irr (QpBar p) (AbsGal F)}
    (hf : u ∈ X.factors) (he : σ.cusp.coeff K e = autFactor K e ι u) :
    Partner ι σ u := by
  have hs := (hl.factor hf).2
  rw [← he] at hs
  have hg := hl.factor_geometric hf
  obtain ⟨w, hw⟩ := hg.simple_weight u.simple_out ι
  refine ⟨⟨u.simple_out, hg, hs.dim.symm.trans (RealCuspCorr.dim e σ.cusp)⟩,
    (reciprocal_iff K e _).mpr hs, w, neg_eq_iff_eq_neg.mpr
      (hg.arithWeight_eq hw u.simple_out.dim_pos), ?_⟩
  rw [neg_div, ← add_eq_zero_iff_eq_neg, ← RealCuspCorr.unitary (K := K) e]
  push_cast
  exact (hs.hasWeight_iff w).mpr hw

theorem constituentSelection [GeoAPI] [GeoWeightPurity] [SatakeAPI K] [Weak K] :
    ConstituentSelection F ι where
  unique hx hy h h' :=
    Satake.ss_unique hx hy ((joint_iff K e _).mp h) ((joint_iff K e _).mp h')
  paired {s X} hx h := by
    have hl := Weak.lift K e ι hx
    have hm := selection hl _ (fun P hp => by
      obtain ⟨σ, _, rfl⟩ := Multiset.mem_map.mp hp
      exact RealCuspCorr.simple e σ.cusp) ((joint_iff K e _).mp h)
    exact pair_rel _ _ _ _ hm _ (fun _ _ => partner_factor K e hl)

omit K e in
variable (ι) in
/-- Individual parity conclusion, in particular the rational inverse
for unitary weight-zero L-algebraic cusps. No need to specify dimension
or simplicity in testing uniqueness. -/
def HasRealization {n : ℕ} (σ : RealCusp F n) : Prop :=
  ∃ X, IrredGeom n X ∧ Reciprocal ι X σ ∧
    (∃ w : ℤ, -X.arithWeight = ↑w ∧ σ.exponent = -(w : ℝ)/2) ∧
    ∀ Y, Y.Geometric → Reciprocal ι Y σ → X.Iso Y

variable [SatakeAPI K] [LiftAPI K] [Weak K]
variable {n : ℕ} [NeZero n]

theorem Reciprocal.irred {σ : RealCusp F n} (h : Reciprocal ι X σ) (hx : X.Geometric) :
    IrredGeom n X := by
  have hs := (reciprocal_iff K e _).mp h
  have hl := Weak.lift K e ι hx
  refine ⟨hl.simple_iff.mp ?_, hx, hs.dim.symm.trans (RealCuspCorr.dim _ _)⟩
  rw [hs.aut_eq]
  exact RealCuspCorr.simple _ _

theorem hasRealization [LocalWDData] (h : Reciprocity F ι n) {σ : RealCusp F n}
    (ha : σ.LAlg) : HasRealization ι σ := by
  obtain ⟨X, hx, hm⟩ := h.backward ha
  obtain ⟨_, w, hw⟩ := h.all_places hx hm
  exact ⟨X, hx, hm, ⟨w, hw.weight, hw.exponent⟩, fun _ hy hm' => h.unique hx (hm'.irred K e hy) hm hm'⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity
