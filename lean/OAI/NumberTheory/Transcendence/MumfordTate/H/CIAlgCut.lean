module

import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgDualCut
public import OAI.NumberTheory.Transcendence.Geo.QC.PSpace

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgCohomSpec
import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgCriterion
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Rdim
import OAI.NumberTheory.Transcendence.Geo.Ideal.Map
import OAI.NumberTheory.Transcendence.Geo.Ideal.Hypersurface
import OAI.NumberTheory.Transcendence.Geo.Ideal.Smooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed
import OAI.NumberTheory.Transcendence.Geo.Proj.General
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness

/-!
# Reaching a good complete intersection by regular cuts

* `Checkpoint f` is a factorization of X=scheme(f) → projective space.
* `Checkpoint.Remaining S`: the checkpoint has the right dimension
  and X is defined in it by equations still on the list (set S).
* Over an infinite field, this condition continues to hold after a
  suitable regular cut, removing a maximal-degree index from S.
* Start with projective space and the full list; when the list is empty
  the checkpoint is isomorphic to X.
* Finally use the cuts-induction to deduce line-bundle cohomology
  for positive-dimensional good complete intersections. This is
  `CICohom`.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Function Filter

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Eqns

section Test

variable {X : Scheme.{0}} [IsLocallyNoetherian X]

variable {α : Type} {l : Filter α}

private theorem regular_affine {U : X.Opens} (hU : IsAffineOpen U)
    (s : α → Γ(X,U))
    (h : ∀ x hx, ∀ᶠ a in l, IsRegular (X.germOs U x hx (s a))) :
    ∀ᶠ a in l, ∀ x hx, IsRegular (X.germOs U x hx (s a)) := by
  have : IsNoetherianRing Γ(X,U) := IsLocallyNoetherian.component_noetherian ⟨U,hU⟩
  have : ∀ᶠ a in l, ∀ p ∈ associatedPrimes Γ(X,U) Γ(X,U), s a ∉ p := by
    apply (associatedPrimes.finite ..).eventually_all.mpr
    intro p hp
    obtain ⟨hp,t,rfl⟩ := isAssociatedPrime_iff.mp hp
    obtain ⟨x,hx,e⟩ : ∃ x hx, X.germOs U x hx t ≠ 0 := by
      by_contra! bad
      apply hp.ne_top
      rw [Ideal.eq_top_iff_one, Submodule.mem_colon_singleton, one_smul]
      exact X.germOs_ext (fun x hx => by rw [bad, map_zero])
    filter_upwards [h x hx] with a ha hm
    have : s a * t = 0 := Submodule.mem_colon_singleton.mp hm
    exact e (ha.left (by dsimp only; rw [← map_mul, this, map_zero, mul_zero]))
  filter_upwards [this] with a ha x hx
  have hs : s a ∈ nonZeroDivisors Γ(X,U) := by
    by_contra hn
    change s a ∈ (nonZeroDivisors Γ(X,U) : Set _)ᶜ at hn
    rw [← biUnion_associatedPrimes_eq_compl_nonZeroDivisors, Set.mem_iUnion₂] at hn
    exact hn.elim fun p ⟨hp,e⟩ => ha p hp e
  let := (X.germOs U x hx).toAlgebra
  let p := (hU.primeIdealOf ⟨x,hx⟩).asIdeal
  have : IsLocalization p.primeCompl (X.Os x) := hU.isLocalization_stalk ⟨x,hx⟩
  rw [isRegular_iff_mem_nonZeroDivisors]
  exact IsLocalization.nonZeroDivisors_le_comap p.primeCompl (X.Os x) hs

private theorem eventually_regular [CompactSpace X] (L : X.Line) (s : α → X.Raw)
    (hs : ∀ a, L.Reg (s a))
    (h : ∀ x, ∀ᶠ a in l, IsRegular (s a x)) :
    ∀ᶠ a in l, ∀ x, IsRegular (s a x) := by
  suffices ∀ᶠ a in l, ∀ x ∈ (Set.univ : Set X), IsRegular (s a x) by simpa
  refine isCompact_univ.induction_on (p := fun t => ∀ᶠ a in l, ∀ x ∈ t, IsRegular (s a x))
    (by simp) (fun _ _ e h => h.mono fun _ h x hx => h x (e hx))
    (fun _ _ e h => (e.and h).mono fun _ hh x hx => Or.elim hx (hh.1 x) (hh.2 x)) ?_
  intro x _
  obtain ⟨u,hu⟩ := L.exists_frame' x
  obtain ⟨_,⟨U,hU,rfl⟩,hx,e⟩ := X.isBasis_affineOpens.mem_nhds_iff.mp hu.eventually
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (U.isOpen.mem_nhds hx), ?_⟩
  let frame : X.𝒪.Rawˣ := u
  have hfr : L.RegOn U frame.val := fun _ h => e h
  choose t ht using fun a => (hfr.frame_iff'.mp (fun _ _ => hs a _)).exists_section
  have eqv (a x hx) : IsRegular (X.germOs U x hx (t a)) ↔ IsRegular (s a x) := by
    rw [ht, Pi.mul_apply, isRegular_mul_iff]
    exact and_iff_right ((u⁻¹).isUnit.map (Pi.evalRingHom _ x)).isRegular
  exact (regular_affine hU t (fun x hx => (h x).mono fun a => (eqv a x hx).mpr)).mono
    fun a ha x hx => (eqv a x hx).mp (ha x hx)

end Test

variable {P : Format} {K : Type} [Field K]

local notation "PP" => (Sp K ⨯ PSpace P.J : Scheme)
local notation "Pol" => MvPolynomial P.J K

structure Checkpoint (f : Eqns P K) where
  Y : Scheme.{0}
  emb : Y ⟶ PP
  incl : f.scheme.X ⟶ Y
  comm : incl ≫ emb = f.project
  closed : IsClosedImmersion emb

attribute [instance] Checkpoint.closed

namespace Checkpoint

variable {f : Eqns P K} (C : Checkpoint f)

abbrev π : C.Y ⟶ Sp K := C.emb ≫ prod.fst
def L : C.Y.Line := C.emb.lineMap (PSpace.relO1 _ _)
def pol : Pol →+* C.Y.Raw := C.emb.rawMap.comp PSpace.poly

theorem reg_pol {d : ℕ} {p : Pol} (hp : p.IsHomogeneous d) :
    (C.L ^ d).Reg (C.pol p) := by
  rw [L, ← map_pow]
  exact (PSpace.reg_poly hp).pull C.emb

theorem incl_pol (p : Pol) : C.incl.rawMap (C.pol p) = f.pol p := by
  rw [← f.rawMap_poly, ← C.comm, Scheme.Hom.comp_rawMap]
  rfl

instance : IsClosedImmersion C.incl := by
  have : IsClosedImmersion (C.incl ≫ C.emb) := by rw [C.comm]; infer_instance
  exact .of_comp C.incl C.emb

instance : IsLocallyNoetherian C.Y := LocallyOfFiniteType.isLocallyNoetherian C.π
instance : CompactSpace C.Y := QuasiCompact.compactSpace_of_compactSpace C.π

theorem over : C.incl ≫ C.π = f.scheme.π := by
  rw [π, ← Category.assoc, C.comm, project_fst]

structure Remaining (S : Finset P.I) : Prop where
  ker (y : C.Y) :
    C.incl.ker.stalk y = Ideal.span (Set.range fun i : S => C.pol (f i) y)
  smooth (x) : C.π.SmoothAt (C.incl x)
  rdim (x) : C.π.rdim (C.incl x) = P.m + S.card

abbrev start (f : Eqns P K) : Checkpoint f where
  Y := PP
  emb := 𝟙 _
  incl := f.project
  comm := Category.comp_id _
  closed := inferInstance

theorem start_π : (start f).π = (prod.fst : PP ⟶ _) := Category.id_comp _
theorem start_L : (start f).L = PSpace.relO1 _ _ := by
  change (𝟙 PP : PP ⟶ PP).lineMap _ = _
  rw [Scheme.Hom.id_lineMap]
  rfl

theorem start_pol : (start f).pol = PSpace.poly := by
  change ((𝟙 PP : PP ⟶ PP).rawMap.comp _) = _
  rw [Scheme.Hom.id_rawMap]
  rfl

theorem remaining_start (f : Eqns P K) : (start f).Remaining Finset.univ where
  ker y := by
    rw [start_pol]
    rw [show (start f).incl = f.project from rfl, stalk_ker]
    rw [Set.range_comp' (fun i => PSpace.poly (f i) y) Subtype.val]
    simp
  smooth x := by rw [start_π]; exact Scheme.Hom.smoothAt _ _
  rdim x := by
    rw [start_π, PSpace.rdim_fst, Nat.card_fin, Finset.card_univ, Fintype.card_fin]
    rfl

variable {C}

theorem Remaining.iso_end (h : C.Remaining ∅) : IsIso C.incl := by
  rw [IsClosedImmersion.isIso_iff_ker_eq_bot]
  refine Scheme.IdealSheafData.ext_stalk fun y => ?_
  rw [h.ker, Scheme.IdealSheafData.stalk_bot, Set.range_eq_empty, Ideal.span_empty]

section Perturb

-- Remove i from insert i S, cutting by f_i plus combinations
-- of other remaining equations.
variable {i : P.I} {S : Finset P.I}

private def extra (f : Eqns P K) (i : P.I) (a : (↥S) × P.J) : Pol :=
  f a.1 * (MvPolynomial.X a.2 ^ (P.d i - P.d a.1))

private def pert (f : Eqns P K) (i : P.I) (c : (↥S) × P.J → K) : Pol :=
  f i + ∑ j, MvPolynomial.C (c j) * extra f i j

variable (f i) (c : (↥S) × P.J → K)

private theorem pert_homog (hi : ∀ j ∈ S, P.d j ≤ P.d i) :
    (pert f i c).IsHomogeneous (P.d i) := by
  apply (f.homog i).add
  change _ ∈ MvPolynomial.homogeneousSubmodule _ _ (P.d i)
  refine Submodule.sum_mem _ fun a _ => MvPolynomial.IsHomogeneous.C_mul ?_ _
  have h := (f.homog a.1).mul (MvPolynomial.isHomogeneous_X_pow a.2 (P.d i - P.d a.1))
  rwa [Nat.add_sub_of_le (hi _ a.1.property)] at h

private theorem pert_mem (I : Ideal Pol) (h : ∀ j : S, f j ∈ I) :
    pert f i c ∈ I ↔ f i ∈ I :=
  I.add_mem_iff_left (I.sum_mem fun a _ => I.mul_mem_left _ (I.mul_mem_right _ (h a.1)))

variable {f i}

private theorem ker_pert (h : C.Remaining (insert i S)) (y : C.Y) :
    C.incl.ker.stalk y = Ideal.span
      (insert (C.pol (pert f i c) y) (Set.range fun j : S => C.pol (f j) y)) := by
  rw [h.ker]
  refine eq_of_forall_ge_iff fun I => ?_
  rw [Ideal.span_le, Ideal.span_le, Set.insert_subset_iff, Set.range_subset_iff,
    Set.range_subset_iff, Subtype.forall]
  dsimp only
  rw [Finset.forall_mem_insert, Subtype.forall]

  refine and_congr_left fun e => ?_
  exact (pert_mem f i c (I.comap ((Pi.evalRingHom _ y).comp C.pol))
    (fun j => e j j.prop)).symm

private theorem range_option {α β : Type} (b : β) (t : α → β) :
    (insert b (Set.range t)) = Set.range (fun a : Option α => a.elim b t) := by
  ext
  simp [Option.exists, eq_comm]

private theorem coord_pert (hf : f.Good) (h : C.Remaining (insert i S))
    (hi : i ∉ S) (x : f.scheme.X) :
    C.π.Coord (C.incl x) (fun _ : Unit => C.pol (pert f i c) (C.incl x)) := by
  let +zeta y := C.incl x
  have hfull : C.π.Coord y (fun a : Option (↥S) =>
      a.elim (C.pol (pert f i c) y) (fun j => C.pol (f j) y)) := by
    refine Scheme.Hom.coord_of_closed ?_ (h.smooth x) ?_ ?_
    · rw [C.over]
      exact ((f.good_iff.mp hf) x).1
    · rw [ker_pert c h]
      exact congrArg Ideal.span (range_option ..)
    · simp [C.over, hf.rdim, h.rdim, hi, Nat.card_eq_fintype_card]
  exact hfull.restrict (e := fun _ : Unit => none) (fun _ _ _ => Subsingleton.elim ..)

private theorem unit_extra (y : C.Y) (i : P.I) (j : S)
    (h : IsUnit (C.pol (f j) y)) :
    ∃ a : (↥S) × P.J, IsUnit (C.pol (extra f i a) y) := by
  obtain ⟨k,hk⟩ := (PSpace.generates_relX (Sp K) P.J).exists_isUnit (C.emb y)
  refine ⟨⟨j,k⟩, ?_⟩
  rw [extra, map_mul, map_pow, Pi.mul_apply, Pi.pow_apply]
  refine h.mul (IsUnit.pow _ ?_)
  rw [pol, RingHom.comp_apply, PSpace.poly_X, Scheme.Hom.rawMap_apply]
  exact hk.map _

private theorem eventually_regular_pert (hf : f.Good)
    (h : C.Remaining (insert i S)) (hi : i ∉ S) (hmax : ∀ j ∈ S, P.d j ≤ P.d i) :
    ∀ᶠ c in generalCoefficients ((↥S) × P.J) K, ∀ y, IsRegular (C.pol (pert f i c) y) := by
  refine eventually_regular _ _ (fun c => C.reg_pol (pert_homog f i c hmax)) ?_
  intro y
  by_cases hu : ∃ j : S, IsUnit (C.pol (f j) y)
  · obtain ⟨j,hj⟩ := hu
    filter_upwards [C.π.eventually_isUnit_sum (C.pol (f i))
      (s := fun a => C.pol (extra f i a)) (unit_extra y i j hj)] with c hc
    have e (b) : C.pol (MvPolynomial.C b) = C.π.spCoord b := by
      rw [pol, RingHom.comp_apply, PSpace.poly_C, π, Scheme.Hom.comp_spCoord]
    simp only [pert, map_add, map_sum, map_mul, e]
    exact hc.isRegular
  refine Eventually.of_forall fun c => ?_
  by_cases hp : IsUnit (C.pol (pert f i c) y)
  · exact hp.isRegular
  obtain ⟨x,rfl⟩ : y ∈ Set.range C.incl := by
    rw [← (IsClosedImmersion.isClosedEmbedding C.incl).isClosed_range.closure_eq,
      ← C.incl.support_ker]
    apply C.incl.ker.mem_support_iff_stalk_ne_top.mpr
    suffices C.incl.ker.stalk y ≤ IsLocalRing.maximalIdeal _ from
      ne_top_of_le_ne_top (Ideal.IsPrime.ne_top inferInstance) this
    rw [ker_pert c h, Ideal.span_le, Set.insert_subset_iff, Set.range_subset_iff]
    exact ⟨hp, fun j h => hu ⟨j,h⟩⟩
  exact isRegular_iff_mem_nonZeroDivisors.mpr
    ((coord_pert c hf h hi x).mem_nonZeroDivisors ())

end Perturb

structure Slice (C C' : Checkpoint f) (p : Pol) (j : C'.Y ⟶ C.Y) : Prop where
  comm : j ≫ C.emb = C'.emb
  ideal : p ∈ f.ideal
  regular (y) : IsRegular (C.pol p y)
  ker (y) : j.ker.stalk y = Ideal.span {C.pol p y}

variable {D : Checkpoint f} {j : D.Y ⟶ C.Y} {p : MvPolynomial P.J K}

theorem Slice.closed (hs : Slice C D p j) : IsClosedImmersion j := by
  have : IsClosedImmersion (j ≫ C.emb) := by rw [hs.comm]; infer_instance
  exact .of_comp j C.emb

theorem Slice.comm_incl (hs : Slice C D p j) : D.incl ≫ j = C.incl := by
  rw [← cancel_mono C.emb, Category.assoc, hs.comm, D.comm, C.comm]

theorem pol_fac (hj : j ≫ C.emb = D.emb) (p : Pol) :
    j.rawMap (C.pol p) = D.pol p := by
  rw [pol, pol, ← hj, Scheme.Hom.comp_rawMap]
  rfl

theorem over_fac (hj : j ≫ C.emb = D.emb) :
    j ≫ C.π = D.π := by rw [π, π, ← Category.assoc, hj]

private theorem exists_slice {d} (hp : p.IsHomogeneous d) (hi : p ∈ f.ideal)
    (hr : ∀ y, IsRegular (C.pol p y)) :
    ∃ D j, Slice C D p j := by
  obtain ⟨Y,j,hj⟩ := (C.reg_pol hp).exists_isHypersurface
  obtain ⟨k,hk⟩ := hj.lift C.incl (by rw [incl_pol]; exact f.ideal_le_ker hi)
  have := hj.closed
  let D : Checkpoint f :=
    ⟨Y, j ≫ C.emb, k, by rw [← Category.assoc, hk, C.comm], inferInstance⟩
  exact ⟨D,j,rfl,hi,hr,hj.stalk⟩

open Scheme.IdealSheafData in
private theorem Slice.ker_reduce (hs : Slice C D p j) (S : Finset P.I)
    (hk : ∀ y, C.incl.ker.stalk y = Ideal.span
      (insert (C.pol p y) (Set.range fun i : S => C.pol (f i) y))) (z : D.Y) :
    D.incl.ker.stalk z = Ideal.span (Set.range fun i : S => D.pol (f i) z) := by
  have := hs.closed
  rw [← comap_map D.incl.ker j, map_ker, hs.comm_incl, stalk_comap, hk,
    Ideal.map_span, Set.image_insert_eq]
  have h0 : j.mapOs z (C.pol p (j z)) = 0 :=
    j.stalk_ker_le z (by rw [hs.ker]; exact Ideal.subset_span rfl)
  rw [h0, Ideal.span_insert, Ideal.span_singleton_eq_bot.mpr rfl, bot_sup_eq,
    ← Set.range_comp']
  exact congrArg Ideal.span (congrArg Set.range
    (funext fun i => congrFun (pol_fac hs.comm _) z))

theorem Remaining.step [Infinite K] {S : Finset P.I} {i : P.I}
    (h : C.Remaining (insert i S)) (hf : f.Good)
    (hi : i ∉ S) (hmax : ∀ j ∈ S, P.d j ≤ P.d i) :
    ∃ D j, ∃ p : Pol, p.IsHomogeneous (P.d i) ∧ Slice C D p j ∧ D.Remaining S := by
  obtain ⟨c,hc⟩ := (eventually_regular_pert hf h hi hmax).exists
  have hp := pert_homog f i c hmax
  have hm (k) : f k ∈ f.ideal := Ideal.subset_span (Set.mem_range_self k)
  obtain ⟨D,j,hs⟩ := exists_slice hp
    ((pert_mem f i c _ (fun k => hm k)).mpr (hm i)) hc
  have := hs.closed
  have : LocallyOfFinitePresentation j :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have fac (x) : j (D.incl x) = C.incl x := by rw [← hs.comm_incl]; rfl
  have hco (x) : C.π.Coord (j (D.incl x))
      (fun _ : Unit => C.pol (pert f i c) (j (D.incl x))) := by
    rw [fac]
    exact coord_pert c hf h hi x
  have hk (y) : j.ker.stalk y = Ideal.span
      (Set.range fun _ : Unit => C.pol (pert f i c) y) := by rw [Set.range_const, hs.ker]
  refine ⟨D,j,_,hp,hs,hs.ker_reduce S (ker_pert c h), fun x => ?_, fun x => ?_⟩
  · rw [← over_fac hs.comm]
    exact (hco x).closed (j.fpAt _) (hk _)
  · have := (hco x).rdim_closed (hk _)
    rw [over_fac hs.comm, fac, h.rdim, Finset.card_insert_of_notMem hi,
      ← add_assoc, Nat.card_unique] at this
    exact Nat.add_right_cancel this.symm

/-! ## Cohomology through successive cuts -/

variable (C)

private abbrev wnd : Window K := ⟨C.Y, C.π.spSections, C.L⟩

private structure Calculation (S : Finset P.I) : Prop where
  sections {d : ℕ} {s : C.Y.Raw} : (C.L ^ (d : ℤ)).Reg s →
    ∃ p : Pol, p.IsHomogeneous d ∧ C.pol p = s
  negative {d : ℤ} {s : C.Y.Raw} : d < 0 → (C.L ^ d).Reg s → s = 0
  kernel {d : ℕ} {p : Pol} : p.IsHomogeneous d → C.pol p = 0 → p ∈ f.ideal
  good : C.wnd.Good (P.m + (S.card : ℤ)) (P.canDeg - ∑ i ∈ S, (P.d i : ℤ))

private theorem calculation_start [OAI.NumberTheory.Transcendence.QC.PSpaceCohom] (hm : 0 < P.m) :
    (start f).Calculation Finset.univ := by
  have hn : 1 < Nat.card P.J := by rw [Nat.card_fin]; unfold Format.M; omega
  have h := OAI.NumberTheory.Transcendence.QC.twistCohom K P.J
  constructor
  · intro d s
    rw [start_pol, start_L, zpow_natCast]
    exact fun hs => h.reg_poly (by omega) hs
  · rw [start_L]
    exact fun hd hs => h.reg_neg hn hd hs
  · rw [start_pol]
    intro d p hp e
    rw [h.poly_zero (by omega) hp e]
    exact Ideal.zero_mem _
  · rw [wnd, start_π, start_L, Finset.card_univ, Fintype.card_fin]
    rw [show P.m + (P.r : ℤ) = (Nat.card P.J : ℤ)-1 by
      rw [Nat.card_fin]; unfold Format.M; omega,
      show P.canDeg - ∑ i, (P.d i : ℤ) = -(Nat.card P.J : ℤ) by
        rw [Nat.card_fin]; unfold Format.canDeg; omega]
    exact ⟨fun d _ => h.vanish_mid d, h.duality hn⟩

variable {C}

private theorem over_lemma {Y Z : Scheme.{0}} {j : Z ⟶ Y}
    {a : Y ⟶ Sp K} {b : Z ⟶ Sp K} (h : j ≫ a = b) :
    j.map𝒪.LiesOver (RingHom.id _) a.spSections b.spSections := by
  subst b
  apply RingHom.ext
  intro k
  ext z
  exact congrFun (j.comp_spCoord a k).symm z

private theorem Calculation.step (hm : 0 < P.m) {S : Finset P.I} {i : P.I}
    (h : C.Calculation (insert i S)) (hi : i ∉ S)
    (hp : p.IsHomogeneous (P.d i)) (hs : Slice C D p j) :
    D.Calculation S := by
  let r : C.wnd.Restrict D.wnd :=
    ⟨j, over_lemma (over_fac hs.comm), by
      change j.lineMap C.L = D.L
      rw [L, L, ← hs.comm, Scheme.Hom.comp_lineMap]; rfl⟩
  have : IsClosedImmersion r.f := hs.closed
  have cut : r.Cut (P.d i) (C.pol p) :=
    ⟨by rw [zpow_natCast]; exact C.reg_pol hp, hs.regular, hs.ker⟩
  have hm' : 1 < P.m + ((insert i S).card : ℤ) := by
    rw [Finset.card_insert_of_notMem hi]; omega
  have hl := cut.lifting h.good hm'
  constructor
  · intro d s hreg
    obtain ⟨t,ht,rfl⟩ := hl.raw hreg
    obtain ⟨q,hq,rfl⟩ := h.sections ht
    exact ⟨q,hq,(pol_fac hs.comm q).symm⟩
  · intro d s hd hreg
    obtain ⟨t,ht,rfl⟩ := hl.raw hreg
    rw [h.negative hd ht, map_zero]
  · intro d q hq eq
    rw [← pol_fac hs.comm] at eq
    obtain ⟨t,ht,et⟩ := cut.exact_raw (j := d)
      (by rw [zpow_natCast]; exact C.reg_pol hq) eq
    by_cases hd : P.d i ≤ d
    · rw [← Int.ofNat_sub hd] at ht
      obtain ⟨u,hu,rfl⟩ := h.sections ht
      have hu' := hp.mul hu
      rw [Nat.add_sub_of_le hd] at hu'
      have := h.kernel (hq.sub hu') (by rw [map_sub, map_mul, et, sub_self])
      exact (f.ideal.sub_mem_iff_left (f.ideal.mul_mem_right _ hs.ideal)).mp this
    · exact h.kernel hq (by rw [← et, h.negative (by omega) ht, mul_zero])
  · exact cut.good h.good hm' (by rw [Finset.card_insert_of_notMem hi]; omega)
      (by rw [Finset.sum_insert hi]; omega)

private theorem Calculation.done (h : C.Calculation ∅) [IsIso C.incl] : f.Cohom := by
  let V : Window K := ⟨f.scheme.X, f.scheme.π.spSections, f.O1⟩
  let r : C.wnd.Restrict V :=
    ⟨C.incl, over_lemma C.over, by
      change C.incl.lineMap C.L = f.O1
      rw [L, O1, ← C.comm, Scheme.Hom.comp_lineMap]
      rfl⟩
  have : IsIso r.f := inferInstanceAs (IsIso C.incl)
  have hg : V.Good P.m P.canDeg := r.good_iso (by simpa using h.good)
  refine ⟨?_, ?_, ?_, hg.vanish, hg.duality⟩
  · intro d s hs
    rw [← zpow_natCast] at hs
    obtain ⟨t,ht,rfl⟩ := r.lifting_iso.raw hs
    obtain ⟨q,hq,rfl⟩ := h.sections ht
    exact ⟨q,hq,(C.incl_pol _).symm⟩
  · intro d q hq eq
    rw [← C.incl_pol] at eq
    apply h.kernel hq
    have := congrArg (inv C.incl).rawMap eq
    rw [map_zero, ← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap,
      IsIso.inv_hom_id, Scheme.Hom.id_rawMap] at this
    exact this
  · intro d s hd hs
    obtain ⟨t,ht,rfl⟩ := r.lifting_iso.raw hs
    rw [h.negative hd ht, map_zero]

private theorem reach [Infinite K] (hf : f.Good) (hm : 0 < P.m)
    (S : Finset P.I) (h : C.Calculation S) (hr : C.Remaining S) : f.Cohom := by
  induction S using Finset.strongInductionOn generalizing C
  rename_i S ih
  rcases S.eq_empty_or_nonempty with e | ne
  · subst S
    have := hr.iso_end
    exact h.done
  obtain ⟨i,hi,hmax⟩ := S.exists_max_image P.d ne
  rw [← Finset.insert_erase hi] at hr h
  obtain ⟨D,j,p,hp,hs,hD⟩ := hr.step hf (Finset.notMem_erase _ _)
    (fun _ h => hmax _ (Finset.mem_of_mem_erase h))
  exact ih _ (Finset.erase_ssubset hi) (h.step hm (Finset.notMem_erase _ _) hp hs) hD

end Checkpoint

theorem Good.cohom [OAI.NumberTheory.Transcendence.QC.PSpaceCohom] [Infinite K]
    {f : Eqns P K} (hf : f.Good) (hm : 0 < P.m) : f.Cohom :=
  Checkpoint.reach hf hm _ (Checkpoint.calculation_start hm) (Checkpoint.remaining_start f)

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Eqns

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI

theorem CICohom.assemblyStep [OAI.NumberTheory.Transcendence.QC.PSpaceCohom] : CICohom where
  cohom {P K} _ _ _ hm hf := by
    have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
    exact hf.cohom hm

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI
