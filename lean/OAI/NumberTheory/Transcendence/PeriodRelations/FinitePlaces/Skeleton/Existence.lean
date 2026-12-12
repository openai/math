module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Skeleton.Lefschetz
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Skeleton.Basic
public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.CellCover
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.BettiSpec

import OAI.NumberTheory.Transcendence.Geo.An.Set
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
-- Reusing internal Cell.nested (TwoTier associated to stable closed supports).
import all OAI.NumberTheory.Transcendence.Geo.Affine.Skeleton

/-!
# Constructing weak skeletons

* Iterate `open_gap` to get low-dimensional closed skeleta through
  any support of the right dimension (`exists_low`).
* Apply vertex by vertex, from high to low degrees, to arrange a
  closed skeleton of an affine cell, through the images of the higher
  skeleton vertices.
* Dévissage and vanishing as in the documentation of the spec
  `FinitePlaces.Skeleton`.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open Set Scheme.IdealSheafData

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Skeleton

open Betti SFT

variable {K : Type} [Field K]

open TopologicalSpace

variable {X Y : SchFT K} {n : ℤ}

private lemma low_mono {S : Scheme.{0}} {t : Set S} (h : Low t n) {m : ℤ} (e : n ≤ m) :
    Low t m :=
  fun x hx => ⟨(h x hx).1.trans e, (h x hx).2.trans (by exact_mod_cast Int.toNat_le_toNat e)⟩

private lemma low_image (f : X ⟶ Y) (t : Closeds X.X) (h : Low (t : Set X.X) n) :
    Low (closure (f.hom '' (t : Set X.X))) n := by
  obtain ⟨S,hf,hc,hi,e⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible t.isClosed
  rw [e, sUnion_eq_biUnion, image_iUnion₂, hf.closure_biUnion]
  intro y hy
  obtain ⟨z,hz,hy⟩ := mem_iUnion₂.mp hy
  obtain ⟨x,hx⟩ := QuasiSober.sober (hi z hz) (hc z hz)
  have le : y ≤ f.hom x := (hx.image f.hom.continuous).specializes hy
  obtain ⟨hn,hx'⟩ := h x (e.symm ▸ mem_sUnion_of_mem hx.mem hz)
  exact ⟨hn, (Order.height_mono le).trans ((Y.π.height_apply_le _ _).trans hx')⟩

/-- Restriction to the reduced closed subscheme has vanishing relative
cohomology through `n`. -/
def GoodThrough (X : SchFT K) (t : Closeds X.X) (n : ℤ) : Prop :=
  ∀ m ≤ n, Gap (X.closedImm (vanishingIdeal t)) m

section Slicing
variable [CharZero K] [BettiExcision] [Resolution]

private lemma improve (wl : WeakLefschetz.Boundary) (Y : SchFT K)
    [IsQuasiProjective Y.π] [IsReduced Y.X] (y : Y.X)
    (hy : ¬ (0 ≤ n ∧ Order.height y ≤ (n.toNat : ℕ∞)))
    (B : Closeds Y.X) (hb : Low (B : Set Y.X) n) :
    ∃ I : Y.X.IdealSheafData, (B : Set Y.X) ⊆ I.support ∧ (∃ x, x ∉ I.support) ∧
      ∀ m ≤ n, Gap (Y.closedImm I) m := by
  obtain ⟨z,le,hz,_⟩ := Y.π.exists_height_eq_height_add_coheight y
  have high : ¬ (0 ≤ n ∧ Order.height z ≤ (n.toNat : ℕ∞)) :=
    fun h => hy ⟨h.1, (Order.height_mono le).trans h.2⟩
  have hzb : z ∉ B := fun h => high (hb z h)
  have sm := Y.π.smoothAt_of_isMax hz
  let d := Y.π.rdim z
  have gt : n < d := by
    by_contra! h
    apply high
    refine ⟨by omega, ?_⟩
    rw [← sm.rdim_eq_of_isMax hz]
    exact_mod_cast (show d ≤ n.toNat by omega)
  obtain ⟨s,hs,op,sz⟩ := mem_nhds_iff.mp ((sm.eventually.and sm.eventually_rdim).and
    (Filter.eventually_mem_set.mpr (B.isClosed.isOpen_compl.mem_nhds hzb)))
  let V : Y.X.Opens := ⟨s,op⟩
  have : Nonempty V.toScheme := ⟨⟨z,sz⟩⟩
  have hsm : Smooth (V.ι ≫ Y.π) := Scheme.Hom.smooth_iff_forall_smoothAt.mpr fun x =>
    (V.ι.smoothAt x).comp (hs x.2).1.1
  obtain ⟨I,hI,hne,g⟩ := open_gap (X := Y) wl V.ι hsm d fun x => by
    rw [(V.ι.smoothAt x).rdim_comp (hs x.2).1.1, V.ι.rdim_of_etale, zero_add]
    exact (hs x.2).1.2
  rw [V.range_ι] at hI
  exact ⟨I,fun x hx => hI (fun h => (hs h).2 hx),hne,fun m hm => g m (hm.trans_lt gt)⟩

/-- Quasi-projectives have low skeleta through prescribed supports. -/
lemma exists_low (wl : WeakLefschetz.Boundary) (X : SchFT K) [IsQuasiProjective X.π]
    (n : ℤ) (B : Closeds X.X) (hb : Low (B : Set X.X) n) :
    ∃ t, B ≤ t ∧ Low (t : Set X.X) n ∧ GoodThrough X t n := by
  -- Minimize support subject to the cohomological condition. A
  -- component of too high dimension would let us shrink further,
  -- by slicing through the complement of a neighborhood of its
  -- generic point (lemma `improve`).
  obtain ⟨t,⟨sub,g⟩,min⟩ := wellFounded_lt.has_min {t | B ≤ t ∧ GoodThrough X t n}
    ⟨⊤,le_top,fun m _ => (Gap.id _ m).transfer (by
      rw [range_closedImm, coe_support_vanishingIdeal]
      exact range_id)⟩
  refine ⟨t,sub,?_,g⟩
  let Y := X.closedSub (vanishingIdeal t)
  let j := X.closedImm (vanishingIdeal t)
  have r : range j.hom = (t : Set X.X) := by
    rw [range_closedImm, coe_support_vanishingIdeal]
  intro x hx
  obtain ⟨y,rfl⟩ := r.symm.subset hx
  rw [j.hom.height_of_isClosedImmersion]
  by_contra hi
  let B' : Closeds Y.X := ⟨_,B.isClosed.preimage j.hom.continuous⟩
  have : IsQuasiProjective j.hom := .of_isImmersion _
  have : IsQuasiProjective Y.π := by rw [← j.over]; infer_instance
  have : IsReduced Y.X :=
    inferInstanceAs (IsReduced (vanishingIdeal t).subscheme)
  obtain ⟨I,hI,⟨z,hz⟩,g'⟩ := improve wl Y y hi B' fun y hy => by
    rw [← j.hom.height_of_isClosedImmersion y]
    exact hb (j.hom y) hy
  let f := Y.closedImm I ≫ j
  have : IsClosedImmersion f.hom := by unfold f; rw [comp_hom]; infer_instance
  refine min ⟨_,f.hom.isClosedEmbedding.isClosed_range⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
  · intro x hx
    obtain ⟨y,rfl⟩ := r.symm.subset (sub hx)
    have hy : y ∈ (B' : Set Y.X) := hx
    obtain ⟨z,rfl⟩ := (range_closedImm Y I).symm.subset (hI hy)
    exact ⟨z,rfl⟩
  · intro m hm
    have h : Gap f m := (g' m hm).comp (g m hm)
    exact h.transfer (by rw [range_closedImm, coe_support_vanishingIdeal]; rfl)
  · rintro _ ⟨y,rfl⟩
    exact r.subset ⟨_,rfl⟩
  · intro h
    obtain ⟨y,e⟩ := h (r.subset (mem_range_self z))
    exact hz ((range_closedImm Y I).subset ⟨y,j.hom.isClosedEmbedding.injective e⟩)

end Slicing

open Cell

/-! ### Simultaneous choice of low skeleta on cells -/

private lemma wfChoice {ι : Type*} {R : ι → ι → Prop} (wf : WellFounded R)
    {B : ι → Type*} (p : ∀ i, (∀ j, R j i → B j) → B i → Prop)
    (step : ∀ i f, ∃ b, p i f b) :
    ∃ b : ∀ i, B i, ∀ i, p i (fun j _ => b j) (b i) := by
  choose g hg using step
  exact ⟨wf.fix g, fun i => (wf.fix_eq g i).symm ▸ hg i (fun j _ => wf.fix g j)⟩

private structure Levels (X : SchFT K) (k : ℤ) where
  t : Closeds X.X
  u : Closeds X.X
  le : u ≤ t
  low_t : Low (t : Set X.X) k
  low_u : Low (u : Set X.X) (k-1)
  good : GoodThrough X t k

private lemma cellular [CharZero K] [BettiExcision] [Resolution]
    (wl : WeakLefschetz.Boundary)
    (A : Cell (SchFT K)) (aff : ∀ i, IsAffine (A.X i).X) (n : ℤ) :
    ∃ (X : A.Subcell) (Y : X.cell.Subcell),
      (∀ i, IsClosedImmersion (X.f i).hom) ∧
      (∀ i, IsClosedImmersion (Y.f i).hom) ∧
      (∀ i, Low (range (X.f i).hom) (n - A.deg i)) ∧
      (∀ i : A.ι, Low (range (Y.f i ≫ X.f i).hom) (n - A.deg i - 1)) ∧
      (∀ i, ∀ k ≤ n - A.deg i, Gap (X.f i) k) ∧ Y.Catches := by
  -- Choose supports recursively, using the fact that the level at
  -- vertex j need only accommodate images from degree one higher.
  let B i := Levels (A.X i) (n - A.deg i)
  let R i j := A.deg i = A.deg j + 1
  have wf : WellFounded R := by
    obtain ⟨b,hb⟩ := (finite_range A.deg).bddAbove
    refine Subrelation.wf (fun {i j} h => ?_) (measure (fun i => (b - A.deg i).toNat)).wf
    have : A.deg i ≤ b := hb (mem_range_self _)
    unfold R at h
    change (b - A.deg i).toNat < (b - A.deg j).toNat
    omega
  have dr i j f (hf : f ∈ (A.d i j).support) : R i j := by
    by_contra ne
    rw [A.d_deg i j ne, FreeAbelianGroup.support_zero] at hf
    exact Finset.notMem_empty _ hf
  let p j (b : ∀ i, R i j → B i) (v : B j) :=
    ∀ i f, ∀ hf : f ∈ (A.d i j).support, f.hom '' (b i (dr i j f hf)).t ⊆ v.u
  have step j b : ∃ v, p j b v := by
    -- The union of the incoming images has dimension at most n - deg j - 1.
    let u : Closeds (A.X j).X := ⟨⋃ i, ⋃ f : (A.d i j).support,
      closure (f.val.hom '' (b i (dr i j f f.2)).t),
      isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ => isClosed_closure⟩
    have low : Low (u : Set (A.X j).X) (n - A.deg j - 1) := by
      intro x hx
      obtain ⟨i,f,hx⟩ := mem_iUnion₂.mp hx
      have e := dr i j f f.2
      have he : n - A.deg j - 1 = n - A.deg i := by unfold R at e; omega
      rw [he]
      exact low_image f.val (b i e).t (b i e).low_t x hx
    have : IsQuasiProjective (A.X j).π := .of_affine _
    obtain ⟨t,le,lot,gt⟩ := exists_low wl (A.X j) (n - A.deg j) u
      (low_mono low (by omega))
    exact ⟨⟨t,u,le,lot,low,gt⟩,fun i f hf x hx =>
      mem_iUnion₂.mpr ⟨i, ⟨f,hf⟩, subset_closure hx⟩⟩
  obtain ⟨b,hb⟩ := wfChoice wf p step
  -- As in Geo.Affine.Skeleton.
  let D := nested A (fun i => (b i).t) (fun i => (b i).u)
    (fun i => (b i).le) (fun i j => hb j i)
  have r (i : A.ι) : range (D.outer.f i).hom = (b i).t := by
    change range ((A.X i).closedImm _).hom = _
    rw [range_closedImm, coe_support_vanishingIdeal]
  refine ⟨D.outer,D.inner, ?_, ?_, ?_, ?_, fun i => (b i).good,D.catches⟩
  · intro i
    change IsClosedImmersion ((A.X i).closedImm _).hom
    infer_instance
  · intro i
    change IsClosedImmersion ((A.X i).closedIncl (vanishingIdeal_antimono (b i).le)).hom
    rw [closedIncl_hom]
    infer_instance
  · exact fun i => (r i).symm ▸ (b i).low_t
  · intro i
    change Low (range ((A.X i).closedIncl (vanishingIdeal_antimono (b i).le) ≫
      (A.X i).closedImm _).hom) _
    rw [closedIncl_imm, range_closedImm, coe_support_vanishingIdeal]
    exact (b i).low_u

/-! ### Dévissage at a single degree

For a closed subcell, vanishing of relative cohomology in each
vertex (in the appropriately shifted degree) implies vanishing
for the total cell. We use the complex of cochains vanishing on
the subcell and filter by cell degree.
-/

section Devissage

open Opposite Cx

private lemma primitive_iff {M N : Cx} (f : M ⟶ N) (n : ℤ)
    (hs : ∀ q, Function.Surjective (f.f q)) :
    (Function.Surjective (f.H (n-1)) ∧ Function.Injective (f.H n)) ↔
      ∀ x, M.Cycle x → f.f n x = 0 →
        ∃ y, M.d (sub_add_cancel n 1) y = x ∧ f.f (n-1) y = 0 := by
  rw [Cx.Hom.H_surj_iff, Cx.Hom.H_inj_iff]
  have e := sub_add_cancel n 1
  constructor
  · rintro ⟨h,g⟩ x hx hz
    obtain ⟨y,hy⟩ := g x hx (by simp [hz])
    obtain ⟨z,hz',w,hw⟩ := h (f.f _ y) (by
      rw [cycle_iff e, f.comm, hy, hz])
    obtain ⟨v,rfl⟩ := hs _ w
    exact ⟨y - z + M.d (sub_add_cancel _ 1) v, by simp [hy, hz'.d_zero],
      by rw [map_add, map_sub, ← f.comm, hw, sub_add_sub_cancel, sub_self]⟩
  · intro h
    constructor
    · intro y hy
      obtain ⟨x,rfl⟩ := hs _ y
      obtain ⟨z,hz,z0⟩ := h _ (cycle_d e x) (by rw [← f.comm]; exact hy.d_zero e)
      exact ⟨x-z, by rw [cycle_iff e, map_sub, hz, sub_self], by simp [z0]⟩
    · rintro x hx ⟨y,hy⟩
      obtain ⟨w,rfl⟩ := hs _ y
      obtain ⟨z,hz,_⟩ := h _ (hx.sub (cycle_d e w)) (by rw [map_sub, ← f.comm, hy, sub_self])
      exact ⟨z + w, by rw [map_add,hz,sub_add_cancel]⟩

universe v
variable {C : Type*} [Category* C] {A : Cell C} {P : Cᵒᵖ ⥤ Cx.{v}}

private lemma val_d_low {m n : ℤ} (e : m+1=n) (x : (A.coh P).E m) (i : A.ι)
    (hx : ∀ j, A.deg j < A.deg i → ∀ q, x.val j q = 0) {q r : ℤ} (h : q+1=r) :
    ((A.coh P).d e x).val i r =
      sign (A.deg i) • (P.obj (op (A.X i))).d h (x.val i q) := by
  rw [Cell.val_d' e _ _ h, Finset.sum_eq_zero, zero_add]
  intro j _
  by_cases l : A.deg j < A.deg i
  · rw [hx j l, map_zero]
  · rw [A.d_deg _ _ (by omega), map_zero]; rfl

private lemma diagonal (B : A.Subcell) (n : ℤ)
    (hs : ∀ i q, Function.Surjective ((P.map (B.f i).op).f q))
    (h : ∀ i, Function.Surjective ((P.map (B.f i).op).H (n - A.deg i - 1)) ∧
      Function.Injective ((P.map (B.f i).op).H (n - A.deg i))) :
    Function.Surjective ((Cell.pull P B.incl).H (n-1)) ∧
    Function.Injective ((Cell.pull P B.incl).H n) := by
  let f := Cell.pull P B.incl
  have e := sub_add_cancel n 1
  rw [primitive_iff f n (B.surjective_pull hs)]
  intro x hx hz
  obtain ⟨a,ha⟩ := (finite_range A.deg).bddBelow
  obtain ⟨b,hb⟩ := (finite_range A.deg).bddAbove
  -- Solve for a primitive in the kernel, clearing one layer of the
  -- residual x - d y at a time.
  suffices ∀ k : ℕ, ∃ y, f.f (n-1) y = 0 ∧
      ∀ i, A.deg i < a + k → ∀ q, (x - (A.coh P).d e y).val i q = 0 by
    obtain ⟨y,hy,hey⟩ := this (b - a + 1).toNat
    refine ⟨y, (sub_eq_zero.mp (coh_ext fun i q => hey i ?_ q)).symm, hy⟩
    have : A.deg i ≤ b := hb (mem_range_self _)
    omega
  intro k
  induction k with
  | zero =>
    refine ⟨0,map_zero _,fun i hi => ?_⟩
    have : a ≤ A.deg i := ha (mem_range_self _)
    omega
  | succ k ih =>
    obtain ⟨y,hy,hey⟩ := ih
    let r := x - (A.coh P).d e y
    have hr : (A.coh P).Cycle r := hx.sub (cycle_d e y)
    have rz : f.f n r = 0 := by
      unfold r
      rw [map_sub, hz, ← f.comm, hy, map_zero, sub_zero]
    -- Prepare a primitive on the next layer.
    have step i q : ∃ v, (P.map (B.f i).op).f q v = 0 ∧
        (A.deg i + q ≠ n - 1 → v = 0) ∧
        (A.deg i < a + k → v = 0) ∧
        ∀ q' (eq : q+1=q'), A.deg i ≤ a + k →
          Cx.sign (A.deg i) • (P.obj (op (A.X i))).d eq v = r.val i q' := by
      by_cases ht : A.deg i = a + k ∧ q = n - A.deg i - 1
      case neg =>
        refine ⟨0,map_zero _,fun _ => rfl,fun _ => rfl,fun q' eq hle => ?_⟩
        rw [map_zero, smul_zero]
        symm
        rcases hle.eq_or_lt with he|hlt
        · exact r.supp i _ (by omega)
        · exact hey i hlt _
      obtain ⟨ht,rfl⟩ := ht
      have cy : (P.obj (op (A.X i))).Cycle (r.val i (n - A.deg i)) := by
        have : ((A.coh P).d rfl r).val i (n - A.deg i + 1) = 0 := by rw [hr.d_zero]; rfl
        rw [val_d_low rfl r i (fun j hj => hey j (by omega)) rfl, sign_smul_eq_zero] at this
        exact this
      have zer : (P.map (B.f i).op).f _ (r.val i (n - A.deg i)) = 0 := by
        rw [← B.val_pull_incl, rz]
        rfl
      obtain ⟨v,hv,vz⟩ := (primitive_iff _ _ (hs i)).mp (h i) _ cy zer
      refine ⟨sign (A.deg i) • v, by rw [map_zsmul,vz,smul_zero], by omega, by omega,
        fun q' eq _ => ?_⟩
      obtain rfl : q' = n - A.deg i := by omega
      rw [map_zsmul, sign_smul_sign_smul]
      exact hv
    choose v vz vs vl vh using step
    let z : (A.coh P).E (n-1) := ⟨v,vs⟩
    refine ⟨y + z, ?_, fun i hi q => ?_⟩
    · rw [map_add, hy, zero_add]
      refine Cell.coh_ext fun i q => ?_
      unfold f
      rw [B.val_pull_incl]
      exact vz i q
    · rw [map_add, ← sub_sub, val_sub]
      rw [val_d_low e z i (fun j hj q => vl j q (by omega)) (sub_add_cancel q 1)]
      exact sub_eq_zero.mpr (vh i _ q _ (by omega)).symm

end Devissage

/-! ### Conclusion

As in Geo.Affine.CellCoverProof, now using stronger skeleta. -/

open Refine

local notation "pull'[" s "]" => Cell.pullS (SFT.anFunctor (Sp.pt s)) ℚ

/-- Test thinness after precomposing with arbitrary maps into the source. -/
private lemma thin [SmoothAffineResolution] (h : ThinPull)
    [CharZero K] (s : K →+* ℂ) (n : ℤ)
    {X A : Cell (SchFT K)} (f : X ⟶ A)
    (hs : ∀ i, Smooth (A.X i).π) (ha : ∀ i, IsAffine (A.X i).X)
    (ht : ∀ (D : Cell (SchFT K)) (r : D ⟶ X) i j,
      ∃ (B : SchFT K) (u : D.X i ⟶ℤ B) (v : B ⟶ A.X j),
      (r ≫ f).f i j = ZArrow.comp u (FreeAbelianGroup.of v) ∧
      Low (Set.range v.hom) (n - A.deg j - 1)) :
    pull'[s] n f = 0 := by
  obtain ⟨D, r, ha', hs', hr⟩ := SmoothAffineResolution.resolve X n
  have inj : Function.Injective (pull'[s] n r) := (hr _ ℚ n le_rfl).1
  ext x
  apply inj
  rw [LinearMap.zero_apply, map_zero, ← pullS_comp_apply, h s n _ hs' ha' hs ha (ht D r)]
  rfl

/-- Stronger version of `Marked.FullCover`. -/
def Covered : Prop :=
  ∀ {K : Type} [Field K] [CharZero K]
    (Z : Cell (SchFT K)) (n : ℤ),
    ∃ (X : Cell (SchFT K)) (f : X ⟶ Z) (Y : X.Subcell),
      (∀ i, IsAffine (X.X i).X) ∧ (∀ i, IsClosedImmersion (Y.f i).hom) ∧
      Y.Catches ∧ ∀ s : K →+* ℂ,
        Function.Injective (pull'[s] n f) ∧
        (∀ m < n, Function.Bijective (pull'[s] m f)) ∧
        (∀ m > n, pull'[s] m f = 0) ∧
        pull'[s] n (Y.incl ≫ f) = 0

theorem Covered.assemblyStep :
    BettiExcision → Resolution → SmoothAffineResolution →
    WeakLefschetz.Boundary → ThinPull → Covered := by
  intro _ _ _ wl van k _ _ Z n
  obtain ⟨A,g,ha,hs,hg⟩ := SmoothAffineResolution.resolve Z n
  obtain ⟨X,Y,hx,hy,hxl,hyl,gap,hc⟩ := cellular wl A ha n
  refine ⟨X.cell, X.incl ≫ g, Y, fun i => isAffine_of_isAffineHom (X.f i).hom,
    hy, hc, fun s => ?_⟩
  have diag m (hm : m ≤ n) :
      Function.Surjective (pull'[s] (m-1) X.incl) ∧ Function.Injective (pull'[s] m X.incl) :=
    diagonal (P := via (anFunctor (Sp.pt s)) ℚ) X m
      (fun i _ => Betti.pull_surjective _ ((X.f i).isClosedEmbedding_an _).injective)
      (fun i => Gap.iff.mp (gap i (m - A.deg i) (by omega)) s)
  have bij m (hm : m ≤ n) : Function.Bijective (pull'[s] m g) := hg _ ℚ m hm
  refine ⟨?_,?_,?_,?_⟩
  · rw [pullS_comp]
    exact (diag n le_rfl).2.comp (bij n le_rfl).1
  · intro m hm
    have sur := (diag (m+1) (by omega)).1
    rw [add_sub_cancel_right] at sur
    have xbij : Function.Bijective (pull'[s] m X.incl) := ⟨(diag m hm.le).2,sur⟩
    rw [pullS_comp]
    exact xbij.comp (bij m hm.le)
  · intro m hm
    have v : pull'[s] m X.incl = 0 :=
      thin van s m _ hs ha fun D r i j =>
        ⟨_, r.f i j, X.f j, X.comp_incl_f r i j, low_mono (hxl j) (by omega)⟩
    rw [pullS_comp, v, LinearMap.zero_comp]
  · have v : pull'[s] n (Y.incl ≫ X.incl) = 0 := by
      refine thin van s n _ hs ha fun D r i j =>
        ⟨_, r.f i j, Y.f j ≫ X.f j, ?_, hyl j⟩
      rw [← Category.assoc, X.comp_incl_f, Y.comp_incl_f, ZArrow.assoc, ZArrow.of_comp_of]
    rw [← Category.assoc, pullS_comp, v, LinearMap.zero_comp]

theorem Weak.assemblyStep : SmoothAffineResolution → Covered → Weak := by
  intro _ cover k _ _ Z n
  obtain ⟨X,f,_,_,_,_,hf⟩ := cover Z n
  obtain ⟨A,g,ha,hs,hg⟩ := SmoothAffineResolution.resolve X n
  refine ⟨A,g ≫ f,hs,ha,fun s => ?_⟩
  have bij m (hm : m ≤ n) : Function.Bijective (pull'[s] m g) := hg _ ℚ m hm
  obtain ⟨inj,low,high,_⟩ := hf s
  refine ⟨?_,fun m hm => ?_,fun m hm => ?_⟩
  · rw [pullS_comp]
    exact (bij n le_rfl).1.comp inj
  · rw [pullS_comp]
    exact (bij m hm.le).comp (low m hm)
  · rw [pullS_comp, high m hm, LinearMap.comp_zero]

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Skeleton

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Marked

theorem FullCover.assemblyStep : FinitePlaces.Skeleton.Covered → FullCover := by
  intro cover k _ _ s Z n
  obtain ⟨X,f,Y,ha,hy,hc,hf⟩ := cover Z n
  obtain ⟨inj,_,high,z⟩ := hf s
  exact ⟨X,f,Y,ha,hy,inj,high,z,hc⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.Marked
