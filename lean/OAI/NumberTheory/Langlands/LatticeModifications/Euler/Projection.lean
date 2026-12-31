module

public import OAI.NumberTheory.Langlands.LatticeModifications.Euler.Nil

import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic

import OAI.NumberTheory.Langlands.AG.PushScheme
import OAI.NumberTheory.Langlands.AG.QC.PushBase
import OAI.NumberTheory.Langlands.AG.StalkFlat
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

import OAI.NumberTheory.Langlands.AG.Finite

/-!
# Euler projection

Euler projection against a relatively acyclic coefficient is exact. In
top degree, degrees against coefficients also compare by generic ranks.
We'll apply when it's possible to choose invertible acyclic coefficients
(e.g., high relative ample).
-/

public section
noncomputable section
open CategoryTheory Function Finset
namespace OAI.NumberTheory.Langlands.LatticeModifications.Euler

open Langlands
open Langlands.AG Space QC

variable {k : Type} [Field k] {A B : CommAlgCat.{0} k} {X Y Z : Space k}
    {m n d : ℕ} {ι : Type*}

lemma finite_line (L : Line X) : L.sheaf.IsFinite :=
  L.isLine.isBundle.isFinite

section Projection
variable [HigherAPI] [QcSepScheme X] [QcSepScheme Y]
    {f : Y ⟶ X} {M : QC Y}

lemma push_integrate (h : M.AcyclicOver f) (a : R X) :
    integrate ((push f).obj M) a = integrate M (bc f a) := by
  induction a using induction with
  | line L =>
    have e (i : ℕ) :
        Nonempty ((((rpush f i).obj M).tensor L.sheaf) ≅
          (rpush f i).obj (M.tensor (L.pull f).sheaf)) := by
      obtain ⟨g⟩ := HigherAPI.projection f L.sheaf (fun x => L.isLine.isBundle.isFlat x) i
      exact ⟨g.app M⟩
    have hc : (M.tensor (L.pull f).sheaf).AcyclicOver f := by
      intro i
      obtain ⟨g⟩ := e (i+1)
      exact ((tensorRight L.sheaf).map_isZero (h i)).of_iso g.symm

    obtain ⟨g⟩ := e 0
    rw [rpush_zero] at g
    rw [bc_e,Pic.pull_cls,integrate_e,integrate_e,chi_iso g,chi_push hc]
  | add _ _ ha hb => rw [map_add,map_add,map_add,ha,hb]
  | smul _ _ ha => rw [map_smul,map_smul,map_smul,ha]

end Projection

/-- Rank at a point (free as module on stalk, of given rank). -/
abbrev StRank (p : X.Pt) (M : QC X) (n : ℕ) :=
  HasRank (stalk p) (M.obj (stalkPoint p)) n

private lemma length {M : QC X} {p : X.Pt} (h : StRank p M n) :
    M.qLength p = (n : ℚ) * (unit X).qLength p := by
  have := h.finite
  have := h.projective
  have : Module.Free (stalk p) (M.obj (stalkPoint p)) := Module.free_of_flat_of_isLocalRing
  rw [qLength,stalkLength,Module.length_of_free_of_finite,h.finrank,
    ENat.toNat_mul,ENat.toNat_natCast,Nat.cast_mul]
  rfl

section Compare
variable [GLengthExact k]

private lemma coh (h : ProperDim X d) {M : QC X} (hm : M.IsFinite) :
    M.CohOn (dimLE X d) :=
  have := h.proper.ftSep
  hm.cohOn.mono ((dim_le_nat (GLengthAPI.dim_finite X) d).mp h.dim_le)


private lemma outside (h : ProperDim X d) {M : QC X} (hm : M.IsFinite) {p : X.Pt}
    (hp : iDim p ≠ d) : M.cycle d p = 0 := by
  have := h.proper.ftSep
  by_contra ne
  exact hp (((coh h hm).cycle_support _).mp (Finsupp.mem_support_iff.mpr ne)).2

variable [HigherAPI] [ProperAPI]

private lemma relation (h : ProperDim X d) {a : R X} (ha : a ∈ I X ^ d)
    (z : G.filt X d) (hz : G.cycle X d z = 0) :
    K0.lift _ (fun M => integrate M a) z = 0 := by
  have := h.proper.ftSep
  obtain ⟨w,rfl⟩ := GLengthExact.cycle_exact X d z hz
  clear hz
  induction w using K0.induction with
  | cl P hp =>
    have hi := dimLE_mono (X := X) (show (d : ℤ)-1 ≤ d by omega)
    rw [G.incl_cl hi hp, K0.lift_cl (additive h.proper _ a) (hp.mono hi)]
    exact vanishing h.proper hp ha
  | _ => simp [*]


lemma integrate_sum [Fintype ι] (h : ProperDim X d) {M : ι → QC X}
    (hm : ∀ i, (M i).IsFinite) {a : R X} (ha : a ∈ I X ^ d)
    (hr : ∀ p : X.Pt, iDim p = d →
      ∃ r : ι → ℕ, ∑ i, r i = n ∧ ∀ i, StRank p (M i) (r i)) :
    ∑ i, integrate (M i) a = (n : ℝ) * deg X a := by
  have := h.proper.ftSep
  have hu : (unit X).IsFinite := finite_line (Line.one X)
  have s : ∑ i, (M i).cycle d = n • (unit X).cycle d := by
    ext p
    rw [Finsupp.finsetSum_apply,Finsupp.smul_apply]
    by_cases e : iDim p = d
    · obtain ⟨r,rfl,hk⟩ := hr p e
      rw [(coh h hu).cycle_apply e,nsmul_eq_mul,Nat.cast_sum,sum_mul]
      exact sum_congr rfl (fun i _ =>
        ((coh h (hm i)).cycle_apply e).trans (length (hk i)))
    · rw [outside h hu e,smul_zero]
      exact sum_eq_zero (fun i _ => outside h (hm i) e)
  have c := relation h ha (∑ i, G.cl _ (M i) - n • G.cl _ (unit X)) (by
    rw [map_sub,map_sum,map_nsmul,G.cycle_cl (coh h hu),sub_eq_zero,← s]
    exact sum_congr rfl (fun i _ => G.cycle_cl (coh h (hm i))))

  have ad := additive h.proper (dimLE X d) a
  rw [map_sub,map_sum,map_nsmul,K0.lift_cl ad (coh h hu),sub_eq_zero,
    nsmul_eq_mul] at c
  exact Eq.trans (sum_congr rfl (fun i _ => (K0.lift_cl ad (coh h (hm i))).symm)) c

lemma integrate_rank (h : ProperDim X d) {M : QC X}
    (hm : M.IsFinite) {a : R X} (ha : a ∈ I X ^ d)
    (hr : ∀ p : X.Pt, iDim p = d → StRank p M n) :
    integrate M a = (n : ℝ) * deg X a := by
  simpa using integrate_sum (ι := Unit) (n := n) (M := fun _ => M) h
    (fun _ => hm) ha (fun p e => ⟨fun _ => n, by simp, fun _ => hr p e⟩)

lemma integrate_line (h : ProperDim X d) (L : Line X)
    {a : R X} (ha : a ∈ I X ^ d) :
    integrate L.sheaf a = deg X a := by
  simpa using integrate_rank h (finite_line L) ha (fun _ _ => L.isLine _)

end Compare

section Rank

variable {f : Y ⟶ X} [QcSepScheme X] [QcSepScheme Y] {M : QC Y}

private lemma push_stalk (p : X.Pt) :
    IsPushAt (pushCounit f M) (stalkPoint p) :=
  (pushCounit_isPush f M).at_flat (shortOver f) (flat_ofStalk _)

/-- Rank transfers at locus of unique lifting. -/
lemma stRank_here (hm : M.HasRank n) {s : Set X.Pt} (hs : IsOpen s)
    (lift : ∀ {A : CommAlgCat.{0} k} (x : X A), (∀ q, point x q ∈ s) → ∃! y, f.app y = x)
    {p} (hp : p ∈ s) :
    StRank p ((push f).obj M) n := by
  have pt (q) : point (stalkPoint p) q ∈ s :=
    Specializes.mem_open (show point (stalkPoint p) q ≤ p from
      Set.mem_Iic.mp (range_stalkPoint p ▸ Set.mem_range_self _)) hs hp
  obtain ⟨y,hy,_⟩ := lift _ pt
  have sq : IsPullback (ofPoint y) (Spec.map (𝟙 _)) f (ofPoint (stalkPoint p)) := by
    have e {A : CommAlgCat.{0} k} (φ : stalk p ⟶ A) :
        f.app ((ofPoint y).app φ) = X.map φ (stalkPoint p) := by
      change f.app (Y.map _ _) = _
      rw [f.naturality,hy]
    refine isPullback_of_app (Space.hom_ext (fun _ φ => e φ))
      (fun _ _ _ _ h => h) ?_
    intro A z φ hz
    exact ⟨φ, (lift _ (fun q => by erw [point_map]; exact pt _)).unique (e φ) hz, rfl⟩

  let z := (ofPoint y).app (𝟙 _)
  let u := (push f).obj M
  let i : u.obj (stalkPoint p) →ₗ[stalk p] M.obj z :=
    ((pushCounit f M).appL z).comp
      (u.mapL (𝟙 _) (sq.w_app (𝟙 _)).symm)
  have hi : Bijective i := (isPushAt_iff_spec sq).mp (push_stalk (f := f) (M := M) p)
  exact (hm z).equiv (LinearEquiv.ofBijective i hi).symm

lemma stRank_away (hf : ClosedImm f) {p} (hp : p ∉ Set.range (ptMap f)) :
    StRank p ((push f).obj M) 0 := by
  have : Subsingleton (((push f).obj M).obj (stalkPoint p)) := by
    constructor
    intro u v
    apply (push_stalk (f := f) (M := M) p).1
    refine Sec.ext ?_
    rintro A ⟨⟨y,φ⟩,e⟩
    have : Subsingleton A := by
      by_contra! nt
      let q : PrimeSpectrum A := Classical.ofNonempty
      have e' : ptMap f (point y q) = point (stalkPoint p) (primeMap φ q) :=
        (ptMap_point ..).trans ((congrArg (point · q) e).trans (point_map ..))
      have g : ptMap f (point y q) ≤ p := by
        rw [e']
        exact Set.mem_Iic.mp (range_stalkPoint p ▸ Set.mem_range_self _)
      exact hp (Specializes.mem_closed g hf.pt.isClosed_range (Set.mem_range_self _))
    have z (x : M.obj y) : x = 0 := by
      rw [← one_smul A x, show (1 : A) = 0 from Subsingleton.elim .., zero_smul]
    exact (z _).trans (z _).symm
  have h : HasRank (stalk p) (Empty → stalk p) 0 := by
    simpa using HasRank.pi (stalk p) Empty
  exact h.equiv (LinearEquiv.ofSubsingleton _ _)

end Rank


section Applications
variable {f : Y ⟶ X} {a : R X}
    [HigherAPI] [ProperAPI] [GLengthExact k]

omit [ProperAPI] [GLengthExact k] in
lemma deg_closed (h : Proper (toPt X)) (hf : ClosedImm f) (a : R X) :
    deg Y (bc f a) = integrate ((push f).obj (unit Y)) a :=
  have := h.ftSep
  have := hf.finiteMap.proper.ftSep
  (push_integrate (HigherAPI.acyclicOver_affine hf.affine _) a).symm

lemma deg_flat (h : ProperDim X d) (hf : FiniteMap f)
    (hr : ((push f).obj (unit Y)).HasRank n) (ha : a ∈ I X ^ d) :
    deg Y (bc f a) = (n : ℝ) * deg X a := by
  have := h.proper.ftSep
  have := hf.proper.ftSep
  rw [deg, ← push_integrate (HigherAPI.acyclicOver_affine hf.affine _)]
  exact integrate_rank h hr.isBundle.isFinite ha (fun _ _ => hr _)

lemma deg_iso_on [SerreAPI] (h : ProperDim X d) (g : ProperDim Y d)
    (hf : ProjMap f) {s : Set X.Pt} (hs : IsOpen s)
    (top : ∀ p, iDim p = d → p ∈ s)
    (lift : ∀ {A : CommAlgCat.{0} k} (x : X A), (∀ q, point x q ∈ s) → ∃! y, f.app y = x)
    (ha : a ∈ I X ^ d) : deg Y (bc f a) = deg X a := by
  have := h.proper.ftSep
  have := g.proper.ftSep
  obtain ⟨L,hL⟩ := hf.exists_relAmple

  obtain ⟨m,hm⟩ := (SerreAPI.vanishing hf.proper (finite_line L) hL).exists
  let M := L.mul (L.pow m)
  change M.sheaf.AcyclicOver f at hm
  have fin : ((push f).obj M.sheaf).IsFinite := hf.proper.coherence (finite_line M) 0
  rw [← integrate_line g M (bc_mem_pow f ha), ← push_integrate hm]
  simpa using integrate_rank h fin ha
    (fun p e => stRank_here M.isLine hs lift (top p e))

lemma deg_parts [Finite ι] (h : ProperDim X d)
    {Y : ι → Space k} {j : ∀ i, Y i ⟶ X}
    (ho : ∀ i, OpenImm (j i)) (hc : ∀ i, ClosedImm (j i))
    (cover : ∀ p, ∃! i, p ∈ Set.range (ptMap (j i))) (ha : a ∈ I X ^ d) :
    deg X a = ∑ᶠ i, deg (Y i) (bc (j i) a) := by
  classical
  have := Fintype.ofFinite ι
  have := h.proper.ftSep
  have inst (i) : FTSep (Y i) := (hc i).finiteMap.proper.ftSep
  let M (i) := (push (j i)).obj (unit _)
  have fin (i) : (M i).IsFinite :=
    (hc i).finiteMap.proper.coherence (finite_line (Line.one _)) 0
  have s : ∑ i, integrate (M i) a = ((1 : ℕ) : ℝ) * deg X a := by
    refine integrate_sum h fin ha (fun p _ => ?_)
    obtain ⟨i,hi,u⟩ := cover p
    refine ⟨fun l => if l=i then 1 else 0, by simp, fun l => ?_⟩
    dsimp only
    split

    · subst l
      have := (ho i).mono
      refine stRank_here (Line.one _).isLine (ho i).isOpen ?_ hi
      intro A x hx
      obtain ⟨y,rfl⟩ := (ho i).exists_lift_point x hx
      exact ⟨y,rfl,fun _ e => app_injective (j i) e⟩
    · rename_i ne
      exact stRank_away (hc l) (fun hl => ne (u l hl))
  rw [Nat.cast_one,one_mul] at s
  rw [finsum_eq_sum_of_fintype, ← s]
  exact sum_congr rfl (fun i _ => (deg_closed h.proper (hc i) a).symm)

end Applications
end OAI.NumberTheory.Langlands.LatticeModifications.Euler
