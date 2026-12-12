module

public import OAI.NumberTheory.Transcendence.Deligne.Comparison
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed
import OAI.NumberTheory.Transcendence.Deligne.WeightConvolution
import OAI.NumberTheory.Transcendence.Geo.Deligne.WeightComparison
import OAI.NumberTheory.Transcendence.Geo.Betti.ZigOps

/-!
# Diagonal filtration for Deligne weights

We present the weight filtration on a simple complex as the image of the
convolution of the cell-degree and truncation filtrations. The presentation
works over ℚ and ℂ and is compatible with change of coefficients on the
compactification.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deligne.DiagonalWeight

open Geo Cell Cx CategoryTheory Opposite Function

section

variable {J : Type*} [Category* J] (A : Cell J) (P : Jᵒᵖ ⥤ Cx)

/-- Increasing filtration by cell degree. -/
def column (p : ℤ) : (A.coh P).Subcomplex where
  obj n := {
    carrier := {x | ∀ i, A.deg i < -p → ∀ q, x.val i q = 0}
    zero_mem' := fun _ _ _ => rfl
    add_mem' hx hy i hi _ := by rw [val_add, hx i hi, hy i hi, add_zero]
    neg_mem' hx i hi _ := by rw [val_neg, hx i hi, neg_zero] }
  d_mem h x hx i hi q := by
    rw [val_d, hx i hi, map_zero, smul_zero, add_zero]
    apply Finset.sum_eq_zero
    intro j _
    by_cases e : A.deg i = A.deg j + 1
    · rw [hx j (by omega), map_zero]
    · rw [A.d_deg i j e]
      simp

/-- Convolve the cell-degree filtration with a filtration of the total complex. -/
def columnConvolution (F : ℤ → (A.coh P).Subcomplex) (m : ℤ) : (A.coh P).Subcomplex :=
  ⨆ p, column A P p ⊓ F (m-p)

end

open AlgebraicGeometry

variable {K : Type} [Field K] (s : K →+* ℂ) (A : Cell (SNC K))

section

variable (R : Type) [CommRing R]

local notation "U" => SnPair.openF (Sp K)
abbrev j := (anSites s).preMap (snOpen _)
abbrev B := ((anSites s).pre U).constants R
abbrev RJ := (j s).Rpush (B s R)
abbrev P := (RJ s R).Rsections

/-- Compactification-side total complex with coefficients R. -/
abbrev total := A.coh (P s R)

-- The three increasing filtrations
abbrev L := column A (P s R)
abbrev truncationMap (m : ℤ) := A.cohNat ((RJ s R).truncLE m).ι.rg
abbrev T (m : ℤ) : (total s A R).Subcomplex := (truncationMap s A R m).range
def diagonal (m : ℤ) : (total s A R).Subcomplex :=
  columnConvolution A (P s R) (T s A R) m

abbrev leray := A.cohNat ((j s).leray (B s R))

def transport (n : ℤ) : A.snCell.HB (Sp.pt s) R n →+ (total s A R).H n :=
  ((leray s A R).H n).comp
    (((A.cohMapIso U (anGod s R)).hom.H n).comp
      (A.snCell.betSh (SFT.anFunctor (Sp.pt s)) R n))

variable {R} {S : Type} [CommRing S]

/-- Changing coefficients via derived pushforward. -/
abbrev changeCoefficients (a : R →+* S) : total s A R ⟶ₖ total s A S :=
  A.cohNat ((Coeffs.Hom.const _ (single.map 0 a.toAddMonoidHom)).Rpush (j s)).rg

end

structure Filtration (R : Type) [CommRing R] : Prop where
  monoL : Monotone (L s A R)
  monoT : Monotone (T s A R)
  mono : Monotone (diagonal s A R)
  linear (m : ℤ) : (truncationMap s A R m).Linear R
  injective (m n : ℤ) : Injective ((truncationMap s A R m).f n)
  stableL (p : ℤ) : (L s A R p).Stable R
  stableT (m : ℤ) : (T s A R m).Stable R
  stable (m : ℤ) : (diagonal s A R m).Stable R
  component (m : ℤ) {n : ℤ} (x : (total s A R).E n) :
    x ∈ diagonal s A R m n ↔ ∀ i q, x.val i q ∈ Set.range
      (((((RJ s R).obj (A.X i)).truncLE (m+A.deg i)).ι.rg).f q)
  leray_qiso : (leray s A R).Qiso
  bijective (n : ℤ) : Bijective (transport s A R n)
  smul (n : ℤ) (r : R) (y) : transport s A R n (r • y) = r • transport s A R n y
  coefficients {S : Type} [CommRing S] (a : R →+* S) (n : ℤ) (y) :
    transport s A S n (A.snCell.coeffB (Sp.pt s) n a y) =
      (changeCoefficients s A a).H n (transport s A R n y)

structure Theory : Prop where
  laws (R : Type) [CommRing R] : Filtration s A R
  computes (R : Type) [Field R] (_ : R →+* ℂ) (n w : ℤ) (y) :
    y ∈ A.snCell.W s R n w ↔
      transport s A R n y ∈ Set.range ((diagonal s A R (w-n)).ι.H n)
  usual (n w : ℤ) (y) :
    UsualW s n A w y ↔
      transport s A ℚ n y ∈ Set.range ((diagonal s A ℚ (w-n)).ι.H n)

def Identification : Prop :=
  ∀ (K : Type) [Field K] (s : K →+* ℂ) (A : Cell (SNC K)), Theory s A

/-! ## Proof -/

section

variable {J : Type*} [Category* J] (X : Cell J) (D : WDiag Jᵒᵖ)

private abbrev vertex (i : X.ι) := D.obj (op (X.X i))

private lemma level_iff (m : ℤ) {n : ℤ} (x : (X.coh D.tot).E n) :
    x ∈ (X.cohNat (D.inc m)).range n ↔ ∀ i q, x.val i q ∈ (vertex X D i).S m q := by
  constructor
  · rintro ⟨y,rfl⟩ i q
    exact ⟨_,rfl⟩
  · intro hx
    exact (X.range_cohNat _ x).mpr fun i => hx i _

private lemma mono_level : Monotone fun m => (X.cohNat (D.inc m)).range := by
  intro a b h n x
  rw [level_iff, level_iff]
  exact fun hx i q => (vertex X D i).mono_S h q (hx i q)

private lemma convolution_iff (m : ℤ) {n : ℤ} (x : (X.coh D.tot).E n) :
    x ∈ (⨆ p, column X D.tot p ⊓ (X.cohNat (D.inc (m-p))).range) n ↔
      D.Convolution X m x := by
  classical
  let F (p : ℤ) := column X D.tot p ⊓ (X.cohNat (D.inc (m-p))).range
  constructor
  · intro hx i q
    have h : (⨆ p, F p) n ≤
        ((vertex X D i).S (m + X.deg i) q).comap (X.ev D.tot n i q) := by
      rw [Subcomplex.iSup_obj]
      refine iSup_le fun p y hy => ?_
      rw [AddSubgroup.mem_comap, ev_apply]
      by_cases e : X.deg i < -p
      · rw [hy.1 i e q]; exact AddSubgroup.zero_mem _
      · exact (vertex X D i).mono_S (by omega : m-p ≤ m + X.deg i) q
          ((level_iff ..).mp hy.2 i q)
    exact h hx
  · intro hx
    let y (j : X.ι) : (X.coh D.tot).E n := ⟨fun i q => if j = i then x.val i q else 0,
      fun i q e => by simp [x.supp i q e]⟩
    have v (j i q) : (y j).val i q = if j = i then x.val i q else 0 := rfl
    rw [show x = ∑ j, y j by ext; simp [v]]
    apply AddSubgroup.sum_mem
    intro j _
    refine le_iSup F (-X.deg j) n ⟨?_, (level_iff ..).mpr fun i q => ?_⟩
    · intro i e q
      rw [v, ite_eq_right]
      rintro rfl; omega
    · rw [v, sub_neg_eq_add]
      split
      · subst i; exact hx _ _
      · exact AddSubgroup.zero_mem _

end

private lemma image_iff (V : Cx) (D : V.Subcomplex) {n : ℤ} (z : V.H n) :
    z ∈ Set.range (D.ι.H n) ↔ ∃ x, V.Cycle x ∧ V.cl x = z ∧ x ∈ D n := by
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨x,hx,rfl⟩ := D.cx.cl_surj z
    exact ⟨_, hx.map _, (D.ι.H_cl hx).symm, D.val_mem x⟩
  · rintro ⟨x,hx,rfl,h⟩
    exact ⟨_, D.ι.H_cl ((D.cycle_sub x h).mpr hx)⟩

variable (R : Type) [CommRing R]

attribute [local irreducible]
  CxSh.god CxSh.sectionCx CxSh.Arrow.rg CxSh.Hom.rg
  CxSh.Arrow.god CxSh.Arrow.push Geom.pushCx Cell.betSh

private abbrev diag := (j s).weights (B s R)

private lemma compare (n w : ℤ) (y : A.snCell.HB (Sp.pt s) R n) :
    transport s A R n y ∈ Set.range ((diagonal s A R (w-n)).ι.H n) ↔
      ∃ x, (total s A R).Cycle x ∧ (total s A R).cl x = transport s A R n y ∧
        (diag s R).Convolution A (w-n) x := by
  rw [image_iff]
  unfold diagonal columnConvolution
  exact exists_congr fun x => and_congr_right' (and_congr_right'
    (convolution_iff A (diag s R) (w-n) x))

attribute [local implicit_reducible] SnPair.openF
attribute [local instance] Cx.ScalarF.comp
private lemma transport_apply (n : ℤ) (y) :
    transport s A R n y = (leray s A R).H n
      ((A.cohMapIso (SnPair.openF _) (anGod s R)).hom.H n (A.snCell.betSh _ _ _ y)) := rfl

private lemma transport_coefficients (h : ActualTheory s)
    {S : Type} [CommRing S] (a : R →+* S) (n : ℤ) (y) :
    transport s A S n (A.snCell.coeffB (Sp.pt s) n a y) =
      (changeCoefficients s A a).H n (transport s A R n y) := by
  let u := Coeffs.Hom.const (anSites s) (single.map 0 a.toAddMonoidHom)
  have e : A.snCell.betSh _ _ _ (A.snCell.coeffB (Sp.pt s) n a y) =
      (A.snCell.cohNat u.rg).H n (A.snCell.betSh _ _ _ y) := by
    apply ((h.betti _ _ _).betSh_eq ..).mpr
    unfold u
    rw [← Coeffs.Hom.rg_arrow, Coeffs.Hom.const_arrow]
    exact ((h.betti ..).zig_betSh y).post a.toAddMonoidHom
  rw [transport_apply, e, transport_apply]
  refine (congrArg ((leray s A S).H n) (Cx.Hom.H_square
    (cohMapIso_nat (A := A) (SnPair.openF _) _ u.rg) n (A.snCell.betSh _ _ _ y))).trans ?_
  exact A.cohNat_H_square ((u.pre (SnPair.openF _)).leray (j s)).symm n
    ((A.cohMapIso (SnPair.openF _) (anGod s R)).hom.H n (A.snCell.betSh _ _ _ y))

set_option maxHeartbeats 800000 in
private lemma filtration (h : ActualTheory s) : Filtration s A R := by
  have hm : Monotone (T s A R) := mono_level A (diag s R)
  have hl (m : ℤ) : (truncationMap s A R m).Linear R :=
    cohNat_linear ((RJ s R).truncLE m).linear_ι.rg
  have sl (p : ℤ) : (L s A R p).Stable R := by
    constructor
    intro n r x hx i hi q
    rw [val_smul, hx i hi, smul_zero]
  have st (m : ℤ) : (T s A R m).Stable R := by
    have : Fact ((truncationMap s A R m).Linear R) := ⟨hl m⟩
    unfold T
    infer_instance
  have q : (leray s A R).Qiso :=
    A.qiso_cohNat fun _ => qiso_basisWeight s R _
  exact {
    monoL := fun _ _ e _ _ hx i hi => hx i (by omega)
    monoT := hm
    mono := by
      unfold diagonal columnConvolution
      exact fun _ _ e => iSup_mono fun _ => inf_le_inf le_rfl (hm (by omega))
    linear := hl
    injective := fun m _ => A.inj_cohNat _ fun _ => (diag s R).inj m _ _
    stableL := sl
    stableT := st
    stable := fun _ => by unfold diagonal columnConvolution; infer_instance
    component := by
      intro m n x
      unfold diagonal columnConvolution
      exact convolution_iff A (diag s R) m x
    leray_qiso := q
    bijective := fun n => (q n).comp ((iso_qiso (A.cohMapIso _ _) n).comp
      (h.betti ..).bijective_betSh)
    smul := by
      intro n r y
      rw [transport_apply, transport_apply, betSh_smul]
      have hlin : (leray s A R).Linear R := cohNat_linear ((j s).linear_leray _)
      exact (congrArg ((leray s A R).H n)
        ((A.cohMapIso_linear (SnPair.openF _) (anGod s R) R).H_smul r
          (A.snCell.betSh _ _ _ y))).trans (hlin.H_smul ..)
    coefficients := transport_coefficients s A R h
  }

set_option maxHeartbeats 1600000 in
theorem Identification.of_hypotheses [Mixed] (ha : Actual) : Identification := by
  intro k _ t X
  refine ⟨fun _ _ => filtration t X _ (ha k t), ?_, fun n w y => (compare t X ℚ n w y).symm⟩
  intro S _ σ n w y
  rw [compare, sn_mem_W t σ n w X (((ha k t).betti ..).zig_betSh y)]
  exact (diag t S).coh_dec_H X w (transport t X S n y)

end OAI.NumberTheory.Transcendence.Deligne.DiagonalWeight
