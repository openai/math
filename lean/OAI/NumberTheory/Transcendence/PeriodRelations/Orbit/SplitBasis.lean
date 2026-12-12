module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Orbit.PolynomialBound
public import OAI.NumberTheory.Transcendence.PeriodRelations.Orbit.ShortTranslations
public import OAI.NumberTheory.Transcendence.Torsion.Lattice
import OAI.NumberTheory.Transcendence.Shared.AGL.Tile

/-!
# Small split bases

Bounded columns in ℤⁿ admit a bounded adapted basis of ℤⁿ: a
subset gives a basis of the saturated column lattice. Bounds
polynomial for fixed n. Also bound a multiplier clearing the
saturation. We use triangular coordinates in a frame of columns
completed by standard vectors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Orbit

open Matrix

variable {n m : Type*} {B : ℕ}

lemma Box.transpose {A : Matrix n m ℤ} (h : Box A B) : Box Aᵀ B :=
  fun i j => h j i

lemma Box.col {A : Matrix n m ℤ} (h : Box A B) (j : m) : RowBox (A.col j) B :=
  fun i => h i j

lemma Box.mulVec [Fintype m] {A : Matrix n m ℤ} (h : Box A B)
    {x : m → ℤ} {C : ℕ} (hx : RowBox x C) :
    RowBox (A *ᵥ x) (Fintype.card m * (B * C)) :=
  fun i => RowBox.dot (h i) hx

variable [Fintype n] [DecidableEq n]

lemma SmallBasis.fwdBox {W : Summand n} (h : SmallBasis W B) :
    Box W.B.val B := h.fwd

lemma SmallBasis.invBox {W : Summand n} (h : SmallBasis W B) :
    Box W.B⁻¹.val B := h.inv

lemma SmallBasis.incl {W : Summand n} (h : SmallBasis W B) :
    Box W.incl B := fun i j => h.fwd i j

lemma SmallBasis.coord {W : Summand n} (h : SmallBasis W B) :
    Box W.coord B := fun i j => h.inv i j

lemma SmallBasis.proj {W : Summand n} (h : SmallBasis W B) :
    Box W.proj (Fintype.card n * (B * B)) :=
  (h.incl.mul h.coord).mono (Nat.mul_le_mul_right _ (Fintype.card_subtype_le _))

lemma Box.inv {P : GL n ℤ} (h : Box P.val B) (hb : 1 ≤ B) :
    Box P⁻¹.val ((Fintype.card n).factorial * B ^ Fintype.card n) := by
  intro i j
  simpa [mulVec_single_one] using int_natAbs_inv_mulVec_bound P h (Pi.single j 1) (by
    intro k; by_cases h : k = j <;> simp [h, hb]) i

namespace Triangular

def lattice (P : Matrix n n ℤ) (t : Finset n) : Submodule ℤ (n → ℤ) where
  carrier := {x | ∀ i ∉ t, (P.adjugate *ᵥ x) i = 0}
  add_mem' hx hy i hi := by rw [mulVec_add, Pi.add_apply, hx i hi, hy i hi, add_zero]
  smul_mem' c x hx i hi := by rw [mulVec_smul, Pi.smul_apply, hx i hi, smul_zero]
  zero_mem' i _ := by rw [mulVec_zero, Pi.zero_apply]

variable {P : Matrix n n ℤ}

lemma lattice_empty (hp : P.det ≠ 0) : lattice P ∅ = ⊥ := by
  apply bot_unique
  intro x hx
  have he : P.adjugate *ᵥ x = 0 := funext fun i => hx i (by simp)
  replace he := congrArg (P.mulVec) he
  rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, mulVec_zero] at he
  exact (smul_eq_zero.mp he).resolve_left hp

lemma lattice_mono {t u : Finset n} (h : t ⊆ u) :
    lattice P t ≤ lattice P u := fun _ hx i hi => hx i (fun hv => hi (h hv))

lemma pivot (hp : P.det ≠ 0) {t : Finset n} {i} (hi : i ∈ t) :
    ∃ x ∈ lattice P t, RowBox (P.adjugate *ᵥ x) P.det.natAbs ∧
      ∀ y ∈ lattice P t, (P.adjugate *ᵥ x) i ∣ (P.adjugate *ᵥ y) i := by
  let f := (LinearMap.proj i).comp P.adjugate.mulVecLin
  obtain ⟨a, ha⟩ := Submodule.IsPrincipal.principal ((lattice P t).map f)
  obtain ⟨z,hz,he⟩ := Submodule.mem_map.mp (show a ∈ (lattice P t).map f by
    rw [ha]; exact Submodule.mem_span_singleton_self _)
  change (P.adjugate *ᵥ z) i = a at he
  have hd y (hy : y ∈ lattice P t) : a ∣ (P.adjugate *ᵥ y) i := by
    have hf := Submodule.mem_map_of_mem (f := f) hy
    rw [ha] at hf
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hf
    exact ⟨c, hc.symm.trans (mul_comm ..)⟩
  have hc : P.adjugate *ᵥ P.col i = P.det • (1 : Matrix n n ℤ).col i :=
    congrArg (fun Q => Q.col i) (adjugate_mul P)
  have hc' := hd (P.col i) (by
    intro j hj
    have : j ≠ i := fun h => hj (h ▸ hi)
    simp [hc, this])
  have ha' : a ∣ P.det := by simpa [hc] using hc'
  let q j := if j = i then 0 else (P.adjugate *ᵥ z) j / P.det
  let x := z - P *ᵥ q
  have hx : P.adjugate *ᵥ x = (P.adjugate *ᵥ z) - P.det • q := by
    unfold x
    rw [mulVec_sub, mulVec_mulVec, adjugate_mul,
      smul_mulVec, one_mulVec]
  have hxi : (P.adjugate *ᵥ x) i = a := by simp [hx, he, q]
  have hxj j (hj : j ≠ i) :
      (P.adjugate *ᵥ x) j = (P.adjugate *ᵥ z) j % P.det := by
    simp only [hx, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, q, ite_eq_right hj]
    exact (Int.emod_def ..).symm
  refine ⟨x, ?_, ?_, fun y hy => hxi.symm ▸ hd y hy⟩
  · intro j hj; rw [hxj _ (by rintro rfl; contradiction), hz j hj, Int.zero_emod]
  · intro j
    by_cases h : j = i
    · rw [h, hxi]; exact Int.natAbs_le_of_dvd_ne_zero ha' hp
    · rw [hxj j h, ← Int.ofNat_le, Int.natAbs_of_nonneg (Int.emod_nonneg _ hp)]
      exact (Int.emod_lt _ hp).le

def Good (P : Matrix n n ℤ) (t : Finset n) (v : n → n → ℤ) : Prop :=
  lattice P t = Submodule.span ℤ (v '' t) ∧
  ∀ i ∈ t, RowBox (P.adjugate *ᵥ v i) P.det.natAbs

lemma Good.insert_step (hp : P.det ≠ 0) {t : Finset n} {v} (hv : Good P t v)
    {i} (hi : i ∉ t) :
    ∃ w, Good P (insert i t) w ∧ Set.EqOn w v t := by
  obtain ⟨x,hx,hb,hd⟩ := pivot hp (Finset.mem_insert_self i t)
  let w := Function.update v i x
  have hw : w i = x := Function.update_self ..
  have he : Set.EqOn w v t :=
    fun j hj => Function.update_of_ne (by rintro rfl; contradiction) ..
  refine ⟨w, ⟨?_, ?_⟩, he⟩
  · rw [Finset.coe_insert, Set.image_insert_eq, he.image_eq, hw]
    apply le_antisymm
    · intro y hy
      obtain ⟨c,hc⟩ := hd y hy
      have hm : y - c • x ∈ lattice P t := by
        intro j hj
        rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply]
        by_cases h : j = i
        · rw [h, hc, mul_comm, smul_eq_mul, sub_self]
        · have hj' : j ∉ insert i t := by simp [hj, h]
          rw [hy j hj', hx j hj', smul_zero, sub_self]
      rw [hv.1] at hm
      exact Submodule.mem_span_insert.mpr ⟨c,_,hm,(add_sub_cancel ..).symm⟩
    · rw [Submodule.span_le, Set.insert_subset_iff]
      refine ⟨hx, ?_⟩
      rw [← Submodule.span_le, ← hv.1]
      exact lattice_mono (Finset.subset_insert ..)
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rwa [hw]
    · rw [he hj]
      exact hv.2 j hj

lemma Good.enlarge (hp : P.det ≠ 0) {t : Finset n} {v} (hv : Good P t v)
    (u : Finset n) : ∃ w, Good P (u ∪ t) w ∧ Set.EqOn w v t := by
  induction u using Finset.induction_on with
  | empty =>
    rw [Finset.empty_union]; exact ⟨v, hv, fun _ _ => rfl⟩
  | @insert i u _ ih =>
    rw [Finset.insert_union]
    by_cases hi : i ∈ u ∪ t
    · rwa [Finset.insert_eq_of_mem hi]
    obtain ⟨w, hw, he⟩ := ih
    obtain ⟨w', hw', he'⟩ := hw.insert_step hp hi
    exact ⟨w', hw', (he'.mono Finset.subset_union_right).trans he⟩

lemma basis (hp : P.det ≠ 0) (hb : Box P B) (t : Finset n) :
    ∃ W : Summand n, W.over ℤ = lattice P t ∧
      Box W.B.val (Fintype.card n * B) := by
  have hem : Good P ∅ 0 := by simp [Good, lattice_empty hp]
  obtain ⟨v,hv,_⟩ := hem.enlarge hp t
  rw [Finset.union_empty] at hv
  obtain ⟨w,hw,he⟩ := hv.enlarge hp Finset.univ
  rw [Finset.union_eq_left.mpr (Finset.subset_univ _)] at hw
  let A : Matrix n n ℤ := .of fun i j => w j i
  have hunit : IsUnit A := by
    have hr : A.mulVecLin.range = ⊤ := by
      rw [range_mulVecLin]
      have hs := hw.1
      rw [Finset.coe_univ, Set.image_univ] at hs
      change Submodule.span ℤ (Set.range w) = _
      rw [← hs]
      exact top_unique fun _ _ i hi => False.elim (hi (Finset.mem_univ _))
    exact mulVec_surjective_iff_isUnit.mp (LinearMap.range_eq_top.mp hr)
  let W : Summand n := ⟨hunit.unit,t⟩
  refine ⟨W, ?_, ?_⟩
  · rw [W.over_int_eq_span, hv.1, ← he.image_eq]
    congr 1
    exact (Set.image_eq_range w (t : Set n)).symm
  · intro i j
    have h := hb.mulVec (hw.2 j (Finset.mem_univ _)) i
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, Pi.smul_apply,
      smul_eq_mul, Int.natAbs_mul, ← mul_assoc, mul_comm _ P.det.natAbs] at h
    exact Nat.le_of_mul_le_mul_left h (Int.natAbs_pos.mpr hp)

lemma frame (hb : 1 ≤ B) {A : Matrix n m ℤ} (hA : Box A B) :
    ∃ (t : Finset n) (P : Matrix n n ℤ),
      P.det ≠ 0 ∧ Box P B ∧ (∀ i ∈ t, P.col i ∈ Set.range A.col) ∧
        ∀ j, A.col j ∈ lattice P t := by
  let S := {t : Finset n | ∃ P : Matrix n n ℤ,
    P.det ≠ 0 ∧ Box P B ∧ (∀ i ∈ t, P.col i ∈ Set.range A.col)}
  have he : S.Nonempty := ⟨∅, 1, by rw [det_one]; exact one_ne_zero,
    Box.one.mono hb, by simp⟩
  obtain ⟨t, ⟨P, hp, hb, hc⟩, hm⟩ := S.toFinite.exists_maximal he
  refine ⟨t,P,hp,hb,hc, fun j i hi => ?_⟩
  rw [← cramer_eq_adjugate_mulVec, cramer_apply]
  by_contra hn
  have hmem : insert i t ∈ S := by
    refine ⟨_, hn, ?_, ?_⟩
    · intro k l
      rw [updateCol_apply]
      split
      · exact hA _ _
      · exact hb _ _
    · intro k hk
      by_cases h : k = i
      · rw [h]
        exact ⟨j, funext fun k => (updateCol_self ..).symm⟩
      · have he' : (P.updateCol i (A.col j)).col k = P.col k :=
          funext fun l => updateCol_ne h
        rw [he']
        exact hc k ((Finset.mem_insert.mp hk).resolve_left h)
  exact hi (hm hmem (Finset.subset_insert ..) (Finset.mem_insert_self ..))

lemma index [Fintype m] {A : Matrix n m ℤ} {t : Finset n}
    (hc : ∀ i ∈ t, P.col i ∈ Set.range A.col)
    {x} (hx : x ∈ lattice P t) : P.det.natAbs • x ∈ A.mulVecLin.range := by
  have he : P.det • x = P *ᵥ (P.adjugate *ᵥ x) := by
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  have hm : P.det • x ∈ A.mulVecLin.range := by
    have hsum (y : n → ℤ) : P *ᵥ y = ∑ i, y i • P.col i := by
      ext; simp [mulVec, dotProduct, mul_comm]
    rw [he, hsum, range_mulVecLin]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : i ∈ t
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (hc i hi))
    · rw [hx i hi, zero_smul]
      exact Submodule.zero_mem _
  rw [← Nat.cast_smul_eq_nsmul ℤ, Int.natCast_natAbs]
  rcases le_total 0 P.det with h | h
  · rwa [abs_of_nonneg h]
  · rwa [abs_of_nonpos h, neg_smul, neg_mem_iff]

end Triangular

variable [Fintype m]

/-- Split saturation and index with polynomial bounds for fixed-row-size
integer matrices. -/
theorem Box.fullSpan {A : Matrix n m ℤ} (hA : Box A B)
    {N : ℕ} (hn : Fintype.card n ≤ N) (hB : 1 ≤ B) :
    ∃ W d H, Summand.FullSpan A W d H ∧
      d ≤ N.factorial * B^N ∧
      Box W.B.val (N*B) := by
  obtain ⟨t,P,hp,hb,hc,hl⟩ := Triangular.frame hB hA
  obtain ⟨W, hw, hw'⟩ := Triangular.basis hp hb t
  choose c hc' using fun j => LinearMap.mem_range.mp
    (Triangular.index hc (hw ▸ W.proj_col_mem j))
  refine ⟨W,P.det.natAbs, Matrix.of fun i j => c j i,
    ⟨Int.natAbs_pos.mpr hp, ?_, Matrix.ext fun i j => congrFun (hc' j) i⟩,
    hb.det.trans ?_, hw'.mono (Nat.mul_le_mul_right _ hn)⟩
  · rw [← hw] at hl
    exact Matrix.ext fun i j => congrFun (W.mem_over.mp (hl j)) i
  · exact Nat.mul_le_mul (Nat.factorial_le hn) (Nat.pow_le_pow_right hB hn)

def spanCap (N B : ℕ) := N*(B+1) + N.factorial * ((N+1)*(B+1))^N + 1

theorem Box.fullSpan_small {A : Matrix n m ℤ} (hA : Box A B)
    {N : ℕ} (hn : Fintype.card n ≤ N) :
    ∃ W d H, Summand.FullSpan A W d H ∧
      d ≤ spanCap N B ∧ SmallBasis W (spanCap N B) := by
  obtain ⟨W,d,H,hf,hd,hw⟩ := (hA.mono (show B ≤ B+1 by omega)).fullSpan hn (by omega)
  have hc : N.factorial * ((N+1)*(B+1))^N ≤ spanCap N B := by
    unfold spanCap; omega
  refine ⟨W,d,H,hf, hd.trans (le_trans ?_ hc),
    hw.mono (by unfold spanCap; omega), ?_⟩
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.le_mul_of_pos_left _ (by omega)) _)
  · have hle : N*(B+1) ≤ (N+1)*(B+1) := Nat.mul_le_mul (by omega) (by omega)
    have hlo : 1 ≤ (N+1)*(B+1) := Nat.mul_pos (by omega) (by omega)
    exact ((hw.mono hle).inv hlo).mono ((Nat.mul_le_mul
      (Nat.factorial_le hn) (Nat.pow_le_pow_right hlo hn)).trans hc)

end OAI.NumberTheory.Transcendence.PeriodRelations.Orbit

/-!
## Absorbing polynomial losses
-/

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Orbit

/-- Polynomial majorization by a pure power. -/
def Soft (f : ℕ → ℕ) : Prop := ∃ e : ℕ, ∀ x, 2 ≤ x → f x ≤ x^e

/-- Polynomial bit bound by a pure power inside 2 ^. -/
def Light (f : ℕ → ℕ) : Prop := ∃ e : ℕ, ∀ x, 2 ≤ x → f x ≤ 2^(x^e)

variable {f g : ℕ → ℕ}

namespace Soft

lemma const (c : ℕ) : Soft fun _ => c :=
  ⟨c, fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h _)⟩

lemma arg : Soft fun x => x :=
  ⟨1, fun _ _ => (pow_one _).ge⟩

lemma of_le (hg : Soft g) (hle : ∀ x, 2 ≤ x → f x ≤ g x) : Soft f :=
  let ⟨e, he⟩ := hg; ⟨e, fun x h => (hle x h).trans (he x h)⟩

lemma mul (hf : Soft f) (hg : Soft g) : Soft fun x => f x * g x := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b, fun x h => (Nat.mul_le_mul (ha x h) (hb x h)).trans (pow_add ..).ge⟩

lemma sup (hf : Soft f) (hg : Soft g) : Soft fun x => max (f x) (g x) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨max a b, fun x h => max_le
    ((ha x h).trans (Nat.pow_le_pow_right (by omega) (le_max_left ..)))
    ((hb x h).trans (Nat.pow_le_pow_right (by omega) (le_max_right ..)))⟩

lemma add (hf : Soft f) (hg : Soft g) : Soft fun x => f x + g x :=
  ((const 2).mul (hf.sup hg)).of_le fun _ _ => by omega

lemma pow (hf : Soft f) (e : ℕ) : Soft fun x => f x ^ e :=
  let ⟨a,ha⟩ := hf
  ⟨a*e, fun x h => (Nat.pow_le_pow_left (ha x h) e).trans (pow_mul ..).ge⟩

lemma round (hf : Soft f) : ∃ e : ℕ, ∀ x, 2 ≤ x → f x ≤ x^e := hf

lemma pow2 (hf : Soft f) : Light fun x => 2 ^ f x :=
  let ⟨a,ha⟩ := hf
  ⟨a, fun x h => Nat.pow_le_pow_right (by decide) (ha x h)⟩

lemma light (hf : Soft f) : Light f :=
  let ⟨a,ha⟩ := hf
  ⟨a, fun x h => (ha x h).trans Nat.lt_two_pow_self.le⟩

end Soft

namespace Light

lemma const (c : ℕ) : Light fun _ => c := (Soft.const c).light

lemma round (hf : Light f) : ∃ e : ℕ, ∀ x, 2 ≤ x → f x ≤ 2^(x^e) := hf

lemma of_le (hg : Light g) (hle : ∀ x, 2 ≤ x → f x ≤ g x) : Light f :=
  let ⟨e, he⟩ := hg; ⟨e, fun x h => (hle x h).trans (he x h)⟩

lemma mul (hf : Light f) (hg : Light g) : Light fun x => f x * g x :=
  let ⟨a,ha⟩ := hf
  let ⟨b,hb⟩ := hg
  ((Soft.arg.pow a).add (Soft.arg.pow b)).pow2.of_le fun x h =>
    (Nat.mul_le_mul (ha x h) (hb x h)).trans (pow_add ..).ge

lemma sup (hf : Light f) (hg : Light g) : Light fun x => max (f x) (g x) :=
  let ⟨a,ha⟩ := hf
  let ⟨b,hb⟩ := hg
  ((Soft.arg.pow a).sup (Soft.arg.pow b)).pow2.of_le fun x h =>
    max_le
      ((ha x h).trans (Nat.pow_le_pow_right (by decide) (le_max_left ..)))
      ((hb x h).trans (Nat.pow_le_pow_right (by decide) (le_max_right ..)))

lemma add (hf : Light f) (hg : Light g) : Light fun x => f x + g x :=
  ((const 2).mul (hf.sup hg)).of_le fun _ _ => by omega

lemma pow_soft (hf : Light f) (hg : Soft g) : Light fun x => f x ^ g x :=
  let ⟨a,ha⟩ := hf
  ((Soft.arg.pow a).mul hg).pow2.of_le fun x h =>
    (Nat.pow_le_pow_left (ha x h) _).trans (pow_mul ..).ge

lemma pow (hf : Light f) (e : ℕ) : Light fun x => f x ^ e := hf.pow_soft (Soft.const e)

lemma span (hf : Light f) (N : ℕ) : Light fun x => spanCap N (f x) := by
  have h := hf.add (const 1)
  exact (((const N).mul h).add ((const N.factorial).mul (((const (N+1)).mul h).pow N))).add
    (const 1)

end Light

lemma spanCap_pos (N B : ℕ) : 0 < spanCap N B := Nat.zero_lt_succ _

lemma spanCap_mono (N : ℕ) : Monotone (spanCap N) := by
  intro x y h
  unfold spanCap
  gcongr

end OAI.NumberTheory.Transcendence.PeriodRelations.Orbit
