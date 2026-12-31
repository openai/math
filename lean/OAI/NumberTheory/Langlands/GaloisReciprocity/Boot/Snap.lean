module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

namespace Boot

/-!
# Timestamps

Bins for the physical mesh in the exact forward theorem. Later we can
make a coarser choice on any particular band, using only boundedly many
pieces (crucial for pricing).
-/

open Filter Set ArithmeticIntersections

abbrev Bin (m : ℕ) := Fin (2*m^80+1)

def stamp {m} (b : Bin m) : ℝ := -(m:ℝ)^79 + b.val / (m:ℝ)

def cuts (m : ℕ) : Finset ℝ := Finset.univ.image (@stamp m)

theorem card_cuts (m) : (cuts m).card ≤ 2*m^80+1 := by
  simpa [cuts] using (Finset.card_image_le (s:=Finset.univ) (f:=@stamp m))

def snap (m : ℕ) (x : ℝ) : Bin m :=
  ⟨min (2*m^80) ⌈(x+(m:ℝ)^79)*m⌉₊, Nat.lt_succ_of_le (min_le_left ..)⟩

variable {m : ℕ} (hm : 0 < m) {x : ℝ}

include hm

theorem snap_le (b : Bin m) :
    snap m x ≤ b ↔ 2*m^80 ≤ b.val ∨ x ≤ stamp b := by
  unfold snap stamp
  change min _ _ ≤ b.val ↔ _
  rw [min_le_iff, Nat.ceil_le]
  refine or_congr Iff.rfl ?_
  rw [← le_div_iff₀ (by positivity : (0:ℝ)<m)]
  constructor <;> intro <;> linarith

theorem snap_eq {y : ℝ} (h : ∀ c ∈ cuts m, x ≤ c ↔ y ≤ c) :
    snap m x = snap m y := by
  refine eq_of_forall_ge_iff fun b => ?_
  rw [snap_le hm, snap_le hm, h _ (Finset.mem_image_of_mem stamp (Finset.mem_univ b))]

theorem stamp_ok (b : Bin m) : |stamp b| ≤ (m:ℝ)^79 := by
  have h : (b.val:ℝ) / m ≤ 2*(m:ℝ)^79 := by
    rw [div_le_iff₀ (by positivity), mul_assoc, ← pow_succ]
    exact_mod_cast Nat.lt_succ_iff.mp b.isLt
  rw [stamp, abs_le]
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · linarith

theorem snap_near (hx : |x| ≤ (m:ℝ)^79) :
    x ≤ stamp (snap m x) ∧ stamp (snap m x) ≤ x + (m:ℝ)⁻¹ := by
  let u := (x+(m:ℝ)^79)*m
  have mp : (0:ℝ)<m := by positivity
  have hul : 0 ≤ u := mul_nonneg (by linarith [(abs_le.mp hx).1]) mp.le
  have hu : ⌈u⌉₊ ≤ 2*m^80 := by
    rw [Nat.ceil_le]; push_cast
    unfold u
    nlinarith [(abs_le.mp hx).2]
  have e : (snap m x).val = ⌈u⌉₊ := min_eq_right hu
  rw [stamp,e, neg_add_eq_sub]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ mp]
    exact Nat.le_ceil u
  · rw [sub_le_iff_le_add, div_le_iff₀ mp]
    nlinarith [(Nat.ceil_lt_add_one hul).le, inv_mul_cancel₀ mp.ne']

omit hm in
theorem measurable_snap (m : ℕ) : Measurable (snap m) := by
  apply Monotone.measurable
  intro x y h
  change min (_:ℕ) _ ≤ min _ _
  gcongr

omit hm
variable {L : ℝ}

/-- A patch plan for stamps on a physical band, to tolerance δ. -/
structure Patch (m : ℕ) (δ : ℝ) (n : ℕ) (J : FBand L) where
  idx : Type
  [fin : Fintype idx]
  card : Fintype.card idx ≤ n
  band : idx → FBand L
  sub (i) : band i ≤ J
  partition (x : ℝ) (hx : x ∈ J.region) : ∃! i, x ∈ (band i).region
  coarse : Bin m → ℝ
  near (b) : |coarse b - stamp b| ≤ δ
  reads (i) (x : ℝ) (hx : x ∈ (band i).region) : coarse (snap m x) = (band i).hi

attribute [instance] Patch.fin

variable {n : ℕ} {δ : ℝ} {I J K : FBand L}

include hm

private theorem patch_short (hm' : (m:ℝ)⁻¹ ≤ δ) (hn : 0 < n) (hl : J.len ≤ δ)
    (h : ∀ x ∈ J.region, |x| ≤ (m:ℝ)^79) :
    Nonempty (Patch m δ n J) := by
  refine ⟨⟨Unit, by simpa using Nat.succ_le_of_lt hn, fun _ => J, fun _ => le_rfl,
    fun _ hx => ⟨(),hx,fun _ _ => rfl⟩,
    fun b => if |J.hi - stamp b| ≤ δ then J.hi else stamp b, ?_,?_⟩⟩
  · intro b
    split_ifs
    · assumption
    · simpa using (inv_nonneg.mpr (Nat.cast_nonneg m)).trans hm'
  · rintro _ x ⟨a,b⟩
    rw [ite_eq_left]
    rw [abs_le]
    unfold FBand.len at hl
    have := snap_near hm (h x ⟨a,b⟩)
    constructor <;> linarith

omit hm in
private theorem sub_region (h : I ≤ J) : I.region ⊆ J.region :=
  Ioc_subset_Ioc h.1 h.2

private theorem splice (p : Patch m δ 1 I) (q : Patch m δ n K)
    (b : Bin m) (d : ℝ) (hd : stamp b = d)
    (hl : I.lo = J.lo) (hu : K.hi = J.hi)
    (hi : I.hi = d) (hk : K.lo = d)
    (hs : d < (m:ℝ)^79) :
    Nonempty (Patch m δ (n+1) J) := by
  have ii : I ≤ J := ⟨hl.ge,by linarith [K.lt]⟩
  have kk : K ≤ J := ⟨by linarith [I.lt],hu.le⟩
  have left {i x} (h : x ∈ (p.band i).region) : x ≤ d :=
    (sub_region (p.sub i) h).2.trans_eq hi
  have right {i x} (h : x ∈ (q.band i).region) : d < x :=
    hk.symm.trans_lt (sub_region (q.sub i) h).1
  have stop : ¬2*m^80 ≤ b.val := by
    intro hn
    have e : 2*(m:ℝ)^79 ≤ b.val / (m:ℝ) := by
      rw [le_div_iff₀ (by positivity : (0:ℝ)<m),mul_assoc,← pow_succ]
      exact_mod_cast hn
    unfold stamp at hd
    linarith
  have e (x : ℝ) : snap m x ≤ b ↔ x ≤ d := by rw [snap_le hm, hd, or_iff_right stop]
  refine ⟨⟨p.idx ⊕ q.idx, ?_, Sum.elim p.band q.band, ?_, ?_,
    fun a => if a ≤ b then p.coarse a else q.coarse a, ?_, ?_⟩⟩
  · rw [Fintype.card_sum, add_comm n]
    exact Nat.add_le_add p.card q.card
  · rintro (i|i)
    · exact (p.sub i).trans ii
    · exact (q.sub i).trans kk
  · rintro x ⟨lo,hi'⟩
    rcases le_or_gt x d with h|h
    · obtain ⟨i,hh,un⟩ := p.partition x ⟨by rwa [hl], by rwa [hi]⟩
      refine ⟨.inl i,hh, ?_⟩
      rintro (j|j) hj
      · exact congrArg _ (un j hj)
      exact (h.not_gt (right hj)).elim
    · obtain ⟨i,hh,un⟩ := q.partition x ⟨by rwa [hk], by rwa [hu]⟩
      refine ⟨.inr i,hh, ?_⟩
      rintro (j|j) hj
      · exact (h.not_ge (left hj)).elim
      exact congrArg _ (un j hj)
  · intro a
    split_ifs
    · exact p.near a
    · exact q.near a
  · rintro (i|i) x hx
    · exact (ite_eq_left ((e x).mpr (left hx))).trans (p.reads i x hx)
    · exact (ite_eq_right (mt (e x).mp (right hx).not_ge)).trans (q.reads i x hx)

theorem patch (hδ : 0 < δ) (hm' : (m:ℝ)⁻¹ ≤ δ/4) (hl : J.len ≤ n * (δ/2))
    (h : ∀ x ∈ J.region, |x| ≤ (m:ℝ)^79) :
    Nonempty (Patch m δ n J) := by
  induction n generalizing J with
  | zero => simp at hl; exact (J.len_pos.not_ge hl).elim
  | succ n ih =>
    rcases le_or_gt J.len δ with hs|hs
    · exact patch_short hm (by linarith) (by omega) hs h
    unfold FBand.len at hs hl
    let x := J.lo + δ/2
    let d := stamp (snap m x)
    have hx : x ∈ J.region := by
      unfold x
      exact ⟨by linarith, by linarith⟩
    obtain ⟨g : x ≤ d, g' : d ≤ _⟩ := snap_near hm (h x hx)
    unfold x at g g'
    have gd : d < J.hi := by linarith
    let I : FBand L := ⟨J.lo,d,by linarith, by linarith [J.short]⟩
    let K : FBand L := ⟨d,J.hi,gd, by linarith [J.short]⟩
    have i : I ≤ J := ⟨le_rfl,gd.le⟩
    have k : K ≤ J := ⟨I.lt.le,le_rfl⟩
    have gl : I.len ≤ δ := show d - J.lo ≤ δ by linarith
    have kh : K.len ≤ n * (δ/2) := by
      push_cast at hl
      change J.hi - d ≤ _
      linarith
    obtain ⟨p⟩ := patch_short hm (by linarith) Nat.zero_lt_one gl
      (fun y hy => h y (sub_region i hy))
    obtain ⟨q⟩ := ih kh (fun y hy => h y (sub_region k hy))
    exact splice hm p q (snap m x) d rfl rfl rfl rfl rfl
      (gd.trans_le (abs_le.mp (h _ ⟨J.lt, le_rfl⟩)).2)

end Boot
end OAI.NumberTheory.Langlands.GaloisReciprocity
