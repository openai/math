module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.DefectBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.Disk
public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.PositivePrimitives
import OAI.NumberTheory.Transcendence.Schanuel.CAT.Disk

/-!
# Gathering platters, products of disks

For *Arithmetic estimates* §10.1. See also OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram.Center (binary products, etc.).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Filter Arena OAI.NumberTheory.Transcendence.Schanuel.Circuit DigitWindows

namespace HodgeBounds

variable [Digit] {B : Type} {I : B → Type}

section Anchor
variable {R : B → ℕ → Type}

/-- Take this as an input to specialization to supply an anchor
in a measurement after specialization. -/
def SampleProduct.anchor (hot : Bool) (X : Type) [Alphabet X] [AddCommGroup X] :
    SampleProduct I R X where
  src := { J := Unit, X := fun _ => X, feed := fun _ => .anchor hot }
  pat := Pattern.single X

lemma sample_anchor [Facts] (hot : Bool) (X : Type) [Alphabet X] [AddCommGroup X]
    {A : Arena} (T : ℝ) (song : BlockStates I R A) :
    (SampleProduct.anchor hot X).sample T song = A.anchor X (if hot then T else 0) := by
  unfold SampleProduct.sample
  change (Pattern.single X).eval (packPi (fun _ : Unit => A.anchor X (if hot then T else 0))) = _
  rw [← A.anchor_pi]
  unfold Pattern.eval
  rw [gradeK_anchor, gradeQ_anchor]

open scoped Alphabet in
lemma fits_anchor (hot : Bool) {X : Type} [Alphabet X] [AddCommGroup X] {k : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hw : width X ≤ N * Real.log k) (hr : AddGroup.rank X ≤ N) :
    (SampleProduct.anchor (I := I) (R := R) hot X).src.Fits N k :=
  ⟨⟨(Nat.card_unique (α := Unit)).trans_le hN, fun _ => hw, fun _ => trivial⟩, fun _ => hr⟩

-- See also Tail.TurnProof, here exact finite-level.
lemma SpecAt.anchor [Facts] (hot : Bool) (X : Type) [Alphabet X] [AddCommGroup X]
    {A : Arena} {T k S C' ε : ℝ} (hT : 0 ≤ T) (hε : 0 ≤ ε)
    (song : ℂ → ℝ → BlockStates I R A) :
    SpecAt T k S C' ε (fun z θ => (SampleProduct.anchor hot X).sample T (song z θ))
      (fun _ => A.anchor X (if hot then T else 0)) where
  holo := OAI.NumberTheory.Transcendence.Schanuel.CAT.WHolo.const ..
  caps _ _ := caps_anchor _ (by cases hot <;> simp [hT]) (by cases hot <;> simp [hT])
  circle z _ θ _ := by rw [sample_anchor, dist_self]; positivity
  center _ _ := by rw [dist_self]; positivity

end Anchor

lemma SpecDisk.anchor [Facts] {ι : Type} (hot : ι → Bool)
    (X : ι → Type) [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)]
    {A : ι → Arena} {L : Filter ι} {T C' : ℝ} (hT : 0 ≤ T) {k S : ι → ℝ}
    {R : ι → B → ℕ → Type} (song : ∀ i, ℂ → ℝ → BlockStates I (R i) (A i)) :
    SpecDisk L T k S C'
      (fun i z θ => (SampleProduct.anchor (hot i) (X i)).sample T (song i z θ))
      (fun i _ => (A i).anchor (X i) (if hot i then T else 0)) :=
  fun _ he => .of_forall fun i => SpecAt.anchor _ _ hT he.le (song i)

variable {J : Type} [Finite J]
section
variable {R : B → ℕ → Type}

abbrev Sources.sum (s : J → Sources I R) : Sources I R where
  J := Σ j, (s j).J
  X p := (s p.1).X p.2
  feed p := (s p.1).feed p.2

lemma Sources.run_nest_emit_sum {A : Arena} (T : ℝ) (song : BlockStates I R A)
    (s : J → Sources I R) :
    run (nest (sum s).X).toEquiv ((sum s).emit T song) =
      packPi (fun j => (s j).emit T song) := by
  rw [emit, packPi_sigma]
  exact run_inv' ..

/-- One format allowance for a product of platters. -/
def stackFormat (J : Type) [Finite J] (N : ℕ) : ℕ := N + Nat.card J * N

lemma Sources.Fits.sum {s : J → Sources I R} {N : ℕ} {k : ℝ}
    (hs : ∀ j, (s j).Fits N k) (hk : 1 ≤ k) :
    (sum s).Fits (stackFormat J N) k := by
  have h j : (s j).Fits (stackFormat J N) k := (hs j).mono hk (Nat.le_add_right ..)
  refine ⟨⟨?_, fun p => (h p.1).width p.2, fun p => (h p.1).fits p.2⟩,
    fun p => (h p.1).rank p.2⟩
  let := Fintype.ofFinite J
  change Nat.card (Σ j, (s j).J) ≤ N + _
  rw [Nat.card_sigma]
  exact (Finset.sum_le_sum fun j _ => (hs j).card).trans
    (by simp [Nat.card_eq_fintype_card])

def SampleProduct.product {X : J → Type} [∀ j, AddCommGroup (X j)]
    (p : ∀ j, SampleProduct I R (X j)) : SampleProduct I R (∀ j, X j) where
  src := Sources.sum (fun j => (p j).src)
  pat := (Pattern.pi (fun j => (p j).pat)).pre
    (nest (Sources.sum (fun j => (p j).src)).X)

lemma SampleProduct.fits_product {X : J → Type} [∀ j, AddCommGroup (X j)]
    {p : ∀ j, SampleProduct I R (X j)} {N : ℕ} {k : ℝ}
    (hp : ∀ j, (p j).src.Fits N k) (hk : 1 ≤ k) :
    (product p).src.Fits (stackFormat J N) k :=
  Sources.Fits.sum hp hk

end

lemma CompactPlatter.product {ι : Type*} {R : ι → B → ℕ → Type}
    {X : J → ι → Type} [∀ j i, AddCommGroup (X j i)]
    {p : ∀ j i, SampleProduct I (R i) (X j i)}
    {L : Filter ι} {k : ι → ℝ} (hp : ∀ j, CompactPlatter L k (p j))
    (hk : ∀ᶠ i in L, 1 ≤ k i) :
    CompactPlatter L k (fun i => SampleProduct.product (fun j => p j i)) := by
  choose n hn using hp
  obtain ⟨N, hN⟩ := (Set.finite_range n).bddAbove
  refine ⟨stackFormat J N, ?_⟩
  filter_upwards [eventually_all.mpr hn, hk] with i h hi
  exact SampleProduct.fits_product (fun j => (h j).mono hi (hN (Set.mem_range_self j))) hi

end HodgeBounds

open OAI.NumberTheory.Transcendence.Schanuel.CAT

namespace HodgeBounds

variable [Digit]

section
variable {J : Type} {A : Arena} {X : J → Type} [∀ j, AddCommGroup (X j)]

omit [∀ j, AddCommGroup (X j)] in
lemma wholo_pi [fi : Finite J] {u : ∀ j, ℂ → A (X j)} {S : Set ℂ}
    (h : ∀ j, WHolo (u j) S) :
    WHolo (fun z => packPi (fun j => u j z)) S := by
  induction J, fi using nary_induction_fin with
  | empty =>
    simp only [packPi_empty]
    exact WHolo.const ..
  | peel _ i ih =>
    simp_rw [fun z => packPi_splitAt (fun j => u j z) i]
    exact ((h i).map₂ (ih (fun j => h _)) PreservesInterpolation.wMap_pack).map (PreservesInterpolation.wMap_run _)

omit [∀ j, AddCommGroup (X j)] in
lemma dist_packPi_le [Finite J] {x y : ∀ j, A (X j)} {δ : ℝ}
    (hd : 0 ≤ δ) (h : ∀ j, dist (x j) (y j) ≤ δ) :
    dist (packPi x) (packPi y) ≤ √(Nat.card J : ℝ) * δ := by
  let := Fintype.ofFinite J
  rw [← sq_le_sq₀ dist_nonneg (by positivity), sq_packPi, mul_pow,
    Real.sq_sqrt (by positivity), Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun j _ => pow_le_pow_left₀ dist_nonneg (h j) _

lemma SpecAt.pi [Facts] [Finite J] {T k S C' δ : ℝ} (hT : 0 ≤ T) (hd : 0 ≤ δ)
    {x : ∀ j, ℂ → ℝ → A (X j)} {Y : ∀ j, ℂ → A (X j)}
    (h : ∀ j, SpecAt T k S C' δ (x j) (Y j)) :
    SpecAt T k S C' (√(Nat.card J : ℝ) * δ)
      (fun z θ => packPi (fun j => x j z θ)) (fun z => packPi (fun j => Y j z)) where
  holo := wholo_pi (fun j => (h j).holo)
  caps z hz := Caps.packPi hT (fun j => (h j).caps z hz)
  circle z hz θ hg := by
    rw [mul_assoc]
    exact dist_packPi_le (by positivity) (fun j => (h j).circle z hz θ hg)
  center z hz := by
    rw [mul_assoc]
    exact dist_packPi_le (by positivity) (fun j => (h j).center z hz)

end

variable [Facts] {J ι : Type} [Finite J] {A : ι → Arena} {X : J → ι → Type}
  [∀ j i, AddCommGroup (X j i)]
  {L : Filter ι} {T : ℝ} {k S : ι → ℝ}

lemma SpecDisk.pi (hT : 0 ≤ T) {x : ∀ j i, ℂ → ℝ → A i (X j i)}
    {Y : ∀ j i, ℂ → A i (X j i)}
    {C' : ℝ} (h : ∀ j, SpecDisk L T k S C' (x j) (Y j)) :
    SpecDisk L T k S C'
      (fun i z θ => packPi (fun j => x j i z θ)) (fun i z => packPi (fun j => Y j i z)) := by
  intro ε he
  obtain ⟨c,hc⟩ := exists_gt (√(Nat.card J : ℝ))
  have hc' := (Real.sqrt_nonneg _).trans_lt hc
  have hd := div_pos he hc'
  filter_upwards [eventually_all.mpr fun j => h j _ hd] with i hi
  refine (SpecAt.pi hT hd.le hi).weaken le_rfl ?_ (Set.Subset.refl _)
  exact (mul_le_mul_of_nonneg_right hc.le hd.le).trans_eq (mul_div_cancel₀ _ hc'.ne')

lemma pi_specDisk (hT : 0 ≤ T) (hk : ∀ᶠ i in L, 0 ≤ k i)
    {x : ∀ j i, ℂ → ℝ → A i (X j i)} {Y : ∀ j i, ℂ → A i (X j i)}
    (h : ∀ j, ∃ C', 0 < C' ∧ SpecDisk L T k S C' (x j) (Y j)) :
    ∃ C', 0 < C' ∧ SpecDisk L T k S C'
      (fun i z θ => packPi (fun j => x j i z θ)) (fun i z => packPi (fun j => Y j i z)) := by
  choose c _ hc using h
  obtain ⟨d, hd⟩ := (Set.finite_range c).bddAbove
  exact ⟨max 1 d, zero_lt_one.trans_le (le_max_left ..), SpecDisk.pi hT
    fun j => (hc j).mono hk ((hd (Set.mem_range_self j)).trans (le_max_right ..))⟩

end HodgeBounds

end OAI.NumberTheory.Transcendence.PeriodBounds
