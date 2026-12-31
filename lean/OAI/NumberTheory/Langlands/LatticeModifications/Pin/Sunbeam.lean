module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Cast
public import OAI.NumberTheory.Langlands.Fr.Trace
public import OAI.NumberTheory.Langlands.Fr.RibbonBasic

/-!
# A full-column pin stage
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pin

open ArithmeticGeometry.Langlands

open Fr Digit Matrix

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "A" => AinfC p
local notation "R" => FrameC p

def iris (i : ι) (z : Rˣ) : Fr p ι :=
  Cell.diagFr fun k ↦ if i = k then z⁻¹ else 1

def cell (z : Rˣ) (f : Fr p ι) : Cell p ι :=
  ⟨f * Cell.diagFr (fun _ => z⁻¹), Finset.univ, z⟩

def beam (i j : ι) (z : Rˣ) (f : Fr p ι) : Stage p ι :=
  ⟨cell z f,i,j⟩

variable (i j : ι) (z : (FrameC p)ˣ) (f : Fr p ι)

lemma cell_lower : (cell z f).lower = f := by
  simp only [cell, Cell.lower, Finset.mem_univ, ↓reduceIte]
  rw [mul_assoc, ← map_mul, show (fun _ : ι => z⁻¹) * (fun _ => z) = 1 from
    funext fun _ => inv_mul_cancel z, map_one,mul_one]

lemma cell_entry (k r : ι) :
    (cell z f).frame.val k r = f.val k r * (z⁻¹).val :=
  mul_diagonal (fun _ => (z⁻¹).val) f.val k r

lemma cell_smul {Z : A} (hZ : algebraMap A R Z = z) (k) :
    Z • (cell z f).frame.val.col k = f.val.col k := by
  ext
  simp [col_apply, cell_entry, Algebra.smul_def, hZ]
  rw [mul_left_comm, ← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one]

lemma iris_col (k : ι) :
    (f * iris i z).val.col k =
      if i = k then (cell z f).frame.val.col k else f.val.col k := by
  ext r
  change (f.val * Matrix.diagonal fun k => (if i = k then z⁻¹ else 1).val) r k = _
  rw [mul_diagonal]
  split <;> simp [cell_entry]

lemma deck_iris (hz : ∃ a : A, algebraMap A R a = z) :
    deck (f * iris i z) = deck f ⊔ thread (cell z f).frame i := by
  obtain ⟨a,ha⟩ := hz
  apply le_antisymm
  · rw [deck_le]
    intro k
    rw [iris_col]
    split
    · subst k
      exact Submodule.mem_sup_right (Submodule.subset_span rfl)
    · exact Submodule.mem_sup_left (col_mem_deck ..)
  · have hi := col_mem_deck (f * iris i z) i
    rw [iris_col, ite_eq_left rfl] at hi
    refine sup_le (deck_le.mpr fun k => ?_) (thread_le.mpr hi)
    by_cases e : i = k
    · subst k
      rw [← cell_smul z f ha]
      exact Submodule.smul_mem _ _ hi
    · simpa only [iris_col, ite_eq_right e] using col_mem_deck (f * iris i z) k

lemma spot (hne : i ≠ j) (hz : ∃ a : A, algebraMap A R a = z) (ho : Fr.ord z.val = 1)
    {x} (hx : deck x = deck (f * iris i z)) :
    (beam i j z f).Spot z x := by
  refine ⟨rfl,⟨hz,ho⟩, Finset.mem_univ _, Finset.mem_univ _, hne, ?_, ?_⟩
  · simp [hx, deck_iris _ _ _ hz,beam,cell_lower]
  · rw [hx, deck_iris _ _ _ hz]
    obtain ⟨a,ha⟩ := hz
    refine sup_le (deck_le.mpr fun k => ?_) (thread_le_deck i)
    rw [← cell_smul z f ha]
    exact Submodule.smul_mem _ _ (col_mem_deck ..)

def inside (m : GL ι A) : Fr p ι :=
  GeneralLinearGroup.map (algebraMap A R) m

lemma deck_inside (m : GL ι A) :
    deck (f * inside m) = deck f := by
  apply le_antisymm
  · rw [deck_le_deck_iff, inv_mul_cancel_left]
    exact fun i j => ⟨_,rfl⟩
  · rw [deck_le_deck_iff, _root_.mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one,inside,← map_inv]
    exact fun i j => ⟨_,rfl⟩

variable (m : GL ι (AinfC p))

lemma cell_inside :
    (cell z (f * inside m)).frame = (cell z f).frame * inside m := by
  ext k r
  rw [cell_entry,Units.val_mul, Units.val_mul,mul_apply,mul_apply,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by rw [cell_entry,mul_right_comm]

lemma col_inside (k) :
    (cell z (f * inside m)).frame.val.col k =
      ∑ r, m.val r k • (cell z f).frame.val.col r := by
  ext
  rw [cell_inside, Units.val_mul,col_apply,mul_apply,Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => by rw [Pi.smul_apply, Algebra.smul_def,mul_comm];rfl

lemma turn {Z : A} (hz : algebraMap A R Z = z) (ho : Fr.ord z.val = 1)
    (hne : i ≠ j)
    (hm : ∀ a b, (b ≠ i ∨ a = b) → m.val a b = if a = b then 1 else 0)
    {q : ℚ} (hq : 0 ≤ q)
    {u : A} (hd : Z ∣ m.val j i - boxBracket p q * u)
    {D} {exact : Prop} (hu : exact → IsUnit u)
    {x} (hx : Mate D x (f * inside m * iris i z)) :
    (beam i j z f).Turn x D (logP p * q) exact := by
  unfold beam Stage.Turn
  dsimp only
  refine ⟨cell z (f * inside m), ⟨⟨_,hz⟩,ho⟩, rfl, ?_, ?_, ?_, q,u,rfl,?_,hu⟩
  · rw [cell_inside, deck_inside]
  · rw [cell_lower,cell_lower,deck_inside]
  · rw [le_antisymm hx.1.span hx.2.span, span_eq,
      deck_iris i z _ ⟨_,hz⟩,deck_inside,cell_lower,span_eq,sup_right_comm]
    rfl
  have he k (hk : k ≠ i) :
      (cell z (f * inside m)).frame.val.col k = (cell z f).frame.val.col k := by
    simp [col_inside, fun a => hm a k (.inl hk)]
  refine ⟨hq,Finset.mem_univ _, Finset.mem_univ _,hne,?_,?_⟩
  · intro k _ hk
    rw [he _ hk,sub_self]
    exact Submodule.zero_mem _
  · rw [cell_lower, he _ hne.symm, col_inside]
    let s := Finset.univ.erase i
    have hj : j ∈ s := Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ j⟩
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hm i i (.inr rfl),
      ite_eq_left rfl, one_smul, add_sub_cancel_right, ← Finset.sum_erase_add _ _ hj,
      add_sub_assoc,smul_smul,mul_comm u,← sub_smul]
    apply Submodule.add_mem
    · apply Submodule.mem_sup_right
      refine sum_mem fun k hk => Submodule.smul_mem _ _ ?_
      obtain ⟨hk₁,hk⟩ := Finset.mem_erase.mp hk
      have hk₂ := (Finset.mem_erase.mp hk).1
      exact Submodule.subset_span ⟨k,Finset.mem_univ _,hk₁,hk₂,(he k hk₂).symm⟩
    · apply Submodule.mem_sup_left
      obtain ⟨a,ha⟩ := hd
      rw [ha,mul_comm Z,mul_smul,cell_smul z _ hz]
      exact deck_le_span (Submodule.smul_mem _ _ (col_mem_deck ..))

end OAI.NumberTheory.Langlands.LatticeModifications.Pin
