module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Tube.Word
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Index.Vector

/-!
# Products of principal modules and their symmetries
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Tube

open ArithmeticGeometry.Langlands

open Index Costume

section
variable {p : ℕ} [Fact p.Prime] {I : Type}
variable {R : Type} [NormedCommRing R] [Algebra (AinfC p) R]

variable (p) in
def Case (z : I → R) := cells (fun i => core p (z i))

lemma mem_case {z x : I → R} : x ∈ Case p z ↔ ∀ i, z i ∣ x i := by
  simp [Case, mem_core]

lemma case_mono {z y : I → R} (h : ∀ i, z i ∣ y i) : Case p y ≤ Case p z :=
  cells_mono fun i => core_mono (h i)

lemma case_assoc {z y : I → R} (h : ∀ i, Associated (z i) (y i)) : Case p z = Case p y :=
  le_antisymm (case_mono fun i => (h i).symm.dvd) (case_mono fun i => (h i).dvd)

variable (p) in
def Box (z : R) := Case p (I:=I) (fun _ => z)

variable (p) in
lemma box_range (z : R) : Box p (I:=I) z = (axle p z).range := by
  ext x
  rw [Box, mem_case]
  constructor
  · intro h
    choose a ha using h
    exact ⟨a, (funext ha).symm⟩
  · rintro ⟨a, rfl⟩ i
    exact ⟨_, rfl⟩

variable [Fintype I] [DecidableEq I]

lemma roll_cells_le {X Y : I → Plane p R} {M : Change I R}
    (h : ∀ i j, ∀ z ∈ X j, M.val i j * z ∈ Y i) : roll M (cells X) ≤ cells Y :=
  roll_le.mpr fun _ hx => mem_cells.mpr fun i => Submodule.sum_mem _ fun j _ =>
    h i _ _ (mem_cells.mp hx j)

variable {M : Change I R} {S : Type}

lemma roll_le_iff {X Y : Plane p (I → R)} : roll M X ≤ Y ↔ X ≤ roll M⁻¹ Y := by
  constructor
  · intro h; simpa using roll_mono (M:=M⁻¹) h
  · intro h
    simpa [←roll_mul] using roll_mono (M:=M) h

lemma roll_cases_le {w : I → S} (h : Block w M) (z : S → R) :
    roll M (Case p (z ∘ w)) ≤ Case p (z ∘ w) := by
  refine roll_cells_le fun i j x hx => ?_
  rw [mem_core] at hx ⊢
  by_cases e : w i = w j
  · rw [Function.comp_apply, e]
    exact dvd_mul_of_dvd_right hx _
  rw [h.front _ _ e, zero_mul]
  exact dvd_zero _

lemma roll_cases {w : I → S} (h : Block w M) (z : S → R) :
    roll M (Case p (z ∘ w)) = Case p (z ∘ w) :=
  le_antisymm (roll_cases_le h z) (by simpa using roll_le_iff.mp (roll_cases_le h.inv z))

lemma triv_block (M : Change I R) (s : S) : Block (fun _ => s) M :=
  ⟨fun _ _ h => (h rfl).elim, fun _ _ h => (h rfl).elim⟩

@[simp] lemma roll_box (M : Change I R) (z : R) : roll M (Box p z) = Box p z :=
  roll_cases (triv_block M ()) (fun _ => z)

variable [Potable p R]

lemma roll_safe_le {w : I → S} (h : Block w M) (g : Safe M) (f : S → Plane p R)
    (k : ∀ s x y, x ∈ drum p 0 → y ∈ f s → x * y ∈ f s) :
    roll M (cells (fun i => f (w i))) ≤ cells (fun i => f (w i)) := by
  refine roll_cells_le fun i j x hx => ?_
  by_cases e : w i = w j
  · rw [e]
    refine k _ _ _ ?_ hx
    rw [mem_drum, pRad_zero]
    exact (norm_entry ..).trans g.front
  rw [h.front _ _ e, zero_mul]
  exact Submodule.zero_mem _

lemma roll_safe {w : I → S} (h : Block w M) (g : Safe M) (f : S → Plane p R)
    (k : ∀ s x y, x ∈ drum p 0 → y ∈ f s → x * y ∈ f s) :
    roll M (cells (fun i => f (w i))) = cells (fun i => f (w i)) :=
  le_antisymm (roll_safe_le h g f k)
    (by simpa using roll_le_iff.mp (roll_safe_le h.inv g.inv f k))

/-- Enclosed between products of balls modulo the core. -/
structure Packed (z : R) (C : ℝ) (f : I → ℝ) (X : Plane p (I → R)) : Prop where
  above : X ≤ cells (fun i => filt p z (f i - C))
  below : cells (fun i => filt p z (f i + C)) ≤ X

omit [Potable p R] [Algebra (AinfC p) R] in
structure Flagged [Preorder S] (w : I → S) (p : ℕ) (B : ℝ) (M : Change I R) : Prop where
  upper : ∀ i j, ¬w i ≤ w j → M.val i j = 0
  lower : ∀ i j, ¬w i ≤ w j → M⁻¹.val i j = 0
  front : ‖M.val‖ ≤ pRad p (-B)
  rear : ‖M⁻¹.val‖ ≤ pRad p (-B)

variable [Preorder S] {w : I → S} {B C : ℝ}

omit [Fact p.Prime] [Potable p R] [Algebra (AinfC p) R] in
lemma Flagged.inv (h : Flagged w p B M) : Flagged w p B M⁻¹ :=
  ⟨h.lower, h.upper, h.rear, h.front⟩

lemma Flagged.le (h : Flagged w p B M) {f g : I → ℝ}
    (e : ∀ i j, w i ≤ w j → g i ≤ -B + f j) (z : R) :
    roll M (cells (fun i => filt p z (f i))) ≤ cells (fun i => filt p z (g i)) := by
  refine roll_cells_le fun i j x hx => ?_
  by_cases k : w i ≤ w j
  · exact filt_less (e _ _ k) (filt_mul ((norm_entry ..).trans h.front) hx)
  rw [h.upper _ _ k, zero_mul]
  exact Submodule.zero_mem _

lemma Packed.rolled {f : I → ℝ} {z} {X : Plane p (I → R)} (hx : Packed z C f X) (h : Flagged w p B M)
    (e : ∀ i j, w i ≤ w j → f i ≤ f j) :
    Packed z (C + B) f (roll M X) := by
  constructor
  · exact (roll_mono hx.above).trans (h.le (fun i j hij => by linarith [e i j hij]) z)
  · rw [←inv_inv M, ←roll_le_iff]
    exact le_trans (h.inv.le (fun i j hij => by linarith [e i j hij]) z) hx.below

end

variable {p : ℕ} [Fact p.Prime] {R : Type} [AddCommGroup R] [Module (AinfC p) R]

def toll (X Y K : Plane p R) := gap (X ⊓ K) (Y ⊓ K)

variable [Laws] {X Y A B J K : Plane p R}

lemma toll_mono (hx : X ≤ A) (hy : B ≤ Y) : toll X Y K ≤ toll A B K :=
  gap.mono (inf_le_inf hx le_rfl) (inf_le_inf hy le_rfl)

lemma toll_gap : toll X Y K = gap (X ⊓ K) Y := by
  rw [toll, ←Laws.inf, inf_comm Y, ←inf_assoc, inf_eq_left.mpr inf_le_right, Laws.inf]

lemma toll_near (h : Y ≤ X) (e : X ⊓ J ≤ K ⊔ Y) : toll X Y J ≤ toll X Y K := by
  rw [toll_gap, toll_gap]
  apply gap.of_le_sup
  rw [inf_comm X K, sup_comm _ Y, ←sup_inf_assoc_of_le _ h, sup_comm Y]
  exact le_inf e inf_le_left

lemma toll_triangle (Z : Plane p R) (hx : A ≤ X) (hy : Y ≤ B) :
    toll Z B K ≤ gap Z A + toll X Y K := by
  refine (gap.triangle _ (X ⊓ K) _).trans (add_le_add ?_ (toll_mono le_rfl hy))
  change toll Z X K ≤ _
  rw [toll_gap]
  exact gap.mono inf_le_left hx

variable {I : Type} [Fintype I]

lemma toll_cells (X Y K : I → Plane p R) :
    toll (cells X) (cells Y) (cells K) = ∑ i, toll (X i) (Y i) (K i) := by
  rw [toll, ←cells_inf, ←cells_inf, gap_cells]; rfl

lemma toll_roll {S : Type} [CommRing S] [Algebra (AinfC p) S] [DecidableEq I]
    (M : Change I S) (X Y K : Plane p (I → S)) :
    toll (roll M X) (roll M Y) (roll M K) = toll X Y K := by
  rw [toll, ←roll_inf, ←roll_inf, gap_roll, toll]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Tube
