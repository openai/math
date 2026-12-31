module

public import OAI.NumberTheory.Langlands.HideDefs
public import OAI.NumberTheory.Langlands.Traffic
public import OAI.NumberTheory.Langlands.Body.BodyEstimates

/-!
# Hiding costs

Comparison with volume, drift, traffic. Cost of coset readings. Canonical reading,
and cost estimate via the two-chain page interface.
-/

@[expose] public section
noncomputable section
open scoped Pointwise
namespace OAI.NumberTheory.Langlands

open Combinatorics.Langlands

variable {W V : Type} [AddCommGroup W] [AddCommGroup V]

namespace Reading

variable (r s : Reading W) (A B : Body W) (H : AddSubgroup W)

theorem mem_diff (w) : w ∈ r.diff ↔ ∃ x y, r.part.same x y ∧ x - y = w := Iff.rfl

theorem sub_mem_diff {x y} (h : r.part.same x y) : x - y ∈ r.diff :=
  ⟨_, _, h, rfl⟩

theorem diff_antitone : Antitone (diff (W := W)) := by
  intro r s h w
  rintro ⟨x, y, he, rfl⟩
  exact sub_mem_diff _ (he.mono h)

@[simp] theorem diff_coset : (coset H).diff = Body.subgroup H := by
  ext x; simp only [mem_diff, coset_same, Body.mem_subgroup]
  exact ⟨by rintro ⟨a, b, h, rfl⟩; exact h, fun h => ⟨x, 0, by simpa, sub_zero _⟩⟩

@[simp] theorem coset_bot : coset (⊥ : AddSubgroup W) = ⊤ := by ext; simp [coset_same, sub_eq_zero]
@[simp] theorem coset_top : coset (⊤ : AddSubgroup W) = ⊥ := by ext; simp [coset_same]

theorem diff_prod (s : Reading V) : (r.prod s).diff = r.diff.prod s.diff := by
  ext ⟨x, y⟩
  simp only [mem_diff, part_prod, Partn.same_prod, Body.mem_prod]
  constructor
  · rintro ⟨a, b, ⟨h₁, h₂⟩, h⟩
    exact ⟨⟨_, _, h₁, congrArg Prod.fst h⟩, ⟨_, _, h₂, congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨a, b, h, rfl⟩, ⟨c, d, k, rfl⟩⟩
    exact ⟨(a, c), (b, d), ⟨h, k⟩, rfl⟩

theorem hideCost_eq : r.hideCost A = 2 * r.diff.drift A + (A.vol - r.hidden) := by
  unfold hideCost Body.drift; ring

variable [Finite W]

theorem hidden_le_vol_diff : r.hidden ≤ r.diff.vol := by
  rw [← logSize_cell _ 0]
  refine logSize_mono ?_
  intro x hx
  rw [← sub_zero x]
  exact sub_mem_diff _ (Partn.same.symm hx)

theorem gap_le_hideCost : r.diff.gap A ≤ r.hideCost A := by
  rw [Body.gap, hideCost]
  refine add_le_add le_rfl ?_
  rw [Body.drift, add_comm A]
  exact sub_le_sub le_rfl r.hidden_le_vol_diff

theorem hideCost_nonneg : 0 ≤ r.hideCost A :=
  (Body.gap_nonneg ..).trans (gap_le_hideCost ..)

theorem drift_le_hideCost : r.diff.drift A ≤ r.hideCost A :=
  (Body.drift_le_gap ..).trans (gap_le_hideCost ..)

theorem err_le_hideCost : A.err ≤ r.hideCost A := by
  refine le_trans ?_ (gap_le_hideCost ..)
  rw [Body.gap_comm]; exact Body.err_le_gap ..

theorem hideCost_triangle : r.hideCost B ≤ r.hideCost A + A.gap B := by
  rw [hideCost_eq, hideCost_eq, Body.gap]
  linarith only [Body.drift_triangle r.diff A B, Body.drift_swap A B]

theorem abs_hidden_sub_le : |r.hidden - A.vol| ≤ r.hideCost A := by
  rw [abs_sub_le_iff]
  constructor
  · exact (sub_le_sub r.hidden_le_vol_diff le_rfl).trans
      ((Body.sub_le_drift ..).trans (drift_le_hideCost ..))
  · rw [hideCost_eq]; exact le_add_of_nonneg_left (by have := Body.drift_nonneg r.diff A; positivity)

/-- Incidence bound by counting the ambient space for cell differences. -/
theorem traffic_le : r.traffic s ≤ (r.diff + s.diff).vol - s.hidden := by
  rw [traffic_le_iff_reach, sub_add_cancel]
  intro x
  refine logSize_le_of_injOn (fun z => x - z) ?_ (by intro a _ b _; simp)
  rintro z ⟨y, h₁, h₂⟩
  exact ⟨_, r.sub_mem_diff h₁, _, s.sub_mem_diff h₂, sub_add_sub_cancel ..⟩

theorem toll_le : r.toll s ≤ r.hideCost A + s.hideCost A := by
  rw [toll]
  refine (add_le_add (traffic_le ..) (traffic_le ..)).trans ?_
  rw [hideCost, hideCost, Body.drift, Body.drift, add_comm s.diff A, add_comm s.diff r.diff]
  linarith only [Body.ruzsa r.diff A s.diff]

theorem hidden_coset : (coset H).hidden = (Body.subgroup H).vol := by
  rw [← logSize_cell _ 0, logSize, coset_cell_ncard, Body.vol_eq]; rfl

theorem hideCost_coset : (coset H).hideCost A = (Body.subgroup H).gap A := by
  rw [hideCost, diff_coset, hidden_coset, Body.gap, add_comm (Body.subgroup H)]
  rfl

@[simp] theorem hideCost_coset_self : (coset H).hideCost (Body.subgroup H) = 0 := by
  simp [hideCost, hidden_coset, Body.drift]

theorem hideCost_prod [Finite V] (s : Reading V) (B : Body V) :
    (r.prod s).hideCost (A.prod B) = r.hideCost A + s.hideCost B := by
  rw [hideCost, diff_prod, hidden_prod, Body.drift_prod, Body.prod_add_prod, Body.vol_prod,
    hideCost, hideCost]
  ring

end Reading

instance {Ω : Type} [Finite Ω] : Finite (Partn Ω) :=
  Finite.of_injective Partn.same (fun _ _ h => Partn.ext (by rw [h]; intros; rfl))

instance {Ω : Type} [Finite Ω] : Finite (Reading Ω) :=
  Finite.of_injective Reading.part (fun _ _ => Reading.ext)

namespace Body
variable [Finite W]

theorem hideCost_read_le (A : Body W) (r : Reading W) :
    A.read.hideCost A ≤ r.hideCost A :=
  Classical.epsilon_spec (Finite.exists_min (fun r : Reading W => r.hideCost A)) r

@[simp] theorem read_subgroup (H : AddSubgroup W) :
    (subgroup H).read = Reading.coset H := by
  rw [← Reading.toll_eq_zero]
  refine le_antisymm ((Reading.toll_le _ _ (subgroup H)).trans ?_) (Reading.toll_nonneg ..)
  simpa using hideCost_read_le (subgroup H) (Reading.coset H)

@[simp] theorem read_zero : (0 : Body W).read = ⊤ := by
  rw [← subgroup_bot, read_subgroup, Reading.coset_bot]
@[simp] theorem read_top : (⊤ : Body W).read = ⊥ := by
  rw [← subgroup_top, read_subgroup, Reading.coset_top]

end Body

theorem one_le_packConst (n : ℕ) : 1 ≤ packConst n := by
  unfold packConst
  exact one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem packConst_pos (n : ℕ) : 0 < packConst n := zero_lt_one.trans_le (one_le_packConst n)

theorem packConst_mono : Monotone packConst := by intro m n h; unfold packConst; gcongr

variable [Finite W]

/-- Two-body version, with `vis` indicating visible digits (opposite of `hid`). -/
theorem TwoChainPages.pair (hp : TwoChainPages) (A B : Body W)
    {D : ℝ} (hd : digitLoss W ≤ D) (ha : A.err ≤ D) (hb : B.err ≤ D) :
    ∃ (ι : Type) (_ : Fintype ι) (p : Page W ι) (vis : Body W → Set ι),
      Antitone vis ∧ vis 0 = Set.univ ∧ vis ⊤ = ∅ ∧
      (p.read (vis A)).hideCost A ≤ packConst 2 * D ∧
      (p.read (vis B)).hideCost B ≤ packConst 2 * D ∧
      (∀ H, A = Body.subgroup H → p.read (vis A) = Reading.coset H) := by
  have h : ∀ C ∈ ({A} : Set (Body W)) ∪ {B}, C.err ≤ D := by simp [ha, hb]
  obtain ⟨ι, inst, p, u, hm, h0, ht, hc, he⟩ := hp (by simp) (by simp) hd h
  simp only [Set.ncard_singleton] at hc
  refine ⟨ι, inst, p, fun C => (u C)ᶜ, fun _ _ h => compl_le_compl (hm h), by simp [h0],
    by simp [ht], hc A (by simp), hc B (by simp), ?_⟩
  rintro H rfl; exact he H rfl

theorem TwoChainPages.hideCost_read' (hp : TwoChainPages) (A : Body W)
    {D : ℝ} (hd : digitLoss W ≤ D) (ha : A.err ≤ D) :
    A.read.hideCost A ≤ packConst 2 * D := by
  obtain ⟨_, _, _, _, _, _, _, hc, _⟩ := hp.pair A A hd ha ha
  exact (A.hideCost_read_le _).trans hc

theorem TwoChainPages.hideCost_read (hp : TwoChainPages) (A : Body W) :
    A.read.hideCost A ≤ packConst 2 * (digitLoss W + A.err) :=
  hp.hideCost_read' A (le_add_of_nonneg_right A.err_nonneg)
    (le_add_of_nonneg_left (zero_le_one.trans (one_le_digitLoss _)))

theorem Book.Sparse.dist_sq_hide {X : Type*} [Dist X] [Zero X] {B : Book W X} (h : B.Sparse)
    (r s : Reading W) (A : Body W) :
    dist (B r.point) (B s.point) ^ 2 ≤
      200 * B.rate * (1 + (r.hideCost A + s.hideCost A)) := by
  refine (h r s).trans ?_
  have := B.rate_nonneg
  gcongr
  exact Reading.toll_le ..

end OAI.NumberTheory.Langlands
