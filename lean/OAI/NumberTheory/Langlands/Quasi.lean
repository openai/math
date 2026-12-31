module

public import OAI.NumberTheory.Langlands.Hide
import Mathlib.Tactic.Abel

/-!
# Quasi-additive changes of coordinates

A bijection of finite abelian groups with low `quasiLoss` transports bodies and hiding
with controlled loss.
-/

@[expose] public section
noncomputable section
open scoped Pointwise
namespace OAI.NumberTheory.Langlands

open Combinatorics.Langlands

variable {W V Z : Type} [AddCommGroup W] [AddCommGroup V] [AddCommGroup Z]

def quasiErrors (f : W → V) : Set V := {e | ∃ x y, f (x+y) - f x - f y = e}

theorem quasiLoss_eq (f : W → V) : quasiLoss f = logSize (quasiErrors f) := rfl

theorem quasiLoss_nonneg (f : W → V) : 0 ≤ quasiLoss f := logSize_nonneg _

/-- Two sets are related by shifts from a small list. -/
def ShiftNear (s t : Set W) (d : ℝ) : Prop :=
  ∃ E : Set W, logSize E ≤ d ∧ s ⊆ t + E ∧ t ⊆ s + -E

namespace ShiftNear

variable {s t u : Set W} {d c : ℝ}

theorem refl (s : Set W) : ShiftNear s s 0 :=
  ⟨{0}, by simp, by simp, by simp⟩

theorem symm (h : ShiftNear s t d) : ShiftNear t s d := by
  obtain ⟨E, hd, h₁, h₂⟩ := h
  exact ⟨-E, by simpa, h₂, by simpa⟩

theorem mono (h : ShiftNear s t d) (hd : d ≤ c) : ShiftNear s t c := by
  obtain ⟨E, he, hh⟩ := h; exact ⟨E, he.trans hd, hh⟩

theorem via (E : Set W) (hd : logSize E ≤ d)
    (h₁ : ∀ x ∈ s, ∃ y ∈ t, x - y ∈ E)
    (h₂ : ∀ y ∈ t, ∃ x ∈ s, x - y ∈ E) : ShiftNear s t d := by
  refine ⟨E, hd, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, h⟩ := h₁ x hx
    exact ⟨y, hy, _, h, by simp⟩
  · intro y hy
    obtain ⟨x, hx, h⟩ := h₂ y hy
    exact ⟨x, hx, y-x, by simpa, by simp⟩

variable [Finite W]

theorem trans (h : ShiftNear s t d) (k : ShiftNear t u c) : ShiftNear s u (d+c) := by
  obtain ⟨E, he, h₁, h₂⟩ := h
  obtain ⟨F, hf, k₁, k₂⟩ := k
  refine ⟨E+F, (logSize_add_le ..).trans (add_le_add he hf), ?_, ?_⟩
  · rw [add_comm E F, ← add_assoc]; exact h₁.trans (Set.add_subset_add k₁ .rfl)
  · rw [neg_add, ← add_assoc]; exact k₂.trans (Set.add_subset_add h₂ .rfl)

theorem add {v : Set W} (h : ShiftNear s t d) (k : ShiftNear u v c) :
    ShiftNear (s+u) (t+v) (d+c) := by
  obtain ⟨E, he, h₁, h₂⟩ := h
  obtain ⟨F, hf, k₁, k₂⟩ := k
  refine ⟨E+F, (logSize_add_le ..).trans (add_le_add he hf), ?_, ?_⟩
  · rw [add_add_add_comm]; exact Set.add_subset_add h₁ k₁
  · rw [neg_add, add_add_add_comm]; exact Set.add_subset_add h₂ k₂

theorem size_le (h : ShiftNear s t d) : logSize s ≤ logSize t + d := by
  obtain ⟨E, he, h₁, _⟩ := h
  exact (logSize_mono h₁).trans ((logSize_add_le ..).trans (add_le_add le_rfl he))

theorem abs_size_sub_le (h : ShiftNear s t d) : |logSize s - logSize t| ≤ d := by
  rw [abs_le]; constructor <;> linarith only [h.size_le, h.symm.size_le]

theorem abs_vol_sub_le {A B : Body W} (h : ShiftNear (A : Set W) (B : Set W) d) :
    |A.vol - B.vol| ≤ d := h.abs_size_sub_le

end ShiftNear

theorem shiftNear_image_add (f : W → V) (s t : Set W) :
    ShiftNear (f '' (s+t)) (f '' s + f '' t) (quasiLoss f) := by
  refine ShiftNear.via (quasiErrors f) le_rfl ?_ ?_
  · rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨f x + f y, Set.add_mem_add ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩, x, y, by rw [sub_add_eq_sub_sub]⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, Set.add_mem_add hx hy, rfl⟩, x, y, by rw [sub_add_eq_sub_sub]⟩

theorem Body.shiftNear_push (A : Body W) (f : W → V) :
    ShiftNear ((A.push f : Body V) : Set V) (f '' (A : Set W)) (quasiLoss f + 2) := by
  let E := quasiErrors f + {-f 0}
  have he : logSize E = quasiLoss f := by unfold E; rw [logSize_add_singleton]; rfl
  refine ShiftNear.via ((E ∪ {-f 0}) ∪ {0}) ?_ ?_ ?_
  · have aux (s : Set V) (x : V) : logSize (s ∪ {x}) ≤ 1 + logSize s := by
      refine (logSize_union_le ..).trans (add_le_add ?_ (max_le le_rfl ?_))
      · linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
      · rw [logSize_singleton]; exact logSize_nonneg _
    linarith only [aux (E ∪ {-f 0}) 0, aux E (-f 0), he]
  · rintro x (rfl|hx|⟨a, ha, h⟩)
    · exact ⟨f 0, ⟨_, A.zero_mem, rfl⟩, .inl (.inr (by simp))⟩
    · exact ⟨x, hx, .inr (by simp)⟩
    · refine ⟨f (-a), ⟨_, A.neg_mem ha, rfl⟩, .inl (.inl ?_)⟩
      refine ⟨_, ⟨a, -a, rfl⟩, -f 0, rfl, ?_⟩
      rw [h, add_neg_cancel]; change f 0 - -x - f (-a) + -f 0 = _; abel
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, Body.mem_push f hx, .inr (by simp)⟩

theorem Reading.shiftNear_diff (r : Reading W) (e : W ≃ V) :
    ShiftNear ((r.comap e.symm).diff : Set V) (e '' (r.diff : Set W)) (quasiLoss e) := by
  have aux (x y : W) : e x - e y - e (x-y) ∈ quasiErrors e :=
    ⟨y, x-y, by simp⟩
  refine ShiftNear.via (quasiErrors e) le_rfl ?_ ?_
  · rintro _ ⟨x, y, h, rfl⟩
    refine ⟨_, ⟨_, r.sub_mem_diff (show r.part.same (e.symm x) (e.symm y) from h), rfl⟩, ?_⟩
    simpa using aux (e.symm x) (e.symm y)
  · rintro _ ⟨_, ⟨x, y, h, rfl⟩, rfl⟩
    exact ⟨_, ⟨e x, e y, by simpa, rfl⟩, aux x y⟩

omit [AddCommGroup W] in
theorem ShiftNear.abs_size_image_sub_le [Finite V]
    {f : W → V} (hf : Function.Injective f) {s : Set V} {t : Set W} {d}
    (h : ShiftNear s (f '' t) d) : |logSize s - logSize t| ≤ d := by
  simpa only [logSize_image hf.injOn] using h.abs_size_sub_le

variable [Finite V]

theorem Body.abs_vol_push_sub_le (A : Body W) {f : W → V} (hf : Function.Injective f) :
    |(A.push f).vol - A.vol| ≤ quasiLoss f + 2 :=
  ShiftNear.abs_size_image_sub_le hf (A.shiftNear_push f)

theorem Body.abs_drift_push_sub_le (A B : Body W) {f : W → V} (hf : Function.Injective f) :
    |(A.push f).drift (B.push f) - A.drift B| ≤ 6 * (1 + quasiLoss f) := by
  have h₁ := (A.shiftNear_push f).add (B.shiftNear_push f)
  have h₂ := h₁.trans (shiftNear_image_add ..).symm
  rw [drift, drift, sub_sub_sub_comm]
  refine (abs_sub ..).trans ((add_le_add (ShiftNear.abs_size_image_sub_le hf h₂)
    (B.abs_vol_push_sub_le hf)).trans ?_)
  linarith only [quasiLoss_nonneg f]

theorem Reading.abs_hideCost_comap_sub_le [Finite W] (r : Reading W) (A : Body W) (e : W ≃ V) :
    |(r.comap e.symm).hideCost (A.push e) - r.hideCost A| ≤ 7 * (1 + quasiLoss e) := by
  have h₁ := (r.shiftNear_diff e).add (A.shiftNear_push e)
  have h₂ := h₁.trans (shiftNear_image_add ..).symm
  have h₃ : |((r.comap e.symm).diff + A.push e).vol - (r.diff + A).vol| ≤ _ :=
    ShiftNear.abs_size_image_sub_le e.injective h₂
  simp only [Reading.hideCost, Body.drift, Reading.hidden_comap]
  have h₄ := A.abs_vol_push_sub_le e.injective
  rw [abs_le] at h₃ h₄ ⊢
  constructor <;> linarith only [h₃, h₄]

omit [Finite V] in
theorem Reading.diff_comap_addEquiv (r : Reading W) (e : W ≃+ V) :
    (r.comap e.toEquiv.symm).diff = r.diff.push e := by
  apply SetLike.coe_injective
  rw [Body.coe_push]
  ext
  constructor
  · rintro ⟨x, y, h, rfl⟩
    exact ⟨e.symm x - e.symm y, r.sub_mem_diff h, by simp⟩
  · rintro ⟨_, ⟨x, y, h, rfl⟩, rfl⟩
    exact ⟨e x, e y, by simpa, (map_sub ..).symm⟩

theorem Reading.hideCost_comap_addEquiv [Finite W] (r : Reading W) (A : Body W) (e : W ≃+ V) :
    (r.comap e.toEquiv.symm).hideCost (A.push e) = r.hideCost A := by
  rw [hideCost, diff_comap_addEquiv, Body.drift_push _ _ e.injective,
    ← Body.add_push, Body.vol_push _ e.injective, hidden_comap]; rfl

theorem quasiLoss_symm_le (e : W ≃ V) :
    quasiLoss e.symm ≤ 2 * quasiLoss e := by
  change logSize (quasiErrors e.symm) ≤ 2 * logSize (quasiErrors e)
  rw [two_mul, ← logSize_image e.injective.injOn]
  refine le_trans (b := logSize (-(quasiErrors e + quasiErrors e))) (logSize_mono ?_) ?_
  · rintro _ ⟨_, ⟨x, y, rfl⟩, rfl⟩
    rw [Set.mem_neg]
    let a := e.symm x
    let b := e.symm y
    let c := e.symm (x+y)
    have ha : e a = x := by simp [a]
    have hb : e b = y := by simp [b]
    have hc : e c = x+y := by simp [c]
    refine ⟨_, ⟨a, b, rfl⟩, _, ⟨a+b, c-a-b, rfl⟩, ?_⟩
    rw [ha, hb, show a+b+(c-a-b)=c by abel, hc]
    change e (a+b) - x - y + (x+y - e (a+b) - e (c-a-b)) = -e (c-a-b)
    abel
  · rw [logSize_neg]; exact logSize_add_le ..

theorem quasiLoss_comp_le [Finite Z] (f : W → V) (g : V → Z) :
    quasiLoss (g ∘ f) ≤ quasiLoss f + 2 * quasiLoss g := by
  have hsub : quasiErrors (g ∘ f) ⊆ g '' quasiErrors f + (quasiErrors g + quasiErrors g) := by
    rintro _ ⟨x, y, rfl⟩
    refine ⟨_, ⟨_, ⟨x, y, rfl⟩, rfl⟩, _,
      ⟨_, ⟨f x, f y, rfl⟩, _, ⟨f x + f y, f (x+y)-f x-f y, rfl⟩, rfl⟩, ?_⟩
    simp only [Function.comp_apply, show f x + f y + (f (x+y)-f x-f y) = f (x+y) by abel]
    abel
  rw [two_mul]
  exact (logSize_mono hsub).trans ((logSize_add_le ..).trans
    (add_le_add (logSize_image_le ..) (logSize_add_le ..)))

theorem quasiLoss_additive {F : Type*} [FunLike F W V] [AddMonoidHomClass F W V] (f : F) :
    quasiLoss f = 0 := by
  refine le_antisymm ?_ (quasiLoss_nonneg _)
  have h : quasiErrors f ⊆ {0} := by rintro _ ⟨x, y, rfl⟩; simp
  exact (logSize_mono h).trans_eq (logSize_singleton _)

theorem quasiLoss_perturb_le (f g : W → V) :
    quasiLoss g ≤ quasiLoss f + 3 * logSize (Set.range (fun x => g x - f x)) := by
  let s := Set.range (fun x => g x - f x)
  have h : quasiErrors g ⊆ quasiErrors f + (s - s - s) := by
    rintro _ ⟨x, y, rfl⟩
    refine ⟨_, ⟨x, y, rfl⟩, _, ⟨_, ⟨_, ⟨x+y, rfl⟩, _, ⟨x, rfl⟩, rfl⟩, _, ⟨y, rfl⟩, rfl⟩, ?_⟩
    dsimp only
    abel
  refine (logSize_mono h).trans ((logSize_add_le ..).trans (add_le_add le_rfl ?_))
  change _ ≤ 3 * logSize s
  linarith only [logSize_sub_le (s-s) s, logSize_sub_le s s]

omit [Finite V] in
theorem quasiErrors_nonempty (f : W → V) : (quasiErrors f).Nonempty :=
  ⟨_, 0, 0, rfl⟩

theorem quasiLoss_prod {W' V' : Type} [AddCommGroup W'] [AddCommGroup V'] [Finite V']
    (f : W → V) (g : W' → V') :
    quasiLoss (Prod.map f g) = quasiLoss f + quasiLoss g := by
  have h : quasiErrors (Prod.map f g) = quasiErrors f ×ˢ quasiErrors g := by
    ext ⟨a, b⟩
    simp [quasiErrors]
  simp only [quasiLoss_eq]
  rw [h]; exact logSize_prod (quasiErrors_nonempty _) (quasiErrors_nonempty _)

theorem quasiLoss_pi {ι : Type} [Fintype ι] {W V : ι → Type}
    [∀ i, AddCommGroup (W i)] [∀ i, AddCommGroup (V i)] [∀ i, Finite (V i)]
    (f : ∀ i, W i → V i) :
    quasiLoss (fun x : ∀ i, W i => fun i => f i (x i)) = ∑ i, quasiLoss (f i) := by
  have h : quasiErrors (fun x : ∀ i, W i => fun i => f i (x i))
      = Set.univ.pi (fun i => quasiErrors (f i)) := by
    ext z
    constructor
    · rintro ⟨x, y, rfl⟩ i _
      exact ⟨x i, y i, rfl⟩
    · intro hz
      choose x y he using show ∀ i, ∃ a b, f i (a+b) - f i a - f i b = z i
        from fun i => hz i trivial
      exact ⟨x, y, funext he⟩
  simp only [quasiLoss_eq]
  rw [h]; exact logSize_pi _ (fun i => quasiErrors_nonempty _)

end OAI.NumberTheory.Langlands
