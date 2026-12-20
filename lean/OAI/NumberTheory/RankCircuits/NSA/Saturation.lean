/- Changed for OAI.NumberTheory.EllipticRank: bounded-history NSA model. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
import Mathlib.Data.Fintype.Lattice
public import OAI.NumberTheory.RankCircuits.NSA.Algebra
public import OAI.NumberTheory.RankCircuits.NSA.Legal

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

/-!
# Countable saturation
-/

open ShelfModel GermKit in
theorem extend_fixed {α : Type u} (x : ℕ → Hy α) :
    ∃ f : ℕˢ ⟶ᵢ fixed α, ∀ n, f (std n) = x n := by
  obtain ⟨j,hj⟩ := Stage.sequence_bound (fun n => support (germEquiv _ (x n)))
  choose a ha using (fun n => support_le (hj n))
  have h : Rep j (ℕˢ ⟶ᵢ fixed α) (fun _ => ℕ → α) := by transfer_rep
  obtain ⟨f,hf⟩ := h.exists_represented (fun i n => a n i)
  refine ⟨f, fun n => ?_⟩
  refine Rep.unique ?_ (rep_hy.mpr (ha n).symm)
  transfer_rep

theorem extend_seq {I : Obj.{u}} (x : ℕ → I) :
    ∃ f : ℕˢ ⟶ᵢ I, ∀ n, f (std n) = x n := by
  obtain ⟨g,hg⟩ := extend_fixed fun n => ibox (x n)
  obtain ⟨f,h⟩ : ∃ f : ℕˢ ⟶ᵢ I, ∀ n a, g n = ibox a → f n = a := by
    have h := x 0
    revert h
    standardize
    classical
    intro h
    exact ⟨fun n => if e : (g n).type = I then cast e (g n).val else h,by
      intro n a e
      dsimp only
      rw [e, dite_eq_left rfl]; rfl⟩
  exact ⟨f,fun n => h _ _ (hg n)⟩


theorem idx_large (n : ℕ) : std n ≤ idx := by
  have h : (std n ≤ idx) ↔ atIndex (n ≤ ·) idx := by standardize; rfl
  exact h.mpr ((atIndex_idx _).mpr (ShelfModel.idx_ge (fun _ => n)))

theorem horizonN_gt (n : ℕ) : std n < horizonN := by
  have h : idx ≤ horizonN := by unfold horizonN; standardize; exact le_max_left ..
  exact ((show std n < std (n+1) by standardize; omega).trans_le (idx_large (n+1))).trans_le h

instance : Testable (HFin horizonN) :=
  ⟨inferInstance,1,by rw [hcard_hFin]; standardize; simp⟩

private theorem idx_std (n : ℕ) : ∃ i : HFin horizonN, hval i = std n := by
  have h := horizonN_gt n
  standardize with h
  exact ⟨⟨n,h⟩,rfl⟩

theorem overspill {p : ℕˢ → Prop} (hp : Legal p) (h : ∀ n, p (std n)) :
    ∃ k, p k ∧ ∀ n, std n ≤ k := by
  obtain ⟨P,e⟩ := (show Legal (fun i : HFin horizonN => p (hval i)) by legal).predicate
  have b n : ∃ i, i ∈ P ∧ hval i = std n := by
    obtain ⟨i,a⟩ := idx_std n
    exact ⟨i,(e _).mp (show p (hval i) from a.symm ▸ h n),a⟩
  obtain ⟨i,hi,m⟩ : ∃ i, i ∈ P ∧ ∀ j, j ∈ P → hval j ≤ hval i := by
    obtain ⟨k,hk,_⟩ := b 0
    standardize with hk
    have : Nonempty (Subtype P) := ⟨k,hk⟩
    obtain ⟨i,h⟩ := Finite.exists_max (fun i : Subtype P => i.val.val)
    exact ⟨i,i.property,fun j hj => h ⟨j,hj⟩⟩
  refine ⟨hval i,(e _).mpr hi, fun n => ?_⟩
  obtain ⟨j,hj,a⟩ := b n
  exact a ▸ m j hj

theorem initial_std {n : ℕ} {k : ℕˢ} (h : k ≤ std n) :
    ∃ m ≤ n, k = std m := by
  induction n with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    standardize with h; exact Nat.eq_zero_of_le_zero h
  | succ n ih =>
    rcases h.lt_or_eq with h|h
    · obtain ⟨m,hm,e⟩ := ih (by standardize with h; omega)
      exact ⟨m,by omega,e⟩
    · exact ⟨_,le_rfl,h⟩


theorem saturation_ipred {I : Obj} (P : ℕ → IPred I)
    (h : ∀ n, ∃ x, ∀ m ≤ n, x ∈ P m) :
    ∃ x, ∀ m, x ∈ P m := by
  obtain ⟨p,e⟩ := extend_seq P
  let q (n : ℕˢ) : Prop := ∃ x, ∀ m ≤ n, x ∈ p m
  have hq : Legal q := by
    have : q = (fun n : ℕˢ => ★(∃ x, ∀ m ≤ n, p m x)) := by
      funext n; apply propext; standardize; rfl
    rw [this]
    legal
  have h₁ (n) : q (std n) := by
    obtain ⟨x,hx⟩ := h n
    refine ⟨x,fun m hm => ?_⟩
    obtain ⟨m,hm',rfl⟩ := initial_std hm
    rw [e]; exact hx _ hm'
  obtain ⟨k,⟨x,hx⟩,hk⟩ := overspill hq h₁
  exact ⟨x,fun m => e m ▸ hx _ (hk m)⟩

private theorem sat_small {I : Obj} [Testable I]
    (P : ℕ → I → Prop) (hp : ∀ n, Legal (P n))
    (h : ∀ n, ∃ x, ∀ m ≤ n, P m x) :
    ∃ x, ∀ m, P m x := by
  simpa only [mem_ppred (hp _)] using saturation_ipred (fun m => ppred (P m))
    (by simpa only [mem_ppred (hp _)])


theorem saturation {I : Obj}
    (P : ℕ → I → Prop) (hp : ∀ n, Legal (P n))
    (h : ∀ n, ∃ x, ∀ m ≤ n, P m x) :
    ∃ x, ∀ m, P m x := by
  choose a ha using h
  obtain ⟨f,hf⟩ := extend_seq a
  obtain ⟨i,hi⟩ := sat_small (fun n (i : HFin horizonN) => P n (f (hval i)))
    (fun n => by legal) (fun n => by
      obtain ⟨i,e⟩ := idx_std n
      exact ⟨i,fun m hm => by rw [e,hf]; exact ha n m hm⟩)
  exact ⟨_,hi⟩

end OAI.NumberTheory.RankCircuits.NSA
