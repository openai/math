/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.Code
public import OAI.NumberTheory.RankCircuits.Dynamo.Maximum

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {I J K : Obj.{0}} {g : Scale}

theorem max_code {I : Obj} (f : I → g.R) (l : Legal f) (c : Code f) (ne : Nonempty I) :
    ∃ i, ∀ j, f j ≤ f i := by
  obtain ⟨P,u,r,e⟩ := (CodeRel.kernel c).factor
  obtain ⟨p,h⟩ := residue_max (fun p => f (u p)) (by legal) ⟨r ne.some⟩
  refine ⟨_,fun i => le_trans (e i).symm.le (h (r i))⟩

open Classical

theorem surplus (P : I → Prop) (f a : I → g.R)
    (lp : Legal P) (lf : Legal f) (la : Legal a)
    (code : Code (fun i : I => if P i then f i - a i else 0))
    (step : ∀ M : g.R, 0 < M → (∀ i, P i → f i ≤ a i + M) →
      ∀ i, P i → f i < a i + M) :
    ∀ i, P i → f i ≤ a i := by
  classical
  intro i h
  let e j := if P j then f j - a j else 0
  obtain ⟨x,k⟩ := max_code e (by unfold e; legal) code ⟨i⟩
  by_contra! bad
  have b j (p : P j) : f j ≤ a j + e x := by
    have : e j = f j - a j := ite_eq_left p
    cash -zeta [k j]
  have p : 0 < e x := by cash -zeta [b i h]
  unfold e at p
  split at p
  case isFalse => exact lt_irrefl _ p
  rename_i q
  have : e x = f x - a x := ite_eq_left q
  cash -zeta [step (e x) (by cash -zeta) b x q]

theorem surplus2 (P : I → J → Prop) (f a : I → J → g.R)
    (lp : Legal P) (lf : Legal f) (la : Legal a)
    (code : Code (fun i : I ×ᵢ J => if P (ifst i) (isnd i) then f (ifst i) (isnd i) - a (ifst i) (isnd i) else 0))
    (step : ∀ M : g.R, 0 < M → (∀ i j, P i j → f i j ≤ a i j + M) →
      ∀ i j, P i j → f i j < a i j + M) :
    ∀ i j, P i j → f i j ≤ a i j := by
  intro i j
  suffices ∀ x : I ×ᵢ J, P (ifst x) (isnd x) →
      f (ifst x) (isnd x) ≤ a (ifst x) (isnd x) from by simpa using this (ipair i j)
  refine surplus _ _ _ (by legal) (by legal) (by legal) code ?_
  intro M h b x
  exact step M h (fun i j => by simpa using b (ipair i j)) _ _

theorem surplus3 (P : K → I → J → Prop) (f a : K → I → J → g.R)
    (lp : Legal P) (lf : Legal f) (la : Legal a)
    (code : Code (fun i : K ×ᵢ I ×ᵢ J => if P (ifst i) (ifst (isnd i)) (isnd (isnd i)) then f (ifst i) (ifst (isnd i)) (isnd (isnd i)) - a (ifst i) (ifst (isnd i)) (isnd (isnd i)) else 0))
    (step : ∀ M : g.R, 0 < M → (∀ k i j, P k i j → f k i j ≤ a k i j + M) →
      ∀ k i j, P k i j → f k i j < a k i j + M) :
    ∀ k i j, P k i j → f k i j ≤ a k i j := by
  intro k i j
  suffices ∀ k, ∀ x : I ×ᵢ J, P k (ifst x) (isnd x) →
      f k (ifst x) (isnd x) ≤ a k (ifst x) (isnd x) from by simpa using this k (ipair i j)
  refine surplus2 _ _ _ (by legal) (by legal) (by legal) code ?_
  intro M h b k x
  exact step M h (fun k i j => by simpa using b k (ipair i j)) _ _ _

end OAI.NumberTheory.RankCircuits.Dynamo

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Classical
variable {I : Obj}
theorem codeMask (P : I → Prop) {α : Type*} (f : I → α) (a : α)
    (h : CodeRel (fun i j => P i → P j → f i = f j))
    (c : Code P) :
    Code (fun i => if P i then f i else a) := by
  code_via [h,c]
  intro i j w e
  by_cases q : P i
  · exact (ite_eq_left q).trans ((w q (e.mp q)).trans (ite_eq_left (e.mp q)).symm)
  rw [ite_eq_right q,ite_eq_right (e ▸ q)]

open Igneous in
theorem encodeNat (f : I → ℕˢ) (n : ℕˢ) (m : topS.Mod (↑n))
    (hf : IsInternal f := by is_internal) :
    CodeRel (fun i j => f i ≤ n → f j ≤ n → f i = f j) := by
  obtain ⟨f,rfl⟩ := hf
  obtain ⟨c,h⟩ : ∃ c : I ⟶ᵢ HFin (n+1), ∀ i j, c i = c j →
      (f i ≤ n → f j ≤ n → f i = f j) := by
    standardize
    refine ⟨fun i => ⟨min (f i) n,by omega⟩, fun i j e _ _ => ?_⟩
    have : min (f i) n = min (f j) n := congrArg Fin.val e
    omega
  have := Scale.small_hFin (show topS.Mod (↑(n+1)) by push_cast; trop)
  exact ⟨_,FitsCode.of_top _,c,h⟩
