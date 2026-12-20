module

public import OAI.NumberTheory.RankCircuits.XL.Iw.Ladder
public import OAI.NumberTheory.RankCircuits.XL.Iw.Sail
public import OAI.NumberTheory.RankCircuits.XL.Iw.Box
public import OAI.NumberTheory.RankCircuits.XL.Iw.Tilt

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)
open Auto

variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : ι → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}
  {W : Kq p →* End ℤ_[p] H} {J : ι → End ℤ_[p] H}

variable {u : List ι}

def tack (u : List ι) : List (Fin 3 ⊕ ι) :=
  .inl 0 :: .inl 1 :: .inl 2 :: u.map .inr

lemma tack_nodup (hu : u.Nodup) : (tack u).Nodup := by
  have : (u.map (Sum.inr : ι → Fin 3 ⊕ ι)).Nodup := hu.map (fun _ _ h => Sum.inr.inj h)
  simp [tack, this]

lemma mem_tack (hu : ∀ i, i ∈ u) (i) : i ∈ tack u := by
  cases i with
  | inl i => fin_cases i <;> simp [tack]
  | inr i => simp [tack, hu]

variable [Fintype ι]

lemma stretch_corner (p : Primes) (nd : u.Nodup) (hu : ∀ i, i ∈ u) (n) :
    (stretch u (p.val ^ n - 1) : Multiset (Option ι)) = corner p ι n := by
  classical
  let : BEq (Option ι) := instBEqOfDecidableEq
  apply Multiset.ext'
  intro i
  rw [corner, count_pack, Multiset.coe_count, stretch_count,
    (nd.map (fun _ _ h => Option.some.inj h)).count]
  cases i <;> simp [hu]

variable [DecidableEq ι]

lemma wash_norm (nd : u.Nodup) (hu : ∀ i, i ∈ u) :
    wash (gust W J) n (tack u) = orderedNorm W J (p.val ^ n) u := by
  rw [wash, prod_sum_ordered _ _ (tack_nodup nd) (mem_tack hu), orderedNorm]
  apply Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _)
  intro a
  simp [tack, genpow, jprod, piece_add_one, Function.comp_def, mul_assoc]

lemma Sail.loft (sa : Sail W J n M) (hp : 3 ≤ p.val) (s : Spin W) (h : Diamonds W J)
    (holds : Holds (gust W J) M) :
    Loft (gust W J) n M where
  grade := h.grade s hp
  cadence := h.cadence s hp
  holds := holds
  reach x xm hx := by
    obtain ⟨xw, xj⟩ := gust_one.mp hx
    obtain ⟨xp, xb⟩ := (s.one hp).mp xw
    obtain ⟨v, vm, vp, vb, vj, u, nd, hu, e⟩ := sa x xm xp xb xj
    have hy : p.val ^ n • v ∈ shelf (gust W J) n M n :=
      mem_shelf.mpr ⟨v, ⟨vm, vp, period_gust.mpr ⟨(s.period hp).mpr vb, vj⟩⟩, rfl⟩
    refine ⟨_, hy, _, stretch_corner p (tack_nodup nd) (mem_tack hu) n, ?_⟩
    rw [← wash_stretch (shelf_top hy), wash_norm nd hu, map_nsmul, e]

end OAI.NumberTheory.RankCircuits.XL.Iw
