module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Tip
import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

variable {σ : G p →* F p}

lemma tip_ker_detect (hs : σ = 1 ∨ σ (tau p) ≠ 1)
    {x} (hx : Tip σ x) (h : ∀ g, σ g = 1 → x g = 0) : x = 0 := by
  rcases hs with rfl | ht
  · exact funext fun g => h g rfl
  have same {g j} (he : σ g = σ j) : x g = x j := by
    have e := hx.law g (g⁻¹*j)
    rw [mul_inv_cancel_left,h (g⁻¹*j) (by rw [map_mul,← he,← map_mul,inv_mul_cancel,map_one]),
      mul_zero,add_zero] at e
    exact e.symm
  funext g
  have e := same (g := tau p * g) (j := g * tau p) (by rw [map_mul,map_mul,mul_comm])
  rw [hx.law,hx.law,hx.pinned ht,zero_add,mul_zero,add_zero] at e
  exact (mul_eq_zero.mp (show (σ (tau p)-1)*x g = 0 by rw [sub_mul,e,one_mul,sub_self])).resolve_left
    (sub_ne_zero.mpr ht)

lemma surj_hit [Finite (tips σ)] (hs : σ = 1 ∨ σ (tau p) ≠ 1) : Surjective (hitTip σ) := by
  let S : Submodule (F p) (Module.Dual (F p) (tips σ)) :=
    { carrier := {f | ∃ g, σ g = 1 ∧ hitTip σ g = f}
      zero_mem' := ⟨1,map_one σ,LinearMap.ext fun x => (isTip x).one⟩
      add_mem' := by
        rintro _ _ ⟨g,hg,rfl⟩ ⟨j,hj,rfl⟩
        refine ⟨g*j,by rw [map_mul,hg,hj,one_mul],LinearMap.ext fun x => ?_⟩
        exact ((isTip x).law g j).trans (by rw [hg,one_mul]; rfl)
      smul_mem' := by
        rintro a _ ⟨g,hg,rfl⟩
        refine ⟨g ^ a.val,by rw [map_pow,hg,one_pow],LinearMap.ext fun x => ?_⟩
        exact ((isTip x).pow hg _).trans (by rw [ZMod.natCast_zmod_val]; rfl) }
  have hz : S.dualCoannihilator = ⊥ := eq_bot_iff.mpr fun x hx =>
    (Submodule.mem_bot _).mpr (Subtype.ext (tip_ker_detect hs (isTip x)
      (fun g hg => (Submodule.mem_dualCoannihilator _).mp hx _ ⟨g,hg,rfl⟩)))
  have top : S = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := S),hz,Submodule.dualAnnihilator_bot]
  intro f
  obtain ⟨g,_,h⟩ : f ∈ S := by rw [top]; trivial
  exact ⟨g,h⟩

lemma probes_of_inverse (thin : Thin p 2 (tips σ))
    (x : Idx → tips σ) (q : Idx → G p)
    (hx : ∀ i j, (x i).val (q j) = if i = j then 1 else 0) : Probes σ q := by
  let f (u : tips σ) (j : Idx) := hitTip σ (q j) u
  have onto : Surjective f := by
    intro v
    refine ⟨∑ i, v i • x i, funext fun j => ?_⟩
    have eq (i) : hitTip σ (q j) (x i) = _ := hx i j
    simp only [f,map_sum,map_smul,eq,smul_eq_mul,mul_ite,mul_zero,mul_one]
    exact Fintype.sum_ite_eq' j v
  have := thin.1
  have card : Nat.card (tips σ) = Nat.card (Idx → F p) := le_antisymm
    (by rw [Nat.card_fun,Nat.card_fin,Thin.card_p]; exact thin.2)
    (Nat.card_le_card_of_surjective f onto)
  cases nonempty_fintype (tips σ)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at card
  have bij := (Fintype.bijective_iff_surjective_and_card f).mpr ⟨onto,card⟩
  intro u hu h
  exact congrArg Subtype.val (show (⟨u,hu⟩ : tips σ) = 0 from bij.1 (funext h))

end OAI.NumberTheory.RankCircuits.XL.Pit
