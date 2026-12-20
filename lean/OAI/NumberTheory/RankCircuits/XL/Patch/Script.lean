module
public import OAI.NumberTheory.RankCircuits.XL.Patch.Standard
import OAI.NumberTheory.RankCircuits.XL.North.Seal

/-! Spectral support calculus and a no-cycle lemma. -/

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.XL.Patch

open Nat (Primes)
open Module (End)
open Gal North Iw Auto

noncomputable section
variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
variable {a : Anchor p}
variable {wheel : Kq p →* End ℤ_[p] H} {tr : GQ → End ℤ_[p] H}
variable {M : Submodule ℤ_[p] H}

abbrev score (v : GQ → ℤ_[p]) : Script p →ₐ[ℤ_[p]] ℤ_[p] := FreeAlgebra.lift _ v
abbrev muted (a : Anchor p) (f : Script p) : Prop := ‖score (resTr a) f‖ < 1

variable {x : H} {v : GQ → ℤ_[p]}

theorem resTr_val (a : Anchor p) (g) : PadicInt.toZMod (resTr a g) = a.bar.tr g := by
  simp [resTr]

theorem ownTr_val {Z : Packet a} (h : Z.Solid) (g) :
    PadicInt.toZMod (ownTr Z g) = a.bar.tr g :=
  ink_reduces_iff.mp (by rw [ownTr, (h.tr g).eq]; exact Z.reduces_tr g)

theorem page_reduces (Z : Packet a) (f : Script p) :
    Reduces (page Z f) (PadicInt.toZMod (score (resTr a) f)) := by
  induction f using FreeAlgebra.induction with
  | grade0 => rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self_apply]; exact ink_reduces _
  | grade1 =>
    rw [page, FreeAlgebra.lift_ι_apply, score, FreeAlgebra.lift_ι_apply, resTr_val]
    exact Z.reduces_tr _
  | add _ _ h g => rw [map_add, map_add, map_add]; exact h.add g
  | mul _ _ h g => rw [map_mul, map_mul, map_mul]; exact h.mul g

theorem page_small_iff (Z : Packet a) (f : Script p) :
    ‖page Z f‖ < 1 ↔ muted a f := by
  rw [← reduces_zero, muted, ← padic_zero_iff]
  exact ⟨(page_reduces Z f).unique, fun h => h ▸ page_reduces Z f⟩

theorem Eigen.play_eq (h : Eigen tr v x) (f : Script p) :
    play tr f x = score v f • x := by
  induction f using FreeAlgebra.induction with
  | grade0 => simp
  | grade1 => simpa [play, score] using h _
  | add _ _ h g => rw [map_add, map_add, LinearMap.add_apply, h, g, add_smul]
  | mul _ _ h g => rw [map_mul, map_mul, End.mul_apply, g, map_smul, h, smul_smul, mul_comm]

theorem comm_play {δ : End ℤ_[p] H} (h : ∀ g, Commute δ (tr g)) (f : Script p) :
    Commute δ (play tr f) := by
  induction f using FreeAlgebra.induction with
  | grade0 => rw [AlgHom.commutes]; exact (Algebra.commutes ..).symm
  | grade1 => simpa [play] using h _
  | add _ _ h g => rw [map_add]; exact h.add_right g
  | mul _ _ h g => rw [map_mul]; exact h.mul_right g

theorem holds_play (h : Holds tr M) : Holds (⇑(play tr)) M := by
  intro f
  induction f using FreeAlgebra.induction with
  | grade0 => intro x hx; rw [AlgHom.commutes, Module.algebraMap_end_apply]; exact M.smul_mem _ hx
  | grade1 => rw [play, FreeAlgebra.lift_ι_apply]; exact h _
  | add _ _ h g => intro x hx; rw [map_add]; exact M.add_mem (h hx) (g hx)
  | mul _ _ h g => intro x hx; rw [map_mul]; exact h (g hx)

private theorem page_inv (Z : Packet a) {f : Script p} (hf : ‖page Z f‖ = 1) :
    ∃ g, page Z g * page Z f = 1 := by
  let ι := IsScalarTower.toAlgHom ℤ_[p] (OL p) (QL p)
  let S := (page Z).range.comap ι
  let y := OL.mk (page Z f) hf.le
  have hy : ι y = page Z f := OL.coe_mk ..
  have ys : y ∈ S := ⟨_, hy.symm⟩
  let : Algebra.IsIntegral S (OL p) := Algebra.IsIntegral.tower_top ℤ_[p]
  have hu : IsUnit (⟨y, ys⟩ : S) := by
    apply IsLocalHom.map_nonunit (S := OL p) (f := algebraMap S (OL p))
    change IsUnit y
    rw [OL.isUnit_iff, ← OL.norm_coe]
    exact hy.symm ▸ hf
  obtain ⟨u, he⟩ := hu
  let z : S := ↑u⁻¹
  obtain ⟨g, hg⟩ := z.property
  refine ⟨g, ?_⟩
  have hm : z * ⟨y, ys⟩ = 1 := he ▸ u.inv_mul
  change page Z g = ι z.val at hg
  rw [hg, ← hy, ← map_mul]
  exact (congrArg (fun w : S => ι w.val) hm).trans (map_one _)

namespace Supported
variable {s t : Finset (Packet a)}

theorem mono (h : Supported tr s x) (hs : s ⊆ t) : Supported tr t x :=
  fun f hf => h f fun _ hs' => hf _ (hs hs')

theorem rel (h : Supported tr s x) {f g : Script p} (hf : ∀ Z ∈ s, page Z f = page Z g) :
    play tr f x = play tr g x := by
  rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub]
  exact h _ (fun Z hz => by rw [map_sub, hf Z hz, sub_self])

/-- Zero out some spectral points in the witness sample. -/
theorem mask (h : Supported tr s x) (f : Script p)
    (hf : ∀ Z ∈ s, page Z f ≠ 0 → Z ∈ t) : Supported tr t (play tr f x) := by
  intro g hg
  rw [← End.mul_apply, ← map_mul]
  refine h _ fun Z hz => ?_
  rw [map_mul]
  by_cases h0 : page Z f = 0
  · rw [h0, mul_zero]
  · rw [hg _ (hf Z hz h0), zero_mul]

theorem eq_zero (h : Supported (a := a) tr ∅ x) : x = 0 := by
  simpa using h 1 (by simp)

/-- The residual maximal ideal scripts have no cycles on spectrally
supported classes. Only uses pointwise inverse interpolation away from
the maximal ideal, not simultaneous integral closure. -/
theorem no_cycle (h : Supported tr s x) {f : Script p} (hf : muted a f)
    (he : play tr f x = x) : x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact h.eq_zero
  | insert Z s _ ih =>
    apply ih
    have hz : Reduces (page Z (1-f)) 1 := by
      rw [map_sub, map_one]
      exact Reduces.one.of_near (by simpa using (page_small_iff Z f).mpr hf)
    obtain ⟨g, hg⟩ := page_inv Z (hz.norm_eq one_ne_zero)
    have mx : play tr (1 - g * (1-f)) x = x := by simp [he]
    rw [← mx]
    refine h.mask _ fun Y hy hne => ?_
    rcases Finset.mem_insert.mp hy with rfl | h
    · exact False.elim (hne (by rw [map_sub, map_one, map_mul, hg, sub_self]))
    · exact h

end Supported

/-- Bound nilpotence by a finite orbit container. -/
theorem Supported.kill {s : Finset (Packet a)} (h : Supported tr s x)
    (l : List (Script p)) (hl : ∀ f ∈ l, muted a f)
    (t : Set H) (fin : t.Finite) (ht : t.ncard ≤ l.length)
    (horb : ∀ f, play tr f x ∈ t) : play tr l.prod x = 0 := by
  have hx : x ∈ t := by simpa using horb 1
  induction l using List.reverseRecOn generalizing x t with
  | nil =>
    have : 0 < t.ncard := Set.ncard_pos fin |>.mpr ⟨_, hx⟩
    exact False.elim (this.not_ge ht)
  | append_singleton l f ih =>
    by_cases h0 : x = 0
    · simp [h0]
    have hf := hl f (by simp)
    have horb' (g) : play tr g (play tr f x) ∈ t \ {x} := by
      rw [← End.mul_apply, ← map_mul]
      refine ⟨horb _, fun he => h0 (h.no_cycle ?_ he)⟩
      rw [muted, map_mul, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans_lt hf
    rw [List.prod_append, List.prod_singleton, map_mul, End.mul_apply]
    have hs : (t \ {x}).ncard < t.ncard :=
      Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun g => (g hx).2 rfl⟩ fin
    simp only [List.length_append, List.length_singleton] at ht
    exact ih (h.mask f (fun _ hz _ => hz)) (fun _ hm => hl _ (by simp [hm]))
      _ fin.sdiff (by omega) horb' (by simpa using horb' 1)

variable {ι : Type} {D : ι → End ℤ_[p] H}

/-- Joint spectral nilpotence cost at most C per layer. -/
theorem play_kill {C : ℕ} (fin : Finite (M ⊓ chill D 1 : Submodule ℤ_[p] H))
    (num : Nat.card (M ⊓ chill D 1 : Submodule ℤ_[p] H) ≤ C)
    (hD : Holds D M) (ht : Holds tr M) (hc : ∀ i g, Commute (D i) (tr g))
    (hs : ∀ x ∈ M, ∃ s, Supported (a := a) tr s x)
    (d : ℕ) (hx : x ∈ M) (hk : Cool D d x)
    (l : List (Script p)) (len : C * d ≤ l.length) (hl : ∀ f ∈ l, muted a f) :
    play tr l.prod x = 0 := by
  induction d generalizing x l with
  | zero => rw [cool_zero_iff.mp hk, map_zero]
  | succ d ih =>
    rw [Nat.mul_succ] at len
    let y := play tr (l.drop C).prod x
    have hy : y ∈ M := holds_play ht _ hx
    have cold : Cool D 1 y := by
      refine cool_one_iff.mpr fun i => ?_
      dsimp only [y]
      rw [← End.mul_apply,
        ← (commute_letter (fun j => (comm_play (hc j) _).symm) i).eq, End.mul_apply]
      exact ih (hD.hit i hx) (hk.hit i) _ (by rw [List.length_drop]; omega)
        (fun _ h => hl _ (List.mem_of_mem_drop h))
    obtain ⟨s, hs⟩ := hs _ hy
    rw [← List.take_append_drop C l, List.prod_append, map_mul, End.mul_apply]
    refine hs.kill _ (fun _ h => hl _ (List.mem_of_mem_take h))
      ((M ⊓ chill D 1 : Submodule ℤ_[p] H) : Set H) fin ?_ ?_
    · rw [List.length_take_of_le (by omega), ← Nat.card_coe_set_eq]
      exact num
    · exact fun f => ⟨holds_play ht _ hy, cold.map fun j => (comm_play (hc j) _).symm⟩

end
end OAI.NumberTheory.RankCircuits.XL.Patch
