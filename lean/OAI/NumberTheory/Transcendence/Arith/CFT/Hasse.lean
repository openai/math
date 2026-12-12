module

public import OAI.NumberTheory.Transcendence.Arith.CFT.HasseSpec
public import OAI.NumberTheory.Transcendence.Arith.CFT.SpecUpper
import OAI.NumberTheory.Transcendence.Arith.CFT.Lower
import OAI.NumberTheory.Transcendence.Arith.Adele.Global

/-!
# Hasse norm theorem
-/

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Subgroup Filter
open scoped Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L] [IsCyclic Gal(L/K)] {s : Set Nat.Primes}

private lemma cancel {A : Type*} [Group A] {N M : Subgroup A} (h : N ≤ M)
    {d b : ℕ} (hb : b ≤ d) (he : N.index * d = M.index * b) (hpos : 0 < N.index * d) :
    M ≤ N := by
  rw [he] at hpos
  have hd : 0 < d := lt_of_lt_of_le (Nat.pos_of_mul_pos_left hpos) hb
  rw [← relIndex_mul_index h, mul_comm _ M.index, mul_assoc] at he
  have hmd := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mul_pos_right hpos) he
  exact relIndex_eq_one.mp (by nlinarith [Nat.pos_of_mul_pos_left hpos])

/-- A strong S-unit version: for normhood it suffices to check only **inside**
the specified set, and one gets an S-unit witness. -/
public lemma norm_sunits (up : UpperNorm) (hs : s.Finite)
    (hc : Idele.Clears K s) (hc' : Idele.Clears L s)
    (he : ∀ w : FinPlace L, w.resPrime ∉ s → w.relE (algebraMap K L) = 1)
    (w : ∀ v : places K s, Place.Above (algebraMap K L) v.val)
    (x : SUnits K s)
    (hx : ∀ v : places K s, v.val.algebraUnits x.val ∈
      (Place.normMap (w v).property).range) :
    x ∈ (SUnits.norm (L := L) K).range := by
  let hf := places_finite (K := K) hs
  let := hf.fintype
  let nn := Idele.normMap (algebraMap K L)
  let H := Idele.diag.range ⊔ nn.range
  have lower := NormBound.assemblyStep K L
  let f := Idele.block (places K s)
  let t := Idele.packs _ hf
  let V := Subgroup.pi Set.univ (fun v => (Place.normMap (w v).property).range)
  let j := (f.comp Idele.diag).comp (SUnits K s).subtype
  have hV (z) : f (nn z) ∈ V :=
    fun v _ => (lower.mem _).mp ⟨_,rfl⟩ _ _ (w v).property
  have hH : H.comap t ≤ V ⊔ j.range := by
    intro u hu
    obtain ⟨_,⟨a,rfl⟩,_,⟨y,rfl⟩,h⟩ := Subgroup.mem_sup.mp hu
    obtain ⟨z,hz,b,rfl⟩ := hc'.factor y
    let c := a * Units.map (Algebra.norm K) b
    have hu' : t u = nn z * Idele.diag c := by
      rw [← h, map_mul, Idele.normMap_diag, mul_left_comm]
      exact congrArg (nn z * ·) (map_mul Idele.diag ..).symm
    have htu : t u ∈ Idele.restricted K s := Idele.packs_mem_level _ _
    rw [hu', (Idele.restricted K s).mul_mem_cancel_left
      (Idele.normMap_mem_restricted _ hz), Idele.diag_mem_restricted] at htu
    rw [← Idele.block_packs hf u, hu', map_mul]
    exact mul_mem (mem_sup_left (hV z)) (mem_sup_right ⟨⟨c,htu⟩,rfl⟩)
  have hb : (V ⊔ j.range).index ≤ Module.finrank K L :=
    (Nat.le_of_dvd (Nat.pos_of_ne_zero lower.index.1)
      ((index_dvd_of_le hH).trans (by rw [index_comap]; exact relIndex_dvd_index_of_normal ..))).trans
      (up _ _ lower.isOpen)
  have hx' : x ∈ V.comap j := fun v _ => hx v
  refine cancel ?_ hb ?_ ?_ hx'
  · rintro _ ⟨y,rfl⟩
    have := hV (Idele.diag y.val)
    rw [show nn = Idele.normMap _ from rfl, Idele.normMap_diag] at this
    exact this
  · rw [index_sunits hs hc he w, index_comap, ← relIndex_sup_left,
        relIndex_mul_index le_sup_left]
    simp [V,index_pi_dep,lower.localIndex]
  · rw [index_sunits hs hc he w]
    exact Finset.prod_pos (fun v _ => Place.relDeg_pos _ _)

public theorem HasseNorm.assemblyStep (up : UpperNorm) : HasseNorm := by
  intro K L _ _ _ _ _ _ _ x
  constructor
  · rintro ⟨y,rfl⟩ v w h
    exact ((NormBound.assemblyStep K L).mem _).mp ⟨_,Idele.normMap_diag K y⟩ v w h
  intro hx
  let bad := {w : FinPlace L | w.relE (algebraMap K L) ≠ 1}
  have hb : bad.Finite := FinPlace.eventually_relE _
  obtain ⟨t,ht,hxt⟩ := Idele.exists_restricted (Idele.diag x)
  have hf := ht.union (hb.image FinPlace.resPrime)
  obtain ⟨s,⟨hc,hc'⟩,hs⟩ := (((Idele.eventually_clears (K := K)).and
    (Idele.eventually_clears (K := L))).and (eventually_ge_atTop hf.toFinset)).exists
  change hf.toFinset ⊆ s at hs
  rw [← Finset.coe_subset, hf.coe_toFinset] at hs
  have hx' : x ∈ SUnits K s :=
    (Idele.diag_mem_restricted ..).mp (Idele.restricted_mono
      (Set.subset_union_left.trans hs) hxt)
  obtain ⟨y,hy⟩ := norm_sunits up s.finite_toSet hc hc'
    (fun w hw => by_contra fun h => hw (hs (.inr ⟨w,h,rfl⟩)))
    (fun _ => Classical.ofNonempty) ⟨x,hx'⟩ (fun v => hx ..)
  exact ⟨y.val, congrArg Subtype.val hy⟩

end OAI.NumberTheory.Transcendence.Arith.CFT
