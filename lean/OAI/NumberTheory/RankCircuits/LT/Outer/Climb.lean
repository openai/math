module

public import OAI.NumberTheory.RankCircuits.LT.Outer.Lands
public import OAI.NumberTheory.RankCircuits.LT.Outer.Axle
public import OAI.NumberTheory.RankCircuits.LT.Finite.Guide

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {L : Type} [Field L] [NumberField L]

lemma allComplex {a : Emb K} (h : a.den ≤ inside) : AllComplex K :=
  allComplex_iff.mpr fun b e => by
    obtain ⟨g,rfl⟩ := a.trans b
    exact conj_out ((normal_conj _ _ _).mp (h ((a.den_smul ..).mp e)))

private lemma ζ_fix (g : GQ) : g (zeta trio) = zeta trio ↔ g ∈ inside := by
  have hz := primitive_zeta trio.prop.ne_zero
  rw [cycl₁_pow trio g hz.pow_eq_one,mem_inside]
  exact (root_injective hz).eq_iff' (root_one hz.pow_eq_one)

private lemma guide {t : Flight K L} {g : GQ} {a : Emb L} (h : a.den ≤ inside)
    (e : a.comp t.job = g • a)
    (d : t.d = 2 ∧ g ∉ inside ∨ t.d = 3 ∧ g ∈ inside) : t.Guided := by
  obtain ⟨z,z'⟩ := (a.foreign (zeta trio)).mp fun _ hu => (ζ_fix _).mpr (h hu)
  refine ⟨z,a.injective ?_,?_⟩
  · rw [map_zero,map_add,map_one,map_add,map_pow,z']
    have s : ∑ i ∈ Finset.range 3, zeta trio ^ i = 0 :=
      (primitive_zeta trio.prop.ne_zero).geom_sum_eq_zero trio.prop.one_lt
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one,
      pow_one,pow_zero] at s
    linear_combination s
  · have ez : a (t.job z) = g (a z) := DFunLike.congr_fun e z
    rwa [Ne,← a.injective.eq_iff (a := t.job z),ez,z',ζ_fix]

namespace Land

lemma quadratic (k : Land K inside) : ∃ t : Flight ℚ K, t.d = 2 ∧ t.Guided := by
  have j : Jump ⊤ inside conjInf 2 :=
    .two le_top (fun _ _ n _ _ => inside_pair n) trivial conj_out
  let a := Classical.arbitrary (Emb K)
  obtain ⟨t,two,e⟩ := j.flight rational (k a)
  exact ⟨t,two, guide (k a).le e (.inl ⟨two,conj_out⟩)⟩

lemma cubic (k : Land K inside) {o : Oct}
    (l : Land L o.quats) (ne : ¬ inside ≤ o.quats) :
    ∃ t : Flight K L, t.d = 3 ∧ t.Guided := by
  obtain ⟨g,m,n⟩ := Set.not_subset.mp ne
  have j : Jump inside o.quats g 3 := by
    refine ⟨by decide,o.quats_inside,m,n,fun z => (normal_conj _ z g).mpr,
      o.cube_in m, fun h hh => ?_⟩
    by_cases hq : h ∈ o.quats
    · exact ⟨0, by simpa⟩
    rcases o.thirds hh hq m n with e|e
    · exact ⟨1, by simpa⟩
    · exact ⟨-1, by simpa⟩
  let a := Classical.arbitrary (Emb L)
  obtain ⟨t,d,e⟩ := j.flight k (l a)
  exact ⟨t,d, guide ((l a).le.trans o.quats_inside) e (.inr ⟨d,m⟩)⟩

lemma last {o : Oct} (l : Land K o.quats) {a : Emb L} (top : a.den = o.axle) :
    ∃ (t : Flight K L), t.d = 2 ∧
      ∃ g ∈ o.quats, g ∉ o.axle ∧ a.comp t.job = g • a := by
  obtain ⟨g,m,n⟩ := o.off_exists
  have j := Jump.two o.axle_quats (fun _ h n _ => o.axle_pair h n) m n
  obtain ⟨t,d,e⟩ := j.flight l top
  exact ⟨t,d,g,m,n,e⟩

end Land

variable {p : Primes}

lemma Land.degree_out (k : Land K inside) (good : Good K p)
    (v : Spot K (some p)) (h : fr p ∉ inside) : v.deg = 2 :=
  ((Nat.dvd_prime Nat.prime_two).mp
    ((k.deg good v _).mp (inside_square _))).resolve_left
      (mt (k.degree_one good v).mp h)

lemma Land.split_rat (k : Land K inside) (good : Good K p) (t : Flight ℚ K)
    (v : Spot ℚ (some p)) : t.Split v ↔ fr p ∈ inside := by
  rw [k.split good,Spot.deg_rat,pow_one]

lemma fr_inside {p : Primes} (ne : p ≠ trio) :
    fr p ∈ inside ↔ p.val % 3 = 1 := by
  rw [mem_inside]
  show (cycl₁ trio (loc p (frob p)) : ZMod trio) = 1 ↔ _
  rw [cycl₁_frob ne.symm, ← (ZMod.val_injective _).eq_iff, ZMod.val_natCast,ZMod.val_one]
  rfl

end OAI.NumberTheory.RankCircuits.LT.Outer
