module
public import OAI.NumberTheory.ShaFiniteness.Section.Split
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Interpolation and the pencil trick
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
open Function
open scoped Pointwise

namespace Sects

lemma avoid (E : Geo) (m d : ℕ) (s : Finset Pt) (P : Pt) (hp : P ∉ s)
    (hc : s.card + 2 ≤ m^2*d) :
    ∃ f ∈ Sects E m d, f P ≠ 0 ∧ ∀ Q ∈ s, f Q = 0 := by
  let n := m^2*d - (s.card + 2)
  obtain ⟨X,hX⟩ := exists_ne P
  let R' : (s ⊕ Fin n) → Pt := Sum.elim Subtype.val (fun _ => X)
  let Y := ∑ i, R' i
  obtain ⟨A,hA,hA'⟩ := ((eventually_cofinite_ne P).and
    (eventually_cofinite_ne (-Y-P))).exists
  let R : Option (Option (s ⊕ Fin n)) → Pt
    | some (some i) => R' i
    | some none => A
    | none => -Y-A
  obtain ⟨f,hf,_,he⟩ := SplitS.exists_of_sum E m d R
    (by simp [n]; omega) (by
      rw [Fintype.sum_option,Fintype.sum_option]
      change -Y-A+(A+Y) = 0
      abel)
  refine ⟨f,hf,(he P).not.mpr ?_,fun Q hQ =>
    (he Q).mpr ⟨some (some (.inl ⟨Q,hQ⟩)),rfl⟩⟩
  rintro ⟨(_|(_| (i|i))),h⟩
  · exact hA' (by rw [← h]; exact (sub_sub_cancel ..).symm)
  · exact hA h
  · exact hp (h ▸ i.property)
  · exact hX h

lemma free (E : Geo) (m d : ℕ) (h : 2 ≤ m^2*d) (P) :
    ∃ f ∈ Sects E m d, f P ≠ 0 := by
  obtain ⟨f,hf,hf',_⟩ := avoid E m d ∅ P (by simp) (by simpa)
  exact ⟨f,hf,hf'⟩

lemma avoid_two (E : Geo) (m d : ℕ) (s : Finset Pt) (P : Pt) (hp : P ∉ s)
    (hd : 2 ≤ m^2*d) (hc : s.card + 4 ≤ 2*(m^2*d)) :
    ∃ f ∈ Sects E m d, ∃ g ∈ Sects E m d, (f*g) P = 1 ∧ ∀ Q ∈ s, (f*g) Q = 0 := by
  classical
  obtain ⟨t,ht,hc'⟩ := Finset.exists_subset_card_eq (Nat.div_le_self s.card 2)
  obtain ⟨f,hf,hf',hfz⟩ := avoid E m d t P (fun h => hp (ht h)) (by omega)
  obtain ⟨g,hg,hg',hgz⟩ := avoid E m d (s \ t) P (fun h => hp (Finset.mem_sdiff.mp h).1)
    (by rw [Finset.card_sdiff_of_subset ht]; omega)
  refine ⟨_,Submodule.smul_mem _ (f P)⁻¹ hf,_,Submodule.smul_mem _ (g P)⁻¹ hg,
    by simp [hf',hg'],?_⟩
  intro Q hQ
  by_cases h : Q ∈ t
  · simp [hfz Q h]
  · simp [hgz Q (Finset.mem_sdiff.mpr ⟨hQ,h⟩)]

variable {E : Geo} {m d n : ℕ} {s t f : Pt → ℂ}

lemma pencil_pair (hs : s ∈ Sects E m d) (ht : t ∈ Sects E m d)
    (cover : ∀ P, s P ≠ 0 ∨ t P ≠ 0)
    (hd : 0 < m^2*d) (hn : d < n) (hf : f ∈ Sects E m (d+n)) :
    ∃ a ∈ Sects E m n, ∃ b ∈ Sects E m n, f = s*a + t*b := by
  have lt : ((m^2*d : ℕ) : ℤ) < (m^2*n : ℕ) := by
    exact_mod_cast Nat.mul_lt_mul_of_pos_left hn (Nat.pos_of_mul_pos_right hd)
  obtain ⟨A,B,hA,hB,h⟩ := Theta.pencil_trick (mem_Sects.mp hs) (mem_Sects.mp ht)
    (fun x => by simpa using cover (pr x)) (by exact_mod_cast hd)
    lt.le (w := 0) (fun h => (lt.ne h.symm).elim)
    ((mem_Sects.mp hf).adjust (by rw [mul_add,Nat.cast_add]) (zero_add _).symm)
  refine ⟨_,Sects_lowerS hA,_,Sects_lowerS hB,raiseS_injective E m (d+n) ?_⟩
  rw [map_add,raiseS_mul,raiseS_mul,raiseS_lowerS hA,raiseS_lowerS hB]
  exact funext h

lemma pencil (V : Submodule ℂ (Pt → ℂ)) (hV : V ≤ Sects E m d)
    (cover : ∀ P, ∃ f ∈ V, f P ≠ 0)
    (hd : 0 < m^2*d) (hn : d < n) :
    V * Sects E m n = Sects E m (d+n) := by
  apply le_antisymm
  · exact Submodule.mul_le.mpr fun _ hs _ ha => mul (hV hs) ha
  obtain ⟨s,hs,hs'⟩ := cover 0
  have : Finite {P | s P = 0} :=
    (finite_zeros (hV hs) (ne_of_apply_ne (· 0) hs')).to_subtype
  obtain ⟨t,ht,ht'⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists V
    (fun P : {P | s P = 0} => LinearMap.proj P.val) (fun P => cover P)
  intro f hf
  obtain ⟨a,ha,b,hb,rfl⟩ := pencil_pair (hV hs) (hV ht)
    (fun P => or_iff_not_imp_left.mpr (fun h => ht' ⟨P,not_not.mp h⟩)) hd hn hf
  exact Submodule.add_mem _ (Submodule.mul_mem_mul hs ha) (Submodule.mul_mem_mul ht hb)

lemma pencil_span (S T : Set (Pt → ℂ)) (hS : ∀ f ∈ S, f ∈ Sects E m d)
    (cover : ∀ P, ∃ f ∈ S, f P ≠ 0)
    (hT : Submodule.span ℂ T = Sects E m n)
    (hd : 0 < m^2*d) (hn : d < n) :
    Submodule.span ℂ (S * T) = Sects E m (d+n) := by
  rw [← Submodule.span_mul_span, hT]
  refine pencil _ (Submodule.span_le.mpr (fun f => hS f)) ?_ hd hn
  intro P
  obtain ⟨f,hf,hf'⟩ := cover P
  exact ⟨f,Submodule.subset_span hf,hf'⟩

lemma free_of_span {S : Set (Pt → ℂ)}
    (hS : Submodule.span ℂ S = Sects E m d)
    (hd : 2 ≤ m^2*d) (P) : ∃ f ∈ S, f P ≠ 0 := by
  by_contra! h
  have h' : Sects E m d ≤ LinearMap.ker (LinearMap.proj P) := by
    rw [← hS]
    exact Submodule.span_le.mpr (fun f => h f)
  obtain ⟨f,hf,hf'⟩ := free E m d hd P
  exact hf' (h' hf)

end Sects

end OAI.NumberTheory.ShaFiniteness
