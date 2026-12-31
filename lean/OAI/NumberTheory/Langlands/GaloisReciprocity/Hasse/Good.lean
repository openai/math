module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Trace
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GlobalFacts
import OAI.NumberTheory.Langlands.Extensions.Multiset.Positive
import OAI.NumberTheory.Langlands.RootsBasic

/-!
# Compatibility at good places
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse

open AlgebraicGeometry.Langlands.EtaleTheory FRep Filter
open scoped ComplexConjugate

variable {F E : Type} [Field F] [NumberField F] [Field E]
  (σ : E →+* ℂ) (m : ℕ)
  {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
  (ι : QpBar p ≃+* ℂ) (κ : QpBar q ≃+* ℂ)

theorem char_dual_conj {G : Type*} [Group G] [Finite G] (U : FRep E G) (g : G) :
    σ (U.dual.char g) = conj (σ (U.char g)) := by
  rw [char_dual, ← U.char_map, ← U.char_map, ← FRep.sum_roots, ← FRep.sum_roots,
    roots_inv, map_multiset_sum]
  refine congrArg _ (Multiset.map_congr rfl fun x hx => Complex.inv_eq_conj ?_)
  have hx' : x ^ orderOf g ∈ (U.map σ).roots (g ^ orderOf g) := by
    rw [FRep.roots_pow]
    exact Multiset.mem_map.mpr ⟨x, hx, rfl⟩
  rw [pow_orderOf_eq_one, FRep.roots_one_group] at hx'
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (orderOf_pos g).ne').mp
  rw [← norm_pow, (Multiset.mem_replicate.mp hx').2, norm_one, one_pow]

variable [Cohomology] [FiniteDimensionality]

theorem System.char_dual (L : System F E) :
    (L.dual.rep σ m ι).char = (L.rep σ m (ι.trans Complex.conjAe.toRingEquiv)).char := by
  funext g
  rw [System.rep, System.rep, System.dual_char_V, System.char_V]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Piece.dual_char_V, Piece.char_V]
  congr 1
  refine Finset.sum_congr rfl fun h _ => congrArg _ ?_
  rw [RingHom.comp_apply, char_dual_conj]
  rfl

theorem Piece.good_trace [GlobalTrace] (P : Piece F E) :
    ∀ᶠ v : FinPlace F in cofinite, ∀ n : ℕ, 0 < n →
      ι ((P.V (ι.symm.toRingHom.comp σ) m).char (v.gFrob ^ n)) =
      κ ((P.V (κ.symm.toRingHom.comp σ) m).char (v.gFrob ^ n)) := by
  filter_upwards [eventually_all.mpr (fun g => GlobalTrace.compatible P.Y m
    (P.right g) (P.right_finite g) p q)] with v hv n hn
  rw [Piece.char_V, Piece.char_V, map_mul, map_mul, map_sum, map_sum, map_inv₀, map_inv₀,
    map_natCast, map_natCast]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  obtain ⟨t, ht, ht'⟩ := hv g n hn
  unfold Var.traceFrob at ht ht'
  rw [ht, ht', map_mul, map_mul, map_ratCast, map_ratCast]
  simp

namespace System

open Extensions

variable (L : System F E) [GlobalTrace]

theorem good_trace :
    ∀ᶠ v : FinPlace F in cofinite, ∀ n : ℕ, 0 < n →
      ι ((L.rep σ m ι).char (v.gFrob ^ n)) = κ ((L.rep σ m κ).char (v.gFrob ^ n)) := by
  filter_upwards [eventually_all.mpr (fun i => (L.obj i).good_trace σ m ι κ)] with v hv n hn
  rw [rep, rep, char_V, char_V, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => hv i n hn

theorem good_roots :
    ∀ᶠ v : FinPlace F in cofinite,
      ((L.rep σ m ι).gFrobRoots v).map ι = ((L.rep σ m κ).gFrobRoots v).map κ := by
  filter_upwards [L.good_trace σ m ι κ] with v hv
  unfold FRep.gFrobRoots
  refine Multiset.eq_of_powerSum_eq_pos _ _ (by simp) (by simp) ?_
  simpa only [Multiset.powerSum_map, FRep.powerSum_roots]

theorem good_dual :
    ∀ᶠ v : FinPlace F in cofinite,
      ((L.dual.rep σ m ι).gFrobRoots v).map ι = (((L.rep σ m κ).gFrobRoots v).map κ).map conj := by
  filter_upwards [L.good_roots σ m (ι.trans Complex.conjAe.toRingEquiv) κ] with v hv
  rw [← hv, gFrobRoots, gFrobRoots, roots_eq_of_char_eq (L.char_dual σ m ι), Multiset.map_map]
  exact Multiset.map_congr rfl fun x _ => (starRingEnd_self_apply (ι x)).symm

end System
end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
