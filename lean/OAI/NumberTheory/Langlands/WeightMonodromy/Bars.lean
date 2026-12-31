module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ChipCore
public import OAI.NumberTheory.Langlands.BiproDefs
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Cyclic coordinates

Use an arbitrary finite chart of a p-group by cyclic groups.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

@[expose] public section

structure Bars (p : ℕ) (T : Type) [AddCommGroup T] where
  idx : Type
  [finite : Fintype idx]
  power : idx → ℕ
  coord : T ≃+ ∀ i, ZMod (p ^ power i)

attribute [instance] Bars.finite

namespace Bars

variable {p : ℕ} {T : Type} [AddCommGroup T] (b : Bars p T)

abbrev part (i : b.idx) := ZMod (p ^ b.power i)

def proj (i : b.idx) : T →+ b.part i :=
  (Pi.evalAddMonoidHom _ i).comp b.coord.toAddMonoidHom

open Classical in
def incl (i : b.idx) : b.part i →+ T :=
  b.coord.symm.toAddMonoidHom.comp (AddMonoidHom.single _ i)

theorem diag (i) : (b.proj i).comp (b.incl i) = .id _ := by
  classical
  ext x; simp [proj, incl]

theorem off {i j} (h : i ≠ j) : (b.proj i).comp (b.incl j) = 0 := by
  classical
  ext x; simp [proj, incl, h]

theorem total : ∑ i, (b.incl i).comp (b.proj i) = AddMonoidHom.id T := by
  classical
  refine AddMonoidHom.ext fun x => b.coord.injective ?_
  simp [proj, incl]
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · exact Pi.single_eq_same ..
  · intro j _ h; simp [Ne.symm h]
  · simp

end Bars
end

private theorem exists_bars (p : ℕ) [hp : Fact p.Prime]
    (T : Type) [AddCommGroup T] [Finite T] [h : PPow p T] :
    Nonempty (Bars p T) := by
  obtain ⟨ι,finite,n,-,⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' T
  let t := e.trans (DirectSum.addEquivProd _)
  obtain ⟨m,hm⟩ := h.bound
  have aux (i : ι) : ∃ k, n i = p^k := by
    obtain ⟨x,hx⟩ := t.surjective fun _ => 1
    have hz : p^m • (1 : ZMod (n i)) = 0 := by
      have := congrFun (congrArg t (hm x)) i
      rwa [map_nsmul, map_zero, hx] at this
    rw [nsmul_eq_mul, mul_one, CharP.cast_eq_zero_iff _ (n i),
        Nat.dvd_prime_pow hp.out] at hz
    obtain ⟨k,-,h⟩ := hz
    exact ⟨k,h⟩
  choose k hk using aux
  have ee := funext hk
  subst n
  exact ⟨⟨ι,k,t⟩⟩

public section

def bars (p : ℕ) [Fact p.Prime] (T : Type) [AddCommGroup T] [Finite T] [PPow p T] :
    Bars p T :=
  Classical.choice (exists_bars p T)

namespace Bars

variable {p : ℕ} [Fact p.Prime] {T : Type} [Finite T] [AddCommGroup T]
variable (b : Bars p T)

omit [Finite T] in
theorem log_card :
    Real.log (Nat.card T) = (∑ i, (b.power i : ℝ)) * Real.log p := by
  rw [Nat.card_congr b.coord.toEquiv, Nat.card_pi, Nat.cast_prod, Real.log_prod]
  · simp only [Nat.card_eq_fintype_card, ZMod.card, Nat.cast_pow, Real.log_pow, Finset.sum_mul]
  · exact fun i _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne'

open EN
open scoped Ac

variable [Env] {G : Geo finiteKit} [Control G] [Split G] (S : Socket G) (h : ℝ)

theorem total_castMap :
    (∑ i, S.castMap (b.incl i) ≫ₐ S.castMap (b.proj i)) = aid _ := by
  simp_rw [← S.castMap_comp, ← map_sum, b.total, S.castMap_id]

theorem total_castAt :
    (∑ i, S.castAt h (b.incl i) ≫ₐ S.castAt h (b.proj i)) = aid _ := by
  unfold EN.Socket.castAt
  simp_rw [← AF.map_seq, ← AF.map_sum, b.total_castMap, AF.map_aid]

theorem diag_castAt (i) :
    S.castAt h (b.proj i) ≫ₐ S.castAt h (b.incl i) = aid _ := by
  rw [← S.castAt_comp, b.diag, S.castAt_id]

theorem off_castAt (i j) (e : i ≠ j) :
    S.castAt h (b.proj i) ≫ₐ S.castAt h (b.incl j) = 0 := by
  rw [← S.castAt_comp, b.off e, Socket.castAt, map_zero, AF.map_zero]

theorem ext_cast {Y} {f g : Mor (S.cell T) Y}
    (h : ∀ i, S.castMap (b.proj i) ≫ₐ f = S.castMap (b.proj i) ≫ₐ g) : f = g := by
  rw [← Mor.aid_seq f, ← Mor.aid_seq g, ← b.total_castMap S]
  simp only [Mor.sum_seq, Mor.seq_assoc, h]

end Bars
end

end OAI.NumberTheory.Langlands.WeightMonodromy
