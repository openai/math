module

public import OAI.NumberTheory.Langlands.LatticeModifications.BenchDefs
public import OAI.NumberTheory.Langlands.AbelBipro
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.BigOperators

/-! # Active unit columns over a bank -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bench
open scoped Ac

variable (B : Bench) {t : B.S.Region}

namespace Box

theorem rank_zero : B.rank 0 = 0 := by
  obtain ⟨x,h⟩ := B.has_rank 0 le_rfl
  have e : IsoA (x ⊗ₒ 0) 0 := (tLeft x).zeroIso
  rw [← B.rank_eq (B.F.iso e),rank_tensor,h,zero_mul]

theorem rank_bipro {ι : Type*} [inst : Fintype ι] (x : ι → B.N) :
    B.rank (bipro x) = ∑ i, B.rank (x i) := by
  revert ι
  apply Fintype.induction_empty_option
  · intro α β _ e ih x
    let := Fintype.ofEquiv β e.symm
    rw [← B.rank_eq (B.F.iso (bipro.reindex x e)),ih]
    exact e.sum_comp (fun i => B.rank (x i))
  · intro x
    rw [B.rank_eq (B.F.iso (bipro.isZero_of_empty x).isoZero), rank_zero]
    simp
  · intro α _ ih x
    let y i := x (some i)
    rw [← B.rank_eq (B.F.iso (BiproData.option x (biproData y)).iso), Fintype.sum_option]
    change B.rank (bip _ (bipro y)) = _
    rw [rank_bip,ih]

end Box


theorem box_retract (ht : B.S.Bank t) {x y : B.N} (h : B.rank x ≤ B.rank y) :
    ∃ (p : B.Arr x y) (q : B.Arr y x),
      (p ≫ₐ q = aid _) ∧ B.s.Supports t p ∧ B.s.Supports t q := by
  obtain ⟨z,hz⟩ := B.has_rank _ (sub_nonneg.mpr h)
  have hn : B.rank (bip x z) = B.rank y := by rw [rank_bip,hz,add_sub_cancel]
  obtain ⟨e,he⟩ := B.iso_bank ht hn
  exact ⟨B.F.map bip.inl ≫ₐ e.hom,e.inv ≫ₐ B.F.map bip.fst,by
    rw [Mor.seq_assoc,IsoA.hom_inv_seq,← B.F.map_seq]; simp,
    (B.s.supports_passive _ _).seq he,he.inv.seq (B.s.supports_passive _ _)⟩

theorem power_retract (ht : B.S.Bank t) {x : B.N} {n : ℕ} (h : B.rank x ≤ n) :
    ∃ (p : Fin n → B.Arr x (tUnit _)) (q : Fin n → B.Arr (tUnit _) x),
      (∑ i, p i ≫ₐ q i) = aid _ ∧ (∀ i, B.s.Supports t (p i)) ∧ (∀ i, B.s.Supports t (q i)) := by
  let u (_ : Fin n) := tUnit B.N
  have h' : B.rank x ≤ B.rank (bipro u) := by simpa [u,Box.rank_bipro] using h
  obtain ⟨p,q,hpq,hp,hq⟩ := B.box_retract ht h'
  refine ⟨fun i => p ≫ₐ B.F.map (bipro.proj u i),
    fun i => B.F.map (bipro.incl u i) ≫ₐ q, ?_,
    fun i => hp.seq (B.s.supports_passive _ _),
    fun i => (B.s.supports_passive _ _).seq hq⟩
  calc
    _ = p ≫ₐ B.F.map (∑ i, bipro.proj u i ≫ₐ bipro.incl u i) ≫ₐ q := by
      simp [Mor.sum_seq,Mor.seq_sum]
    _ = _ := by rw [bipro.total,B.F.map_aid,Mor.aid_seq,hpq]

/-- Probe by fresh columns. -/
theorem fresh_ext (ht : B.S.Bank t) {x y a : B.N} {f g : B.Arr (x ⊗ₒ a) y}
    (h : ∀ p : B.Arr (tUnit _) a, B.s.Supports t p →
      B.A.wl x p ≫ₐ f = B.A.wl x p ≫ₐ g) :
    f = g := by
  obtain ⟨n,hn⟩ := exists_nat_gt (B.rank a)
  obtain ⟨p,q,hpq,-,hq⟩ := B.power_retract ht hn.le
  have e : (∑ i, B.A.wl x (p i) ≫ₐ B.A.wl x (q i)) = aid _ := by
    simp_rw [← Active.wl_seq]
    exact (map_sum (B.A.wlHom x a a) (fun i => p i ≫ₐ q i) Finset.univ).symm.trans
      (show B.A.wl x _ = _ by rw [hpq,Active.wl_aid])
  rw [← Mor.aid_seq f, ← Mor.aid_seq g, ← e, Mor.sum_seq, Mor.sum_seq]
  exact Finset.sum_congr rfl fun i _ => by rw [Mor.seq_assoc,Mor.seq_assoc,h _ (hq i)]

end OAI.NumberTheory.Langlands.LatticeModifications.Bench
