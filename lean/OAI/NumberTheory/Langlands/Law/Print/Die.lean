module

public import OAI.NumberTheory.Langlands.Law.InkAPI
public import OAI.NumberTheory.Langlands.Law.Plate
public import OAI.NumberTheory.Langlands.Transverse.PairAPI
import OAI.NumberTheory.Langlands.PP.CutsBasic
import Mathlib.Tactic.LinearCombination

/-!
# Choosing a stamp
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Law.Print

open scoped Ac


open Ink Plate

variable {K : Ac.{0}} [Tensor K] [Abel K] [Measured K]
  {p : Bench K → Prop} {P Q R : Bench K} {X : P.H}
  {ι κ : Type} [Fintype ι] [Fintype κ]

open Transverse

private theorem factors {A : Ac.{0}} [Tensor A] {r : A → ℝ} {X W Z Z' : A}
    {f : Mor (X ⊗ₒ W) Z} {y ε : ℝ} (h : Projects r f y ε) (g : Mor Z Z') (p : Mor Z' Z)
    (e : g ≫ₐ p = aid _) : Projects r (f ≫ₐ g) y ε := by
  rw [projects_iff_image]
  intro Q T L q D η hb
  refine (h.image q hb).trans (le_trans ?_ (q.map_le p _))
  rw [← Q.map_seq, Mor.seq_assoc, e, Mor.seq_aid]

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]
variable {Y : A} {r : ℝ}

structure Good (s : Stamp Y) (r : ℝ) : Prop where
  setting : s.Setting r
  kerProj : Projects (len A) (aid s.Z - s.e) (2 * len A Y - r) 0
  imProj : Projects (len A) s.e (r + 2 * len A Y) 0

theorem good [PairAPI] [TensorMeasured A] (h : Strong (len A))
    (hn : 0 ≤ r) (hu : r ≤ len A Y) :
    ∃ s : Stamp Y, Good s r := by
  obtain ⟨L,hL⟩ := h.all_sizes (2 * len A Y - r) (by linear_combination 2 * hu + hn)
  obtain ⟨M,hM⟩ := h.all_sizes (r + 2 * len A Y) (by linear_combination 2 * hu + 3 * hn)
  have he : len A (quad Y) = len A L + len A M := by simp [quad, hL, hM]; ring
  have := batteryFilter.neBot (len_tUnit A) len_tObj
  obtain ⟨C,⟨e,f,g⟩,hc⟩ := ((PairAPI.pair h he).and (batteryFilter.mass _)).exists
  let s : Stamp Y := ⟨C,(e.hom ≫ₐ bip.snd) ≫ₐ bip.inr ≫ₐ e.inv,by simp⟩
  have sq : aid s.Z - s.e = (e.hom ≫ₐ bip.fst) ≫ₐ bip.inl ≫ₐ e.inv := by
    rw [sub_eq_iff_eq_add]
    change aid (quad Y ⊗ₒ C) = _ + (e.hom ≫ₐ bip.snd) ≫ₐ bip.inr ≫ₐ e.inv
    rw [Mor.seq_assoc, Mor.seq_assoc e.hom, ← Mor.seq_add, ← Mor.seq_assoc bip.fst,
      ← Mor.seq_assoc bip.snd, ← Mor.add_seq, bip.total, Mor.aid_seq, IsoA.hom_inv]
  rw [hL] at f; rw [hM] at g
  refine ⟨s, ⟨hc, ?_⟩, sq.symm ▸ factors f _ (e.hom ≫ₐ bip.fst) (by simp),
    factors g _ (e.hom ≫ₐ bip.snd) (by simp)⟩
  change (len A).rk ((e.hom ≫ₐ bip.snd) ≫ₐ bip.inr ≫ₐ e.inv) = _
  have hi : ((bip.inr ≫ₐ e.inv) ≫ₐ e.hom ≫ₐ bip.snd).IsIso := by
    simp; exact (IsoA.refl _).hom_isIso
  rw [Length.rk_epic_seq _ hi.epic.of_seq,
    Length.rk_monic _ hi.monic.of_seq, len_tObj, hc, mul_one, hM]

end OAI.NumberTheory.Langlands.Law.Print
