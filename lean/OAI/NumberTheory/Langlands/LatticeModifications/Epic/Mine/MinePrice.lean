module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Mine
import OAI.Combinatorics.Langlands.GapSup

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic
open Filter Mirror
open scoped Ac Topology

variable [GenericKit.{0}] {I : Type} {C : I → Ac.{0}}
variable [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
variable [∀ i, LengthComplete (C i)]
variable {sites : I → Type} {S : Type*} {U : UFrame I} {c : Capsule C sites}
variable {g : I → Gear} {B : ∀ i, (g i).N}


namespace Mine

open Combinatorics.Langlands

variable {s : Mine c S} {W : I → ℝ} {a : S → ℝ} {r : ℝ} {E : Nugget c W}

lemma Catches.scarce (h : s.Catches U W a E)
    (n : ℕ) (B : ℝ) (hB : 0 ≤ B) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in U.f, ∀ l : Finset (sites i), (∀ x ∈ l, x ∈ s.tier i n) →
      l.card * c.mass i ≤ B * c.unit i →
      gap (l.sup (s.bill W a i)) (E i) ≤ ε * c.unit i := by
  let d := ε / (B + 1)
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [h n d hd] with i hi l hl hb
  refine (gap_sup_left ..).trans ?_
  refine (Finset.sum_le_sum (fun x hx => hi x (hl x hx))).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm]
  apply (mul_le_mul_of_nonneg_left hb hd.le).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (c.unit_pos _).le
  calc d * B ≤ d * (B+1) := by gcongr; simp
       _ = ε := div_mul_cancel₀ _ (by positivity)

lemma Reaches.clip (reach : s.Reaches U W a r) (h : s.Catches U W a E)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in U.f, r - ε ≤ rk (E i) / c.unit i := by
  obtain ⟨n,B,hB,hj⟩ := reach _ (half_pos he)
  filter_upwards [hj, h.scarce n B hB _ (half_pos he)] with i hi hp
  obtain ⟨l,hl,hb,hc⟩ := hi
  have hh := (sub_rk_le_gap ..).trans (hp l hl hb)
  exact (le_div_iff₀ (c.unit_pos _)).2 (by linarith)

lemma Reaches.le (reach : s.Reaches U W a r) (h : s.Catches U W a E) {t : ℝ}
    (lt : Tendsto (fun i => rk (E i) / c.unit i) U.f (𝓝 t)) : r ≤ t := by
  by_contra! hn
  obtain ⟨b,htb,hbr⟩ := exists_between hn
  obtain ⟨i,hi,hj⟩ := ((reach.clip h _ (sub_pos.mpr hbr)).and (lt.eventually (gt_mem_nhds htb))).exists
  rw [sub_sub_cancel] at hi
  exact hj.not_ge hi

lemma Price.reaches (pr : s.Price U W a r) : s.Reaches U W a r :=
  pr.2

lemma Price.unique (pr : s.Price U W a r) {t : ℝ} (pt : s.Price U W a t) : r = t := by
  apply le_antisymm
  · obtain ⟨_,h,l⟩ := pt.1; exact pr.reaches.le h l
  · obtain ⟨_,h,l⟩ := pr.1; exact pt.reaches.le h l

end Mine

end OAI.NumberTheory.Langlands.LatticeModifications.Epic
