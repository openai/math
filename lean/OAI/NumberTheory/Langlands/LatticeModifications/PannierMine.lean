module

public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Pannier
public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Mine.MinePrice
import OAI.Combinatorics.Langlands.GapSup

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Ordinary Filter Topology
open scoped Ac

variable [GenericKit.{0}]
variable {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)] {X : I → Type}
variable (c : Capsule C X) (U : UFrame I) (t : ℕ → ∀ i, X i → Prop) (r : ℝ) (d : I → ℝ)

open Capsule

namespace Capsule.Pannier
omit [GenericKit.{0}]
variable {Y : Type*} {β : Type*} [SemilatticeSup β] [OrderBot β]

def pack (l : Finset Y) : Pannier Y :=
  ⟨l.card, fun j => (l.equivFin.symm j).val⟩

lemma pack_good (l : Finset Y) (p s B : ℝ) (P : Y → Prop) (h : ∀ x ∈ l, P x)
    (b : l.card * p ≤ B * s) : (pack l).Good p s B P :=
  ⟨fun j => h _ (l.equivFin.symm j).prop, b⟩

lemma join_pack (l : Finset Y) (f : Y → β) : (pack l).join f = l.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun j _ => Finset.le_sup (l.equivFin.symm j).prop
  · refine Finset.sup_le fun x hx => ?_
    obtain ⟨j,hj⟩ := l.equivFin.symm.surjective ⟨x,hx⟩
    have e : (pack l).x j = x := congrArg Subtype.val hj
    rw [← e]
    exact Finset.le_sup (f:=f ∘ (pack l).x) (Finset.mem_univ j)

lemma join_image [DecidableEq Y] (l : Pannier Y) (f : Y → β) :
    l.join f = (Finset.univ.image l.x).sup f :=
  (Finset.sup_image ..).symm
end Capsule.Pannier

namespace Epic.Mine

open Combinatorics.Langlands

variable {c U r d} {S : Type*} {s : Epic.Mine c S} {a : S → ℝ}

lemma Reaches.pan (h : s.Reaches U d a r) (ε : ℝ) (he : 0 < ε) :
    ∃ n, ∃ B ≥ 0, ∃ l : ∀ i, Pannier (X i), ∀ᶠ i in U.f,
      (l i).Good (c.mass i) (c.unit i) B (s.tier i n) ∧
      (r-ε)*c.unit i ≤ rk ((l i).bid (c.cut i) (d i) (a ∘ s.tag i)) := by
  obtain ⟨n,B,hB,h⟩ := h ε he
  obtain ⟨l,h⟩ := U.eventually_exists.mp h
  refine ⟨n,B,hB,fun i => .pack (l i),h.mono ?_⟩
  rintro i ⟨hl,bl,u⟩
  refine ⟨Pannier.pack_good _ _ _ _ _ hl bl, ?_⟩
  rw [Pannier.bid, Pannier.join_pack]
  exact u

lemma Price.pan (h : s.Price U d a r) (n : ℕ) (B : ℝ) (hB : 0 ≤ B) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in U.f, ∀ l : Pannier (X i), l.Good (c.mass i) (c.unit i) B (s.tier i n) →
      rk (l.bid (c.cut i) (d i) (a ∘ s.tag i)) ≤ (r+ε)*c.unit i := by
  classical
  obtain ⟨E,catchE,lim⟩ := h.1
  filter_upwards [catchE.scarce n B hB _ (half_pos he),
    lim.eventually (gt_mem_nhds (lt_add_of_pos_right r (half_pos he)))] with i hi ri l hl
  rw [Pannier.bid, Pannier.join_image]
  have ci : (Finset.univ.image l.x).card ≤ l.n :=
    Finset.card_image_le.trans (by simp)
  have hi' := (sub_rk_le_gap ..).trans (hi (Finset.univ.image l.x)
    (by intro x hx; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx; exact hl.1 _)
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ci) (c.mass_pos i).le).trans hl.2))
  have ri' : rk (E i) < (r+ε/2) * c.unit i := (div_lt_iff₀ (c.unit_pos _)).mp ri
  change rk ((Finset.univ.image l.x).sup (s.bill d a i)) ≤ _
  linarith

end Epic.Mine
end OAI.NumberTheory.Langlands.LatticeModifications
