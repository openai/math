module

public import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Jacket
public import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Announce

/-!
# Battery normalization after replacing a grain
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Needle

open scoped Ac
open Dust


variable {K : Ac.{0}} [Tensor K]

/-- Needed rules for the neutral wire weight. -/
structure Gauge (ρ : K → ℝ) : Prop where
  iso {X Y} : IsoA X Y → ρ X = ρ Y
  tensor (X Y) : ρ (X ⊗ₒ Y) = ρ X * ρ Y

variable {ρ : K → ℝ}

lemma gauge_of_shop {B : Bench} {H : Heart} {G : TFun K B.N} {e : B.Eye H}
    (shop : Shop e G ρ) : Gauge ρ where
  iso i := by rw [← shop.rank, ← shop.rank, B.rank_eq (B.F.iso (G.iso i))]
  tensor X Y := by
    rw [← shop.rank, ← shop.rank, ← shop.rank, ← B.rank_eq (B.F.iso (G.mul ..)), B.rank_tensor]

lemma reaches_trans (g : Gauge ρ) {Y : K} {x y z : Pin Y}
    (h : Pin.Reaches ρ x y) (k : Pin.Reaches ρ y z) : Pin.Reaches ρ x z := by
  obtain ⟨D,i,di,e⟩ := h
  obtain ⟨E,j,ej,f⟩ := k
  let u := Throw.ofPin x
  let v := Throw.ofPin y
  let w := Throw.ofPin z
  have l : Throw.Lax i.hom (u.pad D) v := ⟨e.emit,e.e⟩
  have l' : Throw.Lax j.hom (v.pad E) w := ⟨f.emit,f.e⟩
  have ll := (u.lax_assoc D E).inv.seq ((l.pad (aid _)).seq l')
  exact ⟨_,(tAssoc ..).symm.trans ((i.tensor (.refl E)).trans j),
    by rw [g.tensor,di,ej,mul_one],ll.1,ll.2⟩

namespace Jacket
variable {α : Type} [DecidableEq α] {b : Book K α} {F D : Finset α}
    {X : α → K} {w : Jacket b}

lemma Good.weight (h : Good F D w) (f : Fits D X w)
    (g : Gauge ρ) (r : ∀ A, A ⊆ F → ρ (b.v A) = 1)
    (s : ∀ j ∈ F, j ∉ D → ρ (X j) = 1)
    (A : Finset α) (k : A ⊆ F) : ρ (w.new.v A) = 1 := by
  have old (A : Finset α) (a : A ⊆ D) (k : A ⊆ F) : ρ (w.new.v A) = 1 := by
    rw [h.agrees.obj a,r A k]
  induction A using Finset.induction_on with
  | empty => exact old _ (Finset.empty_subset _) k
  | @insert j A ja ih =>
    have c : CatWords {j} A (insert j A) := ⟨by simpa,by simp⟩
    rw [← g.iso (h.strong.mul_iso c k).iso, g.tensor, ih (c.right.trans k), mul_one]
    by_cases d : j ∈ D
    · exact old _ (Finset.singleton_subset_iff.mpr d) (c.left.trans k)
    obtain ⟨i⟩ := f.picked d
    rw [g.iso (w.out {j}), g.tensor, r _ (c.left.trans k), ← g.iso i,one_mul,
      s _ (k (Finset.mem_insert_self ..)) d]

end Jacket

end OAI.NumberTheory.Langlands.LatticeModifications.Needle
