module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wire
import OAI.NumberTheory.Langlands.LatticeModifications.Views

/-!
# Carrying a wire
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palet
open scoped Ac

variable {K N C : Ac.{0}} [Tensor K] [Tensor N] [Abel C] [Measured C]
  (G : Palet N C) (F : TFun K N)

lemma comap_inv_seq {X Y Z : N} (i : IsoA X Y) (p : Mor X Z) (A) :
    G.comap (i.inv ≫ₐ p) A = G.map i.hom (G.comap p A) := by
  apply eq_of_forall_le_iff
  intro t
  rw [← G.map_le, G.map_seq, G.map_le p, ← G.map_iso_le i.hom_isIso, ← G.map_seq]
  simp

lemma ker_right {X : K} {Y : N} (p : Mor (F X) Y) (Z : K) :
    G.comap ((F.mul X Z).inv ≫ₐ p ▷ₐ (F Z)) ⊥ =
      G.map (F.mul ..).hom (G.wr (G.comap p ⊥) (F Z)) := by
  rw [G.comap_inv_seq, G.comap_wr, G.wr_bot]

lemma dist_right {X : K} (A B : G.Cut (F X)) {Z : K} (h : G.rank (F Z) = 1) :
    dist (G.map (F.mul X Z).hom (G.wr A (F Z)))
      (G.map (F.mul X Z).hom (G.wr B (F Z))) ≤ dist A B := by
  rw [G.dist_eq, G.dist_eq]
  exact (add_le_add (G.gap_map ..) (G.gap_map ..)).trans (by
    rw [G.gap_wr, G.gap_wr, h, mul_one, mul_one])

end OAI.NumberTheory.Langlands.LatticeModifications.Palet

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Stove.Wire
open Filter Topology Supply Vacuum Dust
open scoped Ac

variable {s : Stove} {M : s.Press} {X Y : s.Wire}
variable {e : s.ι → ℝ}

def wr (X : s.Wire) (Z : s.K) : s.Wire where
  v := X.v ⊗ₒ Z
  a := X.a ⊗ₒ s.F Z
  b k := X.b k ⊗ₒ s.J k Z
  p := (s.F.mul X.v Z).inv ≫ₐ X.p ▷ₐ (s.F Z)
  q k := ((s.J k).mul X.v Z).inv ≫ₐ X.q k ▷ₐ (s.J k Z)

lemma Full.wr (h : X.Full) (Z) : (X.wr Z).Full :=
  ⟨(s.G.full_iso (IsoA.inv_isIso _)).seq (h.a.wr _),
   h.b.mono fun k hk => ((s.c k).full_iso (IsoA.inv_isIso _)).seq (hk.wr _)⟩

lemma Shows.wr (h : X.Shows M e) {Z : s.K}
    (hz : ∀ᶠ k in s.V.f, (s.c k).rank (s.J k Z) = 1) :
    (X.wr Z).Shows M e := by
  obtain ⟨t,v,d⟩ := h
  have r := v.wr (s.D.comap _ (s.D.bot _)) Z
  rw [← s.G.ker_right] at r
  refine ⟨_,r,?_⟩
  filter_upwards [d,hz] with k z hk
  erw [(s.c k).ker_right (s.J k) (X.q k) Z]
  exact (div_le_div_of_nonneg_right ((s.c k).dist_right (s.J k) (t k) _ hk) (s.c k).pos.le).trans z

end OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Stove.Wire
