module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Piece.Cut

/-!
# Fees and remainders
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

open Supply Vacuum Dust Easel Filter

open Finset

namespace Piece
variable {S : Scheme} {d : Draft} {T : Tray} {R : ℝ} {A : Tokens} {z : Cell Badge} {x : Badge}
  (p : Piece S d T R A z x)

lemma net_eq (S : Scheme) (z : Cell Badge) :
    net S z = ((S.width z.A - S.debit z.G : ℚ) : ℝ) := by
  simp [net,Scheme.tune,Strings.Tuning.debt,Strings.Tuning.cost,Scheme.debit]

include p

lemma toll {X : Badges} (n : z.G.Nonempty)
    (a : mandatory S d A z x ⊆ X) (b : X ⊆ z.A)
    (v : 0 < net S ⟨X,z.G⟩) : Toll S T ⟨X,z.G⟩ := by
  have g {Y : Badges} (m : Y ∈ z.G) : S.Stroke Y :=
    Scheme.grain_stroke (p.grains ▸ m)
  have s : S.Stroke X := by
    refine ⟨?_,fun y k => p.stroke.2 y (b k)⟩
    obtain ⟨_,m⟩ := n
    obtain ⟨_,k⟩ := (g m).1
    obtain ⟨_,r,_⟩ := p.outruns a m _ k
    exact ⟨_,r⟩
  exact {
    base := s.unary (b.trans p.fit.sub)
    slots := S.face_slots
    width_base := s.width_eq
    grains := n
    each _ m := (g m).unary (mem_powerset.mp (p.fit.grains m))
    width_grains _ m := (g m).width_eq
    lags _ m := p.outruns a m
    disj _ m := (p.fit.apart m).mono_left b
    pairs := by
      change (z.G : Set Badges).Pairwise _
      rw [p.grains]
      exact Scheme.grain_pairwise
    grain_pos _ m := (g m).pos
    surplus := sub_pos.mp v
  }

lemma remains {X : Badges} (b : X ⊆ z.A.erase x) :
    x ∈ z.A \ X := mem_sdiff.mpr ⟨p.first.mem,fun m => (mem_erase.mp (b m)).1 rfl⟩

lemma appends {X : Badges} (b : X ⊆ z.A.erase x) :
    (T.shelf S.face).Appends S.face ⟨X,z.G⟩ (z.A \ X) := by
  refine ⟨sdiff_disjoint, fun _ m => (p.fit.apart m).mono_left sdiff_subset, ?_, ?_⟩
  · intro y m
    obtain ⟨n,k⟩ := mem_erase.mp (b m)
    refine ⟨x,p.remains b,?_, p.first.wins _ k n⟩
    exact congrArg Prod.fst ((p.stroke.2 _ k).trans (p.stroke.2 _ p.first.mem).symm)
  · exact (image_subset_image sdiff_subset).trans p.stroke.face

lemma fits {X : Badges} (b : X ⊆ z.A) : Cell.Fits ⟨X,z.G⟩ T.badges :=
  ⟨b.trans p.fit.sub,p.fit.grains,fun m => (p.fit.apart m).mono_left b⟩

lemma stroke_of {Y : Badges} (b : Y ⊆ z.A) (k : x ∈ Y) : S.Stroke Y :=
  ⟨⟨_,k⟩,fun y m => p.stroke.2 y (b m)⟩

lemma unit {Y : Badges} (b : Y ⊆ z.A) (k : x ∈ Y) {r : RateCard} (s : r.Sorted T) :
    r.unit Y = r.rate x := by
  rw [RateCard.unit,(p.stroke_of b k).slots,prod_singleton]
  exact s.top (b.trans p.fit.sub) k (congrArg Prod.fst (p.stroke.2 _ p.first.mem))
    (fun _ m _ => p.first.wins _ (b m))

end Piece
end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
