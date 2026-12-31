module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Price
import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair.Tour
import OAI.NumberTheory.Langlands.HasRank.Spanning

/-! Full signatures are available for free. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hasse
open AG

variable {p : ℕ} [Fact p.Prime] {b n D : ℕ}
    {A : Type} [CommRing A] [ZeroCast A p] [PerfectRing A p]
    {x : Pair p D n A} {s : Sig b n}

variable [IsLocalRing A] {v : A → ℝ}

private lemma coords {L M : Lat p n A} {r} (h : L.Down r M) :
    Nonempty (StepCoords r L M) := by
  have rank : HasRank A (L.Quot M) (Nat.card (Fin r)) := by
    rw [Nat.card_fin]; exact h.hasRank
  obtain ⟨b⟩ := rank.local_basis
  refine ⟨⟨b.equivFun.toLinearMap.comp (L.quot M),
    b.equivFun.surjective.comp (L.surjective_quot _), fun a => ?_⟩⟩
  change b.equivFun (L.quot M a) = 0 ↔ _
  rw [EmbeddingLike.map_eq_zero_iff]
  exact stepQuot_eq_zero (leg_p ..) h.smul_mem a

private lemma rebate {L M L' M' : Lat p n A} {r} (le : L ≤ M) (d : M.Down r M')
    (meet : ∀ x : L.sub, x.val ∈ M'.sub ↔ x.val ∈ L'.sub)
    (sup : M.sub = L.sub ⊔ M'.sub)
    (hv : v 1 = 0) : Nonempty (Bill r le L' M' v 0) := by
  let e := Submodule.inclusion (Lat.le_def.mp le)
  obtain ⟨y⟩ := coords d
  have onto : Function.Surjective (y.map.comp e) := by
    intro a
    obtain ⟨⟨z,hz⟩,rfl⟩ := y.surj a
    obtain ⟨x,hx,w,hw,rfl⟩ := Submodule.mem_sup.mp (sup ▸ hz)
    refine ⟨⟨x,hx⟩, ?_⟩
    let w' : M.sub := ⟨w,d.le hw⟩
    change y.map (e ⟨x,hx⟩) = y.map (e ⟨x,hx⟩ + w')
    rw [map_add,(y.ker w').mpr hw,add_zero]
  let src : StepCoords r L L' := ⟨_,onto,fun a => (y.ker _).trans (meet a)⟩
  refine ⟨⟨src,y,1,fun a => ?_,by simp,by simpa using hv⟩⟩
  rw [Matrix.one_mulVec]
  rfl

lemma Pair.HasSig.free (h : x.HasSig s) (hv : v 1 = 0) :
    ∃ r : x.Price s v, r.budget.normal = 0 := by
  obtain ⟨g,hg⟩ := h
  let z : s.Budget ((p:ℝ)^D) := ⟨fun _ _ => 0,fun _ _ => le_rfl,
    0, fun _ => le_rfl, fun _ => by simp⟩
  refine ⟨⟨g,z,fun i j => Classical.choice (rebate _ (g.U_step i j)
    (fun a => ⟨hg.meet_mem (Lat.le_def.mp (g.C_le_R _ _) a.2),
      fun h => Lat.le_def.mp (g.C_le _ _) h⟩) (hg i j) hv)⟩, ?_⟩
  exact mul_zero _

end OAI.NumberTheory.Langlands.LatticeModifications.Hasse

