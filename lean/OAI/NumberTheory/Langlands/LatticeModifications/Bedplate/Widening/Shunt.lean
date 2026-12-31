module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Square
import OAI.NumberTheory.Langlands.TriCat.CuffCut
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Carrying one generator across a widening
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Widening

open CategoryTheory DG TriCat Graph Widen

variable {ι : Type} {L : Lab ι} {G : Graph} {S T : Bedplate L G}
    {r s : ℝ} {θ : S.C ⟶ T.C} {q : T.gen ⟶ S.gen.post θ.h}
    {F : S.C.triCat ⥤ S.C.triCat}
    {H : T.C.triCat ⥤ T.C.triCat}
variable {i j k : G.Obj}
local notation "Y" => S.gen.post θ.h

lemma shunt (h : S.Widening T r θ) (a : Pinned q)
    (f : TriCat.Exact F)
    (g : TriCat.Exact H)
    (u : F.obj (S.gen.obj i) ≅ S.gen.obj j)
    (v : H.obj (T.gen.obj i) ≅ T.gen.obj j)
    (loop : ∀ e : G.edge i i, ∃ d : G.edge j j,
      F.map (S.gen.map e) ≫ u.hom = u.hom ≫ S.gen.map d ∧
      H.map (T.gen.map e) ≫ v.hom = v.hom ≫ T.gen.map d)
    (p : ∀ ⦃z⦄, z ∈ L.tube → ∀ X, (S.price z).Z (F.obj X) = s * (S.price z).Z X)
    (w : ∀ ⦃z⦄, z ∈ L.tube → ∀ X, (T.price z).Z (H.obj X) = s * (T.price z).Z X) :
    ∃ b : H.obj ((Y).obj i) ≅ (Y).obj j,
      H.map (q.app i) ≫ b.hom = v.hom ≫ q.app j := by
  obtain ⟨z, hz, t, hj, _⟩ := h.narrow j j
  obtain ⟨e, c⟩ := a i
  apply (c.map g).desc_iso ((CuffChain.iso v).comp (a.banding j))
    ⟨(T.price z).high_iso hj.1 v.symm, (T.price z).low_iso hj.2 v.symm⟩
  · change _ = (T.price z).Z (θ.obj (S.gen.obj j))
    rw [w hz]
    change _ * (T.price z).Z (θ.obj (S.gen.obj i)) = _
    rw [(h.shows hz).charge, (h.shows hz).charge, ← (S.price z).Z_iso u, p hz,
      mul_left_comm]
  · obtain ⟨d, l, m⟩ := loop e
    rw [h.kill c, f.map_zero, Limits.zero_comp] at l
    have hd : S.gen.map d = 0 := (cancel_epi u.hom).mp (l.symm.trans (by simp))
    have hy : (Y).map d = 0 := by
      change θ.h.map (S.gen.map d) = _
      rw [hd, θ.exact.map_zero]
    rw [← Category.assoc, m, Category.assoc, q.naturality, hy]
    simp

lemma shunt_cancel (h : S.Widening T r θ) (a : Pinned q)
    (g : TriCat.Exact H)
    (v : H.obj (T.gen.obj i) ≅ T.gen.obj j)
    {f f' : H.obj ((Y).obj i) ⟶ (Y).obj k}
    (hf : H.map (q.app i) ≫ f = H.map (q.app i) ≫ f') : f = f' := by
  obtain ⟨z, _, t, hj, hk⟩ := h.narrow j k
  exact ((a.banding i).map g).cancel ((T.price z).high_iso hj.1 v.symm)
    ((a.banding k).low hk.2) hf

end OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Widening
