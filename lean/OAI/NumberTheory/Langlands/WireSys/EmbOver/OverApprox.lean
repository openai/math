module

public import OAI.NumberTheory.Langlands.WireSys.PullSub
public import OAI.NumberTheory.Langlands.WireSys.PullAttained
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-!
# Approximation across a wire change
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac


variable {C D : Ac} [Tensor C] [Tensor D]
  {S : WireSys C} {T : WireSys D} {F : TFun C D}
  (f : S.EmbOver F T) (V : T.Sub) {X : C}

theorem EmbOver.approx_of_comap {p : S.pred X} (h : (f.comap V).Approx p) :
    V.Approx (f p) := by
  intro ε he
  obtain ⟨Y,q,pos,hq,hp⟩ := h ε he
  refine ⟨F Y,f.pair _ _ q, ?_, V.map _ hq, ?_⟩
  · rwa [← f.mass_eq]
  · rwa [← f.mass_eq, ← f.pair_cyl, f.dist_pair]

theorem EmbOver.approx_comap_iff
    (amp : ∀ A, ∃ B Y, T.mass B = 1 ∧ Nonempty (IsoA (A ⊗ₒ B) (F Y)))
    (surj : ∀ {Y : C} (q : T.pred (F Y)), V.mem q → ∃ p, f p = q)
    (p : S.pred X) :
    (f.comap V).Approx p ↔ V.Approx (f p) := by
  refine ⟨f.approx_of_comap V, fun h ε he => ?_⟩
  obtain ⟨A,q,pos,hq,hp⟩ := h ε he
  obtain ⟨B,Y,hB,⟨e⟩⟩ := amp A
  let i := (IsoA.refl (F X)).tensor e
  obtain ⟨r,rdef⟩ := surj (T.map (F.mul X Y).hom
    (T.map i.hom (T.ten.cyl12 B q))) (V.map _ (V.map _ (V.map _ (V.cyl _ hq))))
  have mass : S.mass Y = T.mass A := by
    rw [f.mass_eq, ← T.mass_iso e, T.mass_tensor, hB, mul_one]
  refine ⟨Y,r,mass.symm ▸ pos,?_,?_⟩
  · rw [mem_comap, rdef]
    exact V.map _ (V.map _ (V.map _ (V.cyl _ hq)))
  · have ci (x) : T.map i.hom (T.ten.cyl12 B (T.ten.cyl A x)) = T.ten.cyl (F Y) x := by
      rw [TensorPP.cyl12, T.ten.cyl_assoc]
      exact T.ten.cyl_iso e x
    rwa [mass, ← f.dist_app, rdef, f.app_cyl, T.dist_map_hom,
      ← ci, T.dist_map_hom, T.dist_cyl12, hB, mul_one]

end OAI.NumberTheory.Langlands.WireSys
