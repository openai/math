module

public import OAI.NumberTheory.Langlands.Amplifier
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.RankPP.Transport
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-!
# Installing responses

A chartwise wire command using one more battery: projective responses
can be promoted to larger charts, preserving response ranks in any
mass-compatible system.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.PackOn

open scoped Ac

variable {N : Ac} [Tensor N] {S : Store} {B : ChartBook S} {i j k : B.Chart}
    (K : PackOn B N) (h : B.Split j i k)
    {X Y W Z : N} (e : IsoA (K.bat j) (Z ⊗ₒ W))

private def rcvIso (h : B.Split j i k) (e : IsoA (K.bat j) (Z ⊗ₒ W)) (X : N) :
    IsoA (K.bat k ⊗ₒ X) (((K.bat i ⊗ₒ X) ⊗ₒ W) ⊗ₒ Z) :=
  (K.prepend h X).symm.trans ((tBraid ..).trans
    (((tLeft _).iso (e.trans (tBraid ..))).trans (tAssoc ..).symm))

private theorem via (P : WireSys N) (p : P.pred (K.bat i ⊗ₒ X)) :
    P.map (K.rcvIso h e X).hom (K.install P h p) =
      P.ten.cyl Z (P.ten.cyl W p) := by
  apply (P.toPP.iso (tAssoc ..)).injective
  change P.map (tAssoc ..).hom _ = P.map (tAssoc ..).hom _
  rw [P.ten.cyl_assoc, ← P.ten.cyl_iso (e.trans (tBraid ..)) p,
        install, TensorPP.lcyl, ← P.toPP.map_seq, ← P.toPP.map_seq, ← P.toPP.map_seq]
  rw [show (K.rcvIso h e X).hom = (K.prepend h X).inv ≫ₐ
      (tBraid ..).hom ≫ₐ _ ◁ₐ (e.trans (tBraid ..)).hom ≫ₐ (tAssoc ..).inv by rfl]
  congr 1
  simp only [Mor.seq_assoc]
  rw [← Mor.seq_assoc (K.prepend ..).hom, IsoA.hom_inv, Mor.aid_seq]
  strings

public section

def respond (h : B.Split j i k) (e : IsoA (K.bat j) (Z ⊗ₒ W))
    (f : Mor ((K.bat i ⊗ₒ X) ⊗ₒ W) ((K.bat i ⊗ₒ Y) ⊗ₒ W)) :
    Mor (K.bat k ⊗ₒ X) (K.bat k ⊗ₒ Y) :=
  (K.rcvIso h e X).hom ≫ₐ f ▷ₐ Z ≫ₐ (K.rcvIso h e Y).inv

theorem respond_rank (P : WireSys N) (s : K.Small P.mass) (w : P.mass W = 1)
    (f : Mor ((K.bat i ⊗ₒ X) ⊗ₒ W) ((K.bat i ⊗ₒ Y) ⊗ₒ W))
    (p : P.pred (K.bat i ⊗ₒ X)) :
    rk (P.map (K.respond h e f) (K.install P h p)) =
      rk (P.map f (P.ten.cyl W p)) := by
  have mz := P.mass_iso e
  rw [s, P.mass_tensor, w, mul_one] at mz
  rw [respond, P.toPP.map_seq, P.toPP.map_seq, K.via, ← P.ten.cyl_map]
  refine (P.rk_map_hom (K.rcvIso ..).symm _).trans ?_
  rw [P.rk_cyl, ← mz, mul_one]

theorem exists_split_covers (m : N → ℝ) (c : K.Cofinal m) (w : m W = 1) (i : B.Chart) :
    ∃ j k, B.Split j i k ∧ K.Covers j W := by
  obtain ⟨l, hl⟩ := c W w
  obtain ⟨j, hj, dj⟩ := K.covers_bank hl (S.bank_top.sdiff (B.tiny i))
  obtain ⟨k, hk⟩ := B.exists_split (disjoint_sdiff_self_left.mono_left hj)
  exact ⟨j, k, hk, dj⟩

end
end OAI.NumberTheory.Langlands.PackOn
