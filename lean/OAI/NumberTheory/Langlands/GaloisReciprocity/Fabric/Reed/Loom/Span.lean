module

import OAI.NumberTheory.Langlands.WireSys.Continuity

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Warp
import OAI.NumberTheory.Langlands.WireSys.RankHom
import OAI.NumberTheory.Langlands.RankHomLimit

/-!
# Arbitrary spans of markings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

variable (w : NNReal) {ι : Type*}
open OrderDual

abbrev Skin (c : Backdrop T) (A : T.Atlas) [Loft A] {S : Static} (b : MountOp S B.R)
    (i : Alphabet) (w : ℝ) :=
  (c.seat A).Ecut (b.r.tile i) w

variable (u : ι → Skin c A b i w) (p : ι → (duo T).pred (A.tapeWire w ⊗ₒ b.spark i))

private theorem complete' (T : Tower B) [House T] : T.unary.Complete where
  completeSpace _ := ((T.axis ()).isometry.isUniformInducing.completeSpace_congr
    (T.axis_surjective ())).mpr inferInstance

theorem span (h : ∀ a, L.Marked s w (p a) (u a)) :
    L.Marked s w (⨅ a, p a) (⨆ a, u a) := by
  have := complete' T
  choose d hd hu using h
  refine ⟨⨅ a, d a, ?_, ?_⟩
  · simp_rw [hd]
    exact (((T.axis (L.r s).x).rankHom _).map_iInf d).symm
  · simp_rw [hu]
    apply ofDual.injective
    rw [ofDual_iSup]
    exact ((T.D.sub.incl.rankHom (A.tapeWire w ⊗ₒ b.spark i)).map_iInf
      (M := ((c.seat A).ET (b.r.tile i) w).Cut) d).symm

theorem intersect (h : ∀ a, L.Marked s w (p a) (u a)) :
    L.Marked s w (⨆ a, p a) (⨅ a, u a) := by
  have := complete' T
  choose d hd hu using h
  refine ⟨⨆ a, d a, ?_, ?_⟩
  · simp_rw [hd]
    exact (((T.axis (L.r s).x).rankHom _).map_iSup d).symm
  · simp_rw [hu]
    apply ofDual.injective
    rw [ofDual_iInf]
    exact ((T.D.sub.incl.rankHom (A.tapeWire w ⊗ₒ b.spark i)).map_iSup
      (M := ((c.seat A).ET (b.r.tile i) w).Cut) d).symm

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
