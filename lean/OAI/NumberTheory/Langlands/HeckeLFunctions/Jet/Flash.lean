module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Pad
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationAPI
import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Move
import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Device.Box
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Paint.PaintCost
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.GraphRat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityTensor
import OAI.NumberTheory.Langlands.ED.Pairing

/-!
# Padding invariance
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open FundamentalCurve

open scoped Ac
open ED ArithmeticIntersections Arith Scope
variable [Division]
  {C : Ac.{0}} [Tensor C] {U S : Scope C}
  {k : Type} [Field k] [Algebra K0 k] {k₀ : Scalars C k}
  {R R₁ R₂ : Arith} {P : U.Paint R} {P₁ : S.Paint R₁} {P₂ : S.Paint R₂}
  {d : ℕ} {X Y : C}

variable {ι : Type} [Fintype ι] {B : Type} [CommRing B] [Algebra k B]
  (a : Device P X ι) (q : Key k₀ B U X)

omit [Division] [Algebra K0 k] in
lemma padded (b : B) :
    (q.pad Y).action P b = (R.gen.iso (P.F.mul X Y)).inv ≫ₐ
      q.action P b ▷ₐ (P.bundle Y).gen ≫ₐ (R.gen.iso (P.F.mul X Y)).hom := by
  rw [← P.mul_eq]
  have h : q.action P b ▷ₐ (P.bundle Y).gen ≫ₐ (P.mul X Y).hom =
      (P.mul X Y).hom ≫ₐ (q.pad Y).action P b :=
    (P.eval.mul_nat_right (q.op b) (U.i Y))
  rw [h, ← Mor.seq_assoc, IsoA.inv_hom, Mor.aid_seq]

variable {a q}

lemma mount_pad {p : Framed k ι B} (h : a.Mounts q p) (hy : 0 < brank (P.F Y)) :
    (a.pad Y).Mounts (q.pad Y) p where
  horiz := h.horiz.spect (ink_valid ..) hy
  based := (Device.based_iff _).mpr
    ((((Device.based_iff a).mp h.based).tensor (P.bundle Y).rat_aid).seq (Bundle.rat_map ..))
  reads {W V} f := by
    rw [padded, ← h.reads, Gauge.op, Gauge.op]
    have hm : R.gen.map ((a.pad Y).A.map f) = R.gen.map (a.A.map f) ▷ₐ (P.bundle Y).gen := by
      rw [← Mor.aid_seq (R.gen.map _), ← Mor.seq_aid (_ ▷ₐ _)]
      exact (R.genT.mul_nat_right (a.A.map f) (P.F Y)).symm
    rw [hm, wr_seq, wr_seq]
    simp only [Device.pad, IsoA.trans, Mor.seq_assoc]; rfl

section
variable (hn : NeutralObj (P.bundle Y).obj)
  (hm : brank (P.F Y) = 1) (s : Shoot k₀ P d)
include hn hm

lemma degree_pad W : bdeg ((s.pad Y).a.A W) = bdeg (s.a.A W) := by
  change bdeg (s.a.A W ⊗ₒ P.F Y) = _
  rw [bdeg_tensor, show bdeg (P.F Y) = 0 from hn.1, hm, mul_zero, mul_one, zero_add]

variable [Compatible R] [DeviationAPI]

lemma cap_pad W w :
    R.capacity w (R.obj ((s.pad Y).a.A W)) = R.capacity w (R.obj (s.a.A W)) := by
  change R.capacity w (R.obj (s.a.A W) ⊗ₒ (P.bundle Y).obj) = _
  rw [hn.capacity_tensor_left]
  change _ * R.rk (R.obj (P.F Y)) = _
  rw [rk_obj, hm, mul_one]

lemma blur_pad (A : StampDiag d R) (m n) :
    blur A (s.pad Y).a.A m n = blur A s.a.A m n := by
  simp only [blur, exposure, flare, cap_pad hn hm, degree_pad hn hm]

lemma lit_pad (hs : s.Lit) : (s.pad Y).Lit where
  mass := by
    change U.sys.mass (s.X ⊗ₒ Y) = _
    rw [U.sys.mass_tensor, hs.mass, one_mul, ← bundle_mass P]
    exact hm
  many := hs.many
  mount := mount_pad hs.mount (hm.symm ▸ one_pos)
  live b := by
    change Bundle.Rat _ _ ((s.q.pad Y).action P b)
    erw [padded]
    exact (Bundle.rat_map ..).seq
      (((hs.live b).tensor (P.bundle Y).rat_aid).seq (Bundle.rat_map ..))
  bright := by
    obtain ⟨D, h⟩ := hs.bright
    refine ⟨D, (mount_pad hs.mount (hm.symm ▸ one_pos)).horiz, ?_, h.upper, h.zero, ?_⟩
    · change brank (s.a.A 0 ⊗ₒ P.F Y) = _
      rw [brank_tensor, hm, mul_one, h.rank]
    · intro W hW
      rw [cap_pad hn hm, degree_pad hn hm, h.cap W hW]

end

variable [Compatible R] [DeviationAPI] [Forms.Points k] [Forms.Points.FramesAPI k]
  {x : Port P P₁} {y : Port P P₂} {π : Iris R}

public theorem flashes (neutral : ∀ Y, NeutralObj (P.bundle Y).obj) (pad : FixedPad k₀ P π)
    (h : Snaps k₀ π x y) : Flashes k₀ π x y := by
  rintro d s t hs ht c ⟨Y, hy, hc⟩ B hp
  have hm : brank (P.F Y) = 1 := (bundle_mass ..).trans hy
  obtain ⟨f, i, hf, e, r⟩ := h s _ hs (lit_pad (neutral _) hm t ht) hc B hp
  rw [pad t ht Y hy] at hf
  refine ⟨f, i, hf, fun n hn => ?_, r⟩
  rw [← blur_pad (neutral _) hm t]
  exact e n hn

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
