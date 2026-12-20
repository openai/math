module

public import OAI.NumberTheory.RankCircuits.Torque.Rotor.Core

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Prism
open Assembly Pas NSA ScaleSeq Growth
open Igneous (pencilWidth pencilWidthN shearBase)

private lemma height_encode {S : Type} [Fintype S] {m} (R : Rail S m) {w : ℝ}
    (hw : 1 ≤ w) (hgap : ∀ s, |(R.gap s : ℝ)| ≤ m * Real.exp w) :
    zHeight R.encode ≤ 8*m*w := by
  apply zHeight_vary _ _ (by cash [hw])
  intro s
  apply le_trans (zHeight_le_of_entry (r := 2*m*(2+w)) (by cash [hw]) ?_)
  · have c : Fintype.card (Twin m) = 2*m := by simp [Twin]
    rw [c,Nat.cast_mul,Nat.cast_ofNat]
    cash [hw,Real.log_le_self (by positivity : (0:ℝ) ≤ 2*m)]
  · intro i j
    have h := R.encode_bound (by cash [hw]) hgap (R.strip.put s i)
      (R.strip.put (R.strip.put s i) j)
    rwa [Rail.encode,Port.vary_put,Port.get_put,R.gap_put] at h

namespace Rotor

variable {S : Obj.{0}} {m : ℕˢ} {D : Rotor S m} {t : ℝˢ}

abbrev span : ℕˢ := pencilWidthN*pencilWidthN
@[internal] def weight : ℤˢ := ★[k := span](denom k)

lemma weight_pos : 0 < weight := by
  unfold weight; standardize; exact denom_pos _

@[internal] def decode (D : Rotor S m) : zMat S :=
  ★[k := span](D.rail.decode k)

namespace Valid
variable (h : D.Valid t)
include h

lemma fits (s : D.Sized) : ★[k := span](D.rail.Fits k) := by
  have a (x : S) :
      (m:ℝˢ) ≤ |(D.gap x:ℝˢ)| ∧ |(D.gap x:ℝˢ)| + 2*m ≤ span := by
    have : (span:ℝˢ) = pencilWidth*pencilWidth := by
      unfold pencilWidth Q span; standardize; norm_cast
    trop [h.lower x,h.gap_load s x,s.vol]
  standardize with a; intro x
  specialize a x
  have e (z : ℤ) : |(z:ℝ)| = (z.natAbs:ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs,Int.cast_natCast]
  rw [e] at a
  exact_mod_cast a

variable [HIdx S]

lemma decode_encode (s : D.Sized) : D.decode * D.encode = weight • 1 := by
  have a := h.fits s
  standardize with a; exact Rail.decode_encode _ a

lemma encode_ht : zHt D.encode ≤ pencilWidth * (8*D.bill) := by
  have e : pencilWidth * (8*D.bill) = (std (8:ℝ))*m*D.w := by
    have : pencilWidth ≠ 0 := by trop
    have : std (8:ℝ) = 8 := by standardize; norm_num
    unfold bill; rw [this]; field_simp
  rw [e]
  have a := h.one
  have b := h.upper
  have hf : HFinite S := inferInstance
  standardize with a b hf
  let := Fintype.ofFinite S
  exact height_encode _ a b

lemma encode_load (s : D.Sized) : LoadsMat D.encode := by
  trop [h.encode_ht,h.bill_load s,zHt_nonneg D.encode]

omit [HIdx S] in
lemma ready (s : D.Sized) : Ready D.page D.gap := by
  refine ⟨s.vol,h.gap_load s,?_⟩
  standardize
  exact D.rail.stable.sub _

end Valid

end Rotor
end OAI.NumberTheory.RankCircuits.Prism
