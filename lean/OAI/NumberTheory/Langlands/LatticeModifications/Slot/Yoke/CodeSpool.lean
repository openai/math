module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Yoke.Weft

/-!
# The section code supplies a spool
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot


open scoped Ac
open FundamentalCurve WireSys

namespace Yoke

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {J : Type} [Finite J] {i y : J} {X : B.R.N} {L : T.Lock}
variable (h : Yoke i y)

variable [HaveDiagLength] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
  [T.ProductLaws]
variable (A : T.Atlas) [A.Valid] {w : NNReal}
local notation "ker" => Arc.kernel (A.arc y i)

include h

open Finset

theorem code_spool {ε c : ℝ} {u : (T.prod J).pred (X ⊗ₒ A.tapeWire w)}
    {x : (L.prod J).pred X}
    (code : A.IsCode y i ((L.prodSub J).incl x) ε c w u)
    (d : Dot y x c) (z : T.Z) {r} (hr : Spaced r)
    {n : ℕ} (hn : 0 < n) (hw : (w : ℝ) = n * d.f.mass) :
    Nonempty (Spool ((h.fold L z).sp x) (fun j => (h.fold L (r j)).sp x) ε) := by
  let f k := min k n • d.f
  have mono : Monotone f := fun _ _ he =>
    nsmul_le_nsmul_left d.f.nonneg (min_le_min_right n he)
  have mass (k) : (f k).mass = ((min k n : ℕ) : ℝ) * d.f.mass :=
    (Profile.mass_nsmul ..).trans (nsmul_eq_mul ..)
  have full : (f n).mass = w := by rw [mass,min_self,hw]
  have fit (k) : (f k).mass ≤ w := by
    rw [mass,hw]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right k n) d.pos.le
  let g j := (f j).right z
  have gf (j) : (g j).mass ≤ w := ((f j).mass_right z).le.trans (fit j)
  have base : g 0 = 0 := by simp [g,f,Profile.right_zero]
  have sf : d.f.mass ≤ w := by
    rw [hw]
    exact le_mul_of_one_le_left d.pos.le (by exact_mod_cast hn)
  have single (j) := (d.f.mass_right (r j)).le.trans sf
  have mp := mul_pos A.tapeValid.mult_pos d.pos
  refine has_spool_lift (landing L i) _ _ _ hn mp
    (fun j => ker w (g j)) (fun j => ker w (d.f.right (r j))) u
    (fun j => h.kernel_mem A (gf j) ((d.fixed.nsmul _).right z))
    (fun j => h.kernel_mem A (single j) (d.fixed.right (r j)))
    (h.code_mem A code) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (fun j _ => h.code_far A code d (r j) sf)
  · rw [base, h.kernel_zero]
  · intro k j hkj
    exact h.kernel_le A (gf j) (Profile.right_mono _ (mono hkj))
  · exact h.kernel_full A (((f n).mass_right z).trans full)
  · intro j hj
    rw [h.kernel_rk A (gf j), h.kernel_rk A (gf (j + 1))]
    simp only [g, Profile.mass_right, mass, min_eq_left hj.le,
      min_eq_left (show j + 1 ≤ n from hj), Nat.cast_add, Nat.cast_one]
    ring
  · intro j _
    have zero : (0 : Profile T.K).mass ≤ w := by simp
    rw [h.kernel_rk A (single j), ← h.kernel_zero A, h.kernel_rk A zero,
      Profile.mass_right, Profile.mass_zero]
    ring
  · have bm := bead_mass d hr (range n)
    rw [card_range, ← hw] at bm
    exact (h.kernel_fin_union A _ _ bm.le).symm.trans (h.kernel_full A bm)
  · rw [Emb.rk_app, Spec.rk_sp]
    have hi := code.rank
    rw [hw, Emb.rk_app] at hi
    convert hi using 1
    ring
  · intro j hj
    refine h.code_read A code d z (f j) (f (j+1)) (mono j.le_succ) ?_ (fit _)
    simp only [f, min_eq_left hj.le, min_eq_left (show j + 1 ≤ n from hj), add_smul, one_smul]
    ext t
    rw [Profile.sub_apply, Profile.add_apply, add_sub_cancel_left,
      sup_eq_left.mpr (Profile.nonneg_apply ..)]


open Filter

include A

theorem has_spool (x : (L.prod J).pred X)
    (ε : ℝ) (he : 0 < ε) (z : T.Z) {r} (hr : Spaced r) :
    Nonempty (Spool ((h.fold L z).sp x) (fun j => (h.fold L (r j)).sp x) ε) := by
  obtain ⟨c,hc,build⟩ := A.sectionTape h.ne ((L.prodSub J).incl x) ε he
  obtain ⟨d⟩ := dot_nonempty y x hc
  let w : ℕ → NNReal := fun n => ⟨n * d.f.mass, mul_nonneg (Nat.cast_nonneg _) d.pos.le⟩
  have wt : Tendsto w atTop atTop :=
    NNReal.tendsto_coe_atTop.mp
      (tendsto_natCast_atTop_atTop.atTop_mul_const d.pos)
  obtain ⟨n,hn,u,code⟩ := ((eventually_gt_atTop 0).and (wt.eventually build)).exists
  exact h.code_spool A code d z hr hn rfl

end Yoke
end OAI.NumberTheory.Langlands.LatticeModifications.Slot
