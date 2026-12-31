module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.API
public import OAI.NumberTheory.Langlands.WeightMonodromy.PackLaw
public import OAI.NumberTheory.Langlands.FinPlace.PhaseValid

/-!
# Sparse incidence helper lemmas
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open Incidence Restr

variable {K F : GField} {r : Request K F}

namespace Restr

theorem Request.height_pos (r : Request K F) (v : r.V) : 0 < r.height v :=
  inv_pos.mpr v.val.toPlace.weight_pos

theorem Request.base_le_top (r : Request K F) (v : r.V) : r.base v ≤ r.top v :=
  le_add_of_nonneg_right (r.height_pos v).le

theorem Request.top_sub (r : Request K F) (v : r.V) : r.top v - r.base v = r.height v :=
  add_sub_cancel_left _ _

theorem Request.mul_sub (r : Request K F) (v : r.V) :
    r.world.n v * (r.top v - r.base v) = 1 := by
  rw [r.top_sub]
  exact mul_inv_cancel₀ v.val.toPlace.weight_pos.ne'

variable {C : Ac.{0}} [Abel C] [Measured C] {D : Diagram C r.V r.A K.G}

lemma Diagram.Valid.len_board (hd : D.Valid r.world) (v : r.V)
    {x} (hx : 0 ≤ width x) : len C (r.board D v x) = width x := by
  rw [Request.board, ((hd.basic v).slab hx).len (r.base_le_top v), ← mul_assoc,
    mul_comm _ (r.world.n v), r.mul_sub, one_mul]

lemma Diagram.Valid.sheetBase (hd : D.Valid r.world) {v}
    (hw : (D.loc v).Wild r.world v (r.place v).phaseData (r.world.n v)) :
    PlaceDiagram.SheetBase r.world v (D.loc v) (r.world.n v) (r.place v).phaseData :=
  ⟨(r.place v).phaseData_valid, (r.place v).phaseData_ultrametric,
    le_rfl, v.val.toPlace.weight_pos, hd.basic v, hw⟩

end Restr

namespace Sparse

variable {K₀ : GField} {ι : Type}

lemma saturated_refl (Q : Meshed K.G ι) : Saturated (K₁ := K) le_rfl Q := by
  intro a a' h
  rw [GField.res_refl] at h
  rw [show a = a' from h]

lemma groups_refl (Q : Meshed K.G ι) : Groups (K₁ := K) le_rfl Q id := by
  intro i j h h'
  rw [GField.res_refl] at h'
  exact Prod.ext h (Subtype.ext h')

variable [Fintype ι] {C : Ac} [Abel C] [Measured C] {D : Diagram C r.V r.A K.G}

theorem Works.stitch_full {bad v T M} {h₀ : K₀ ≤ K} {z} {Q : Meshed K.G ι}
    (hw : Works r D bad v T M h₀ le_rfl z Q)
    {g L} (hL : Basin r D v z.x T M h₀ le_rfl g L) (ban : Finset Nat.Primes) :
    L.Stitch (len C) ((D.loc v).slotLayout z Q (r.base v) (r.top v))
      (fun a i => Link bad ban le_rfl Q a i) (fee T z.H K₀ ban) := by
  simpa using hw.stitch hL (groups_refl _) ban

end Sparse

end OAI.NumberTheory.Langlands.WeightMonodromy
