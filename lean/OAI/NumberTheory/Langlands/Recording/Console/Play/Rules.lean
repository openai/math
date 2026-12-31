module

public import OAI.NumberTheory.Langlands.Recording.Console.Half

/-! Matrix estimates and elementary rules. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Console

open scoped Ac

namespace Play

variable {I : Type} {C : Ac.{0}} [Tensor C]
variable [Abel C] [Measured C] [TensorMeasured C] [QLinear C]
    {m : Motion I C} {L δ : ℝ}
    {A : Room I C} (z : Play m L δ A)
include z

omit [QLinear C] in
theorem sum_bound {J : Type} [Fintype J] {f : J → A.End} {e : ℝ}
    (h : ∀ i, m.shear _ (f i) ≤ e) :
    m.shear _ (∑ i, f i) ≤ Nat.card J * e :=
  (z.sum _ _).trans <| (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h i)).trans_eq <|
    by simp [Nat.card_eq_fintype_card]

theorem before {f : A.End} (hf : Local f) (g : A.End) :
    m.shear _ (f ≫ₛ g) ≤ 16 * m.shear _ g := by
  simpa only [z.left hf,zero_add] using z.mul f g

theorem after (f : A.End) {g : A.End} (hg : Local g) :
    m.shear _ (f ≫ₛ g) ≤ 16 * m.shear _ f := by
  simpa only [z.left hg,add_zero] using z.mul f g

omit [TensorMeasured C] [QLinear C] in
theorem bit (r : Col A A) : m.shear _ (A.ofRight r) ≤ δ := z.good.bit _ _ z.pos

theorem knot_bound (l : Row A A) (r : Col A A) :
    m.shear _ (knot _ _ l r) ≤ 16 * δ := by
  have : knot _ _ l r = A.ofLeft l ≫ₛ A.ofRight r := by
    funext i j
    simp [knot,chain_apply,Room.ofLeft,Room.ofRight,tMap_seq_tMap]
  rw [this]
  exact (z.before ⟨l,rfl⟩ _).trans (by gcongr; exact z.bit _)

variable {J : Type} [Finite J] [Nonempty J] (s : Strip A J)

theorem assemble (f : s.rack.End) {e : ℝ}
    (h : ∀ r c, m.shear _ (s.cell f r c) ≤ e) :
    m.shear _ f ≤ (Nat.card J : ℝ)^2 * 16^2 * e := by
  let := Fintype.ofFinite J
  rw [show _^2 * 16^2 * e = (Nat.card J : ℝ) * (Nat.card J * (16^2 * e)) by ring]
  rw [← id_chain f, ← chain_id f, ← s.total, sum_chain]
  refine (z.rack s).sum_bound fun c => ?_
  rw [chain_sum,chain_sum]
  refine (z.rack s).sum_bound fun r => ?_
  have b : s.unit c c ≫ₛ f ≫ₛ s.unit r r =
      s.unit r c ≫ₛ s.repeatOn (s.cell f r c) := by
    simp only [Strip.unit,assoc,Strip.inc_repeat]
    simp only [Strip.cell,assoc]
  rw [b]
  refine ((z.rack s).before (s.local_unit ..) _).trans ?_
  rw [z.repeat_shear]
  linarith only [h r c,z.nonneg (s.cell f r c)]

theorem cell_bound (f : s.rack.End) (r c) :
    m.shear _ (s.cell f r c) ≤ Nat.card J * 16^2 * m.shear _ f := by
  let := Fintype.ofFinite J
  rw [← z.repeat_shear s, ← id_chain (s.repeatOn _), ← s.total, sum_chain,mul_assoc]
  refine (z.rack s).sum_bound fun k => ?_
  have b : s.unit k k ≫ₛ s.repeatOn (s.cell f r c) =
      s.unit c k ≫ₛ f ≫ₛ s.unit k r := by
    simp only [Strip.unit,assoc,Strip.inc_repeat]
    simp only [Strip.cell,assoc]
  rw [b]
  refine ((z.rack s).before (s.local_unit ..) _).trans ?_
  linarith only [(z.rack s).after f (s.local_unit k r)]

theorem rules : m.Rules A where
  nonneg := z.nonneg
  zero := z.zero
  neg := z.neg
  add := z.add
  smul := z.smul
  left l := z.left ⟨l,rfl⟩
  thenDo := z.mul
  boost b f pos := z.patch_shear (plug b) pos f
  involution _ := z.involution
  assemble p := z.assemble ⟨p⟩
  entry p := z.cell_bound ⟨p⟩

end Play

end OAI.NumberTheory.Langlands.Recording.Console
