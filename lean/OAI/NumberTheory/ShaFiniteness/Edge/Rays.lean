module

public import OAI.NumberTheory.ShaFiniteness.Edge.Packet
public import OAI.NumberTheory.ShaFiniteness.Flags.ScaledRead

/-!
# Cell readings for the edge star
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Edge

open OAI.NumberTheory.HeckeWeil.AR ProbabilityTheory

abbrev Dir (u : Param) := Fin u.d → ℤ
abbrev Key (u : Param) := Fin u.d → u.Γ

variable {u : Param} {X : Type*} [Flags X]
  (m : Meter X) (p : Packet u) (q : Key u) (e : Dir u)

/-- Tag paired with the digit. -/
def joint (w : TapeBits) := (p.tag q e w, p.b w)

lemma balanced : Balanced (joint p q e) := (p.balanced_retag q e).snd

lemma joint_dep : DependsOn (joint p q e) p.bits :=
  (p.tag_dep q e).prod (p.b.dep.mono p.b_subset)

/-- Code compressing directions to the small alphabet at each cell. -/
def code : u.Γ := ∑ i, e i • q i

lemma tag_code (w) :
    p.tag q e w = p.tag q 0 w + (p.b w : ℤ) • code q e := by
  simp only [Packet.tag, tag, Pi.zero_apply, mul_zero, add_zero, add_smul, mul_smul,
    Finset.sum_add_distrib, code, Finset.smul_sum]
  abel

lemma tag_base : DependsOn (p.tag q 0) p.m.bits := by
  intro x y h
  simp [Packet.tag, tag, p.m.dep h]

def root := m.f u (joint p q 0)

def point := m.f u (p.tag q e)

def bit := m.f u p.b

def cell : Option u.Γ → X
  | none => root m p q
  | some c => point m p q (Function.invFun (code q) c)

lemma point_ch : m.Ch p.bits (point m p q e) :=
  m.ch_f u (p.balanced_tag q e) (p.tag_dep q e)

lemma base_ch : m.Ch p.m.bits (point m p q 0) :=
  m.ch_f u (p.balanced_tag q 0) (tag_base p q)

lemma bit_ch : m.Ch p.b.bits (bit m p) :=
  m.ch_f u p.b.balanced p.b.dep

lemma cell_ch : ∀ c, m.Ch p.bits (cell m p q c)
  | none => m.ch_f u (balanced ..) (joint_dep ..)
  | some _ => point_ch ..

lemma cell_center (c) : len (cell m p q c) = 0 := by
  cases c <;> exact m.len_f ..

lemma cell_code : cell m p q (some (code q e)) = point m p q e := by
  rw [cell, point, point]
  refine congrArg (m.f u) (funext fun w => ?_)
  rw [tag_code _ _ e, tag_code, Function.apply_invFun_apply (f := code q)]

/-- The root can equivalently be formed from any direction.
No translation or wrap error needed -- the pair of readings gives exactly the
same partition of tape outcomes. -/
lemma split : root m p q = cadd (point m p q e) (bit m p) := by
  have eq := m.f_congr u (balanced p q 0) (balanced p q e) (fun x y => by
    rw [joint, joint, joint, joint, tag_code p q e x, tag_code p q e y]
    simp only [Prod.mk.injEq, and_congr_left_iff]
    intro h; rw [h, add_left_inj])
  exact eq.trans (m.f_prod u (balanced ..))

lemma bit_size (hn : rate X = 1) : size (bit m p) = 1 := by
  apply (sq_eq_sq₀ (size_nonneg _) zero_le_one).mp
  rw [bit, m.size_f_sq u p.b.balanced, hn, one_mul, one_pow, Nat.card_fin]
  exact div_self u.h_pos.ne'

lemma bit_law (hn : rate X = 1) : displ 0 (bit m p) = gaussianReal 0 1 := by
  rw [bit, m.law_f u p.b.balanced, hn, ENNReal.ofReal_one, one_smul, Nat.card_fin,
    show Real.log u.r = u.h from rfl, div_self u.h_pos.ne', Real.toNNReal_one]

lemma cell_law (hn : rate X = 1) (c) :
    ∃ V : NNReal, (V:ℝ) ≤ u.P ∧ displ 0 (cell m p q c) = gaussianReal 0 V := by
  cases c with
  | some _ =>
    rw [cell, point, m.law_f u (p.balanced_tag ..), hn, ENNReal.ofReal_one, one_smul]
    refine ⟨_, ?_, rfl⟩
    change ((u.g/u.h).toNNReal:ℝ) ≤ _
    rw [Real.coe_toNNReal _ (by money)]
    money
  | none =>
    rw [cell, root, m.law_f u (balanced ..), hn, ENNReal.ofReal_one, one_smul, Nat.card_prod,
      Nat.card_fin, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast (Nat.card_pos (α := u.Γ)).ne')
        (by exact_mod_cast u.r_pos.ne')]
    refine ⟨_, ?_, rfl⟩
    change (((u.g + u.h)/u.h).toNNReal:ℝ) ≤ _
    rw [Real.coe_toNNReal _ (by money)]
    money

lemma displ_add_left [ScoreTheory X] (x y : X) :
    displ x (cadd x y) = displ 0 y := by
  obtain ⟨_, h, hx, hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ, law⟩ := h.scores
  have e := law.map_diff hx (h.flat.cadd_mem hx hy)
  have f := law.map_eval hy
  rw [ENNReal.ofReal_one, one_smul] at e f
  rw [← e, ← f]
  refine MeasureTheory.Measure.map_congr ((law.ae_cadd hx hy).mono fun ω hw => ?_)
  dsimp only
  rw [hw, add_sub_cancel_left]

lemma point_diff [ScoreTheory X] [LawTheory X] (hn : rate X = 1) :
    displ (root m p q) (point m p q e) = gaussianReal 0 1 := by
  rw [← displ_rev, split m p q e, displ_add_left, bit_law _ _ hn, gaussianReal_map_neg, neg_zero]

lemma cell_diff [ScoreTheory X] [LawTheory X] (hn : rate X = 1) (c) :
    displ (cell m p q none) (cell m p q (some c)) = gaussianReal 0 1 :=
  point_diff m p q _ hn

end OAI.NumberTheory.ShaFiniteness.Edge
