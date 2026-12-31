module

public import OAI.Optimization.Langlands.Thermal.Cash
public import OAI.NumberTheory.Langlands.Score.Concavity
public import OAI.NumberTheory.Langlands.RankHomGrid

/-!
# Shrinking the prediction loss
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators
universe u

namespace OAI.Optimization.Langlands.Thermal

open NumberTheory.Langlands

variable {C : Climate}
variable {P : Probe C} {W : Lens C} {c d : ℝ} {T T' : Score P.L}

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] {F G : Score L}

theorem norm_combo (h : F.L2) (k : G.L2) {a b} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b=1) :
    (F.scale a + G.scale b).pair (F.scale a + G.scale b) ≤
      a * F.pair F + b * G.pair G - (a*b) * F.d2 G^2 := by
  simpa only [Score.d2_zero_sq] using
    Score.d2_sq_combo_le h k Score.bounded_zero.l2 ha hb hab

theorem shift_short (C : Climate) (h : F.L2) (k : G.L2)
    (hF : F.d2 0 ≤ C.p) (hG : G.d2 0 ≤ C.p) :
    (F.scale C.θ + G.scale C.r).d2 G ≤ C.θ * (2*C.p) := by
  have e : F.d2 G ≤ 2*C.p := by
    linarith [Score.d2_triangle h Score.bounded_zero.l2 k, G.d2_comm 0]
  apply le_trans _ (mul_le_mul_of_nonneg_left e C.θpos.le)
  apply le_of_sq_le_sq _ (mul_nonneg C.θpos.le (F.d2_nonneg G))
  apply (Score.d2_sq_combo_le h k k C.θpos.le C.rpos.le C.θr).trans_eq
  rw [G.d2_self]
  unfold Climate.r
  ring

theorem Probe.root_sq (P : Probe C) : P.root.pair P.root ≤ C.p^2 := by
  rw [← Score.d2_zero_sq]
  exact pow_le_pow_left₀ (P.root.d2_nonneg _) (P.small _) _

namespace Tail

variable (B : Tail P)

def loss (W : Lens C) := W.v.av (fun i => P.root.d2 (B.B i)^2)

def cross (W : Lens C) := W.v.av (fun i => (B.B i).pair P.root)

theorem loss_eq (W : Lens C) :
    B.loss W = P.root.pair P.root + B.energy W - 2 * B.cross W := by
  unfold loss energy cross
  simp_rw [Score.d2_sq P.mint.l2 (B.mint _).l2]
  rw [Votes.sub, Votes.add, Votes.const, Votes.mul]
  simp_rw [P.root.pair_comm (B.B _)]

theorem fade (W : Lens C) :
    B.inwards.energy W ≤ C.θ * P.root.pair P.root + C.r * B.energy W
      - (C.θ*C.r) * B.loss W := by
  have h := W.v.mono fun i => norm_combo P.mint.l2 (B.mint i).l2 C.θpos.le C.rpos.le C.θr
  rw [Votes.sub, Votes.add, Votes.const, Votes.mul, Votes.mul] at h
  exact h

end Tail

namespace Lens

variable (W : Lens C)

theorem plain (P : Probe C) : P.tail.energy W ≤ C.p^2 := by
  apply W.v.le
  intro i
  rw [← Score.d2_zero_sq]
  exact pow_le_pow_left₀ (Score.d2_nonneg ..) (P.small _) _

theorem v_eq (P : Probe C) :
    W.v₂ P = C.θ * P.root.pair P.root + C.r * P.tail.energy W := by
  simp only [v₂, Tail.energy, Score.d2_zero_sq, W.av]
  rfl

theorem v_bound (P : Probe C) : W.v₂ P ≤ C.p^2 := by
  rw [W.v_eq]
  exact (add_le_add (mul_le_mul_of_nonneg_left P.root_sq C.θpos.le)
    (mul_le_mul_of_nonneg_left (W.plain P) C.rpos.le)).trans_eq (C.blend _)

theorem fade_bound (P : Probe C) : P.tail.inwards.energy W ≤ C.p^2 := by
  have h : 0 ≤ P.tail.loss W := W.v.ge fun _ => sq_nonneg _
  have k := P.tail.fade W
  rw [← W.v_eq] at k
  exact k.trans ((sub_le_self _ (mul_nonneg (mul_nonneg C.θpos.le C.rpos.le) h)).trans
    (W.v_bound P))

theorem deficit {x} (h : W.v₂ P ≤ x + C.r * C.θ * (1 + 2*C.ε)) :
    P.tail.inwards.energy W - x ≤ 3*C.ε := by
  have g : 1 - C.ε ≤ P.tail.loss W := W.v.ge P.lower
  have k := P.tail.fade W
  rw [← W.v_eq] at k
  have nn := mul_nonneg C.θpos.le C.rpos.le
  have l : C.θ*C.r ≤ 1 := (mul_le_of_le_one_right C.θpos.le C.rone.le).trans C.θone.le
  linarith [mul_le_mul_of_nonneg_left g nn, mul_le_mul_of_nonneg_right l C.εpos.le]

end Lens

namespace Pulse

variable (s : Pulse P W)

def anchor := s.e.mapScore P.root

theorem anchor_mint : Mint s.anchor :=
  ⟨W.norm, by simp [anchor, P.mint.mean], ((P.bounded none).mapScore s.e).l2⟩

theorem anchor_eq : s.anchor.pair s.anchor = P.root.pair P.root := by simp [anchor, s.unit]

theorem pair_anchor (hd : 0 < d) (B) :
    C.θ * P.root.pair P.root + C.r * B.cross W ≤ (s.read d B).pair s.anchor := by
  have u := (P.mint.layer P.mint).mul C.θ
  have v := (Pays.av W.v fun i => (B.mint i).layer P.mint).mul C.r
  apply (u.add v).mono ((s.mint hd B).layer s.anchor_mint)
  intro z
  have h := s.major hd B.legs (s.cheap (P.root.ge z))
  rw [s.value_rect hd] at h
  exact h

theorem pair_neighbor (hc : 0 < c) (cd : c ≤ d) (near : d*C.r < c) (B) :
    let R := s.read c B
    C.θ * s.anchor.pair R + C.r * R.pair R
      - C.θ * (B.inwards.energy W / 2 - R.pair R / 2) ≤ (s.read d B.inwards).pair R := by
  have h := s.mint hc B
  have u := (s.anchor_mint.layer h).mul C.θ
  have v := (h.layer h).mul C.r
  have l := ((B.inwards.pays W).sub h.pays).mul C.θ
  apply ((u.add v).sub l).mono ((s.mint (hc.trans_le cd) B.inwards).layer h)
  intro z
  rw [Tail.pile_eq, cash, add_sub_add_right_eq_sub]
  exact s.neighbor hc cd near B z

def twist (c) (B) := s.anchor.scale C.θ + (s.read c B).scale C.r

theorem twist_mint (hc : 0 < c) (B) : (s.twist c B).L2 :=
  (s.anchor_mint.l2.scale' _).add' ((s.mint hc B).l2.scale' _)

theorem shrink (hc : 0 < c) (cd : c ≤ d) (near : d*C.r < c) (B) :
    (s.twist c B).d2 (s.read d B.inwards)^2 ≤
      C.r * (B.inwards.energy W - (s.read c B).pair (s.read c B)) := by
  have hd := hc.trans_le cd
  have h := s.anchor_mint.l2
  have k := (s.mint hc B).l2
  have l := (s.mint hd B.inwards).l2
  apply (Score.d2_sq_combo_le h k l C.θpos.le C.rpos.le C.θr).trans
  rw [Score.d2_sq h l, Score.d2_sq k l, Score.d2_sq h k, s.anchor_eq,
      s.anchor.pair_comm (s.read ..), (s.read c _).pair_comm (s.read d _)]
  have g := (s.energy hd B.inwards).trans (B.inwards.fade W)
  rw [Tail.loss_eq] at g
  have u := mul_le_mul_of_nonneg_left (s.pair_anchor hd B.inwards) C.θpos.le
  have v := mul_le_mul_of_nonneg_left (s.pair_neighbor hc cd near B) C.rpos.le
  unfold Climate.r at g u v ⊢
  linarith only [g, u, v]

def pick (c) := s.read c P.tail

theorem pick_mint (hc : 0 < c) : Mint (s.pick c) := s.mint hc P.tail

theorem pick_small (hc : 0 < c) : (s.pick c).d2 0 ≤ C.p := by
  apply le_of_sq_le_sq _ C.ppos.le
  rw [Score.d2_zero_sq]
  exact (s.energy hc P.tail).trans (W.fade_bound P)

theorem untwist (hc : 0 < c) : (s.twist c P.tail).d2 (s.pick c) ≤ C.θ * (2*C.p) := by
  apply shift_short C s.anchor_mint.l2 (s.pick_mint hc).l2 _ (s.pick_small hc)
  apply le_of_sq_le_sq _ C.ppos.le
  rw [Score.d2_zero_sq, s.anchor_eq]
  exact P.root_sq

theorem almost (g : s.Good) (hc : 0 < c) (cd : c ≤ d) (near : d*C.r < c) :
    (s.twist c P.tail).d2 (s.read d P.tail.inwards)^2 ≤ 3*C.ε := by
  apply (s.shrink hc cd near P.tail).trans
  apply (mul_le_mul_of_nonneg_left (W.deficit (s.return_energy g hc)) C.rpos.le).trans
  exact mul_le_of_le_one_left (by linarith [C.εpos]) C.rone.le

end Pulse
end OAI.Optimization.Langlands.Thermal

