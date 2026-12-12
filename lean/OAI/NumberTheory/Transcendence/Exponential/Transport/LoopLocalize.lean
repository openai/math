module

public import OAI.NumberTheory.Transcendence.Exponential.Transport.Drive
public import OAI.NumberTheory.Transcendence.Shared.AGL.Tile
import OAI.NumberTheory.Transcendence.MatrixApprox.Basic

/-!
# From short moves to localization in small tiles

At the terminal comparison, suppose each gate admits a model whose
blocks are linear combinations of actions by *short* matrices,
block-unitriangular of controlled integral size. They must send frame
to frame by left multiplication.

We apply a box tiling at finite level. By randomly right-shifting the
frames first we ensure that most inputs are interior for all short moves.
After erasing the exceptional columns, each block is now proportional to
the action by one specific short matrix. This is the stronger
`Panel.Localizes`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport.Loop

open Matrix MatrixApprox AGL.Tiling
open scoped Classical

/-- Rare under shifting the sample. -/
private lemma random {G H : Type} [Group G] [Finite G] [Finite H]
    (f : H → G) {a : ℕ} {p : G → Prop} (h : Rare a p) :
    ∃ g, Rare a (fun i => p (f i * g)) := by
  let := Fintype.ofFinite G
  let := Fintype.ofFinite H
  simp only [Rare, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_filter] at h ⊢
  by_contra! hc
  apply not_lt_of_ge _ (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun g _ => hc g))
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
  calc
    _ ≤ ∑ _ : H, Fintype.card G := Finset.sum_le_sum fun i _ => by
      simpa only [show (∑ g, if p (f i * g) then 1 else (0:ℕ)) =
        ∑ g, if p g then 1 else 0 from
        Equiv.sum_comp (Equiv.mulLeft (f i)) (fun g => if p g then 1 else 0)] using h
    _ ≤ _ := by simp [mul_comm]

variable {ℓ : Nat.Primes} {J H : Type} [DecidableEq J] [Fintype J]
  {S : Scale ℓ}

abbrev Grade := OrderDual ℕ

def Upper (b : J → Grade) (C s : ℕ) (g : GL J ℤ) : Prop :=
  g.val.BlockUnitriangular b ∧ ∀ i j, (g.val i j).natAbs ≤ s ^ C

lemma box_zero {g : GL J ℤ} {c : ℕ} :
    S.Box 0 c g ↔
      (∀ i j, (g.val i j).natAbs ≤ S.s ^ c) ∧
      (∀ i j, ((g⁻¹).val i j).natAbs ≤ S.s ^ c) := by
  simp [Scale.Box, Scale.MatInBox]

private lemma shift [Finite H]
    (frame : H → GL J (ZMod S.N)) (b : J → Grade) (C c : ℕ)
    (width : exponent (Fintype.card J) C ≤ S.L)
    (limit : coordExponent (Fintype.card J) C ≤ c)
    (hs : 2 ≤ S.s) :
    ∃ (u : H → GL J ℤ) (bad : H → Prop),
      (∀ h, S.Box 0 c (u h)) ∧ Rare (S.s ^ C) bad ∧
      ∀ h' h g, ¬bad h → Upper b C S.s g →
        frame h' = igl _ g * frame h → u h' = g * u h := by
  let : NeZero S.N := ⟨S.N_pos.ne'⟩
  obtain ⟨T,m,hm,hcoord⟩ := turnkey (V := S.N) b C hs
    (by rw [S.N_eq]; exact pow_dvd_pow _ width)
  obtain ⟨y,hy⟩ := random (AGL.linear ∘ frame) hm.rare
  let z h := AGL.linear (frame h) * y
  refine ⟨fun h => (T.tile (z h)).lin, fun h => ¬T.Interior m _ (z h), ?_, hy, ?_⟩
  · intro h
    rw [box_zero]
    exact ⟨fun i j => (hcoord _ (.lin i j)).trans (Nat.pow_le_pow_right S.s_pos limit),
      fun i j => (hcoord _ (.linInv i j)).trans (Nat.pow_le_pow_right S.s_pos limit)⟩
  · intro h' h g good hg move
    have mem : AGL.linear g ∈ AGL.upper b ℤ := hg.1
    have cost := hm.cost_le _ mem hg.2 (by simp)
    obtain ⟨t,ht⟩ : ∃ t, S.s ^ C = t + 1 := Nat.exists_eq_succ_of_ne_zero (pow_pos S.s_pos _).ne'
    have int : T.Interior m (t+1) (z h) := by rw [← ht]; exact not_not.mp good
    have e := (T.step mem cost int).1
    rw [AGL.map_linear] at e
    have ze : z h' = AGL.linear (igl _ g) * z h := by
      unfold z
      rw [move,map_mul,mul_assoc]
    beta_reduce
    rw [ze]
    exact congrArg AGL.lin e

variable {K : IntermediateField ℚ ℂ} {p : ℕ} [Fact p.Prime]
  {Y cmd : Type} [DecidableEq Y] [Fintype Y] {X : Pair K p J}
  (v : View X Y)

def Window (frame : H → GL J (ZMod S.N)) (b : J → Grade) (C : ℕ)
    (Z : Matrix (S.State H Y) (S.State H Y) ℂ) : Prop :=
  ∀ h' h, Z.submatrix (Prod.mk h') (Prod.mk h) ∈ Submodule.span ℂ
    {M | ∃ g, Upper b C S.s g ∧ frame h' = igl _ g * frame h ∧
      M = v.rep S.deg (dress X.right.P g).val}

private def erase {P : Type} (bad : H → Prop) (Z : Matrix (H × P) (H × P) ℂ) :
    Matrix (H × P) (H × P) ℂ :=
  of fun i j => if bad j.1 then 0 else Z i j

private lemma erase_rank [Fintype H] {P : Type} [Fintype P] {bad : H → Prop}
    {v : ℕ} (hv : 0 < v) (hr : Rare v bad)
    (Z : Matrix (H × P) (H × P) ℂ) :
    LowRank ((v:ℝ)⁻¹ * Fintype.card (H × P)) (Z - erase bad Z) := by
  refine (LowRank.of_cols (fun j => bad j.1) ?_).mono ?_
  · intro i j hj
    simp [erase,hj]
  rw [le_inv_mul_iff₀ (by positivity)]
  have := hr.fst P
  rw [Rare, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
  exact_mod_cast this

variable (D : Panel J S H cmd)

abbrev last (pass : GL J (ZMod S.N)) (h : H) := pass * D.frame h

private lemma localizes
    (b : J → Grade) (C : ℕ) (pass : GL J (ZMod S.N))
    (u : H → GL J ℤ) (bad : H → Prop)
    (move : ∀ h' h g, ¬bad h → Upper b C S.s g →
      last D pass h' = igl _ g * last D pass h → u h' = g * u h)
    {Z} (hz : Window v (last D pass) b C Z) :
    D.Localizes v u pass (erase bad Z) := by
  intro h' h
  by_cases hg : bad h
  · exact ⟨0,fun h => False.elim (h rfl),by simp [erase,hg]⟩
  let e := D.center u pass h' = D.center u pass h
  let M := v.rep S.deg (dress X.right.P (u h' * (u h)⁻¹)).val
  have hw : Z.submatrix (Prod.mk h') (Prod.mk h) ∈
      (if e then Submodule.span ℂ {M} else ⊥) := by
    refine Submodule.span_le.mpr ?_ (hz h' h)
    rintro _ ⟨g,hg',hmove,rfl⟩
    have hu := move h' h g hg hg' hmove
    have he : e := by
      unfold e Panel.center
      rw [mul_assoc, mul_assoc, ← last, ← last, hu, map_mul, _root_.mul_inv_rev,
        hmove, mul_assoc, inv_mul_cancel_left]
    rw [ite_eq_left he]
    apply Submodule.subset_span
    simp [M,hu]
  by_cases he : e
  · rw [ite_eq_left he] at hw
    obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp hw
    exact ⟨z, fun _ => he, fun i j => by
      rw [erase,of_apply,ite_eq_right hg]; exact congrFun (congrFun hz.symm i) j⟩
  · rw [ite_eq_right he, Submodule.mem_bot] at hw
    exact ⟨0,fun h => False.elim (h rfl),fun i j => by
      rw [erase,of_apply,ite_eq_right hg,zero_mul]; exact congrFun (congrFun hw i) j⟩

lemma terminal_of_window [Fintype H]
    (b : J → Grade) (C c : ℕ)
    (width : exponent (Fintype.card J) C ≤ S.L)
    (limit : coordExponent (Fintype.card J) C ≤ c)
    (hs : 2 ≤ S.s)
    {r ε : ℝ} (loss : r + ((S.s ^ C : ℕ) : ℝ)⁻¹ ≤ ε)
    (δ σ : GK K)
    (A : Gates S H Y cmd)
    (model : ∀ i, ∃ Z,
      Window v (last D (X.passMod ℓ S.level δ σ)) b C Z ∧
      Near (r * Fintype.card (S.State H Y)) (-((S.s : ℝ) ^ (S.B + 12)))
        ((A i).map (rightEmb σ)) Z) :
    TerminalOK v D 0 c ε δ σ A := by
  obtain ⟨u,bad,box,rare,move⟩ :=
    shift (last D (X.passMod ℓ S.level δ σ)) b C c width limit hs
  refine ⟨u,box,fun i => ?_⟩
  obtain ⟨Z,hw,hnear⟩ := model i
  refine ⟨_,localizes v D _ _ _ _ _ move hw,
    (hnear.trans_lowRank (erase_rank (pow_pos S.s_pos _) rare Z)).mono ?_ le_rfl⟩
  exact (add_mul ..).symm.le.trans (mul_le_mul_of_nonneg_right loss (by positivity))

end OAI.NumberTheory.Transcendence.Exponential.Transport.Loop
