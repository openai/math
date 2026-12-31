module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.HodgeBlock.Block
import Mathlib.Tactic.Ring

/-!
# From Hodge blocks to archimedean blocks
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.HodgeBlock

theorem shifts_arch (B : HodgeBlock) :
    B.arch.shifts = B.shifts.map (fun n : ℤ => (n : ℂ)) := by
  cases B with
  | real => simp [arch, shifts, ArchBlock.shifts]
  | plane a b h =>
    have e : ((a-b).toNat : ℂ) = a-b := by
      have e := congrArg (fun z : ℤ => (z : ℂ))
        (show ((a-b).toNat : ℤ) = a - b by omega)
      push_cast at e
      exact e
    simp [arch, shifts, ArchBlock.shifts, e]
    ring_nf
  | complex a b =>
    have e : ((a-b).natAbs : ℂ) = 2 * ((max a b : ℤ) : ℂ) - a - b := by
      have e := congrArg (fun z : ℤ => (z : ℂ))
        (show ((a-b).natAbs : ℤ) = 2*max a b - a - b by omega)
      generalize (a-b).natAbs = n at *
      push_cast at e
      exact e
    simp [arch, shifts, ArchBlock.shifts, e]
    ring_nf

set_option backward.isDefEq.respectTransparency.types false in
theorem arch_dagger (B : HodgeBlock) :
    B.dagger.arch = B.arch.dual.twist 1 := by
  cases B with
  | real a δ =>
    have e : switch (1-a) δ.rev = switch a δ := by
      unfold switch
      split_ifs <;> try omega
      all_goals simp
    simp [dagger, arch, ArchBlock.dual, ArchBlock.twist, e]
    ring
  | plane a b =>
    simp [dagger, arch, ArchBlock.dual, ArchBlock.twist]
    ring
  | complex a b =>
    simp [dagger, arch, ArchBlock.dual, ArchBlock.twist]
    ring

section angle

@[expose] noncomputable def angle (w a : ℤ) : ℤ × ℂ := (w + 2*a, -(w : ℂ)/2)

theorem angle_injective (w) : Function.Injective (angle w) := by
  intro a b h; simp [angle] at h; omega

set_option backward.isDefEq.respectTransparency.types false in
theorem weights_arch (B : HodgeBlock) :
    B.arch.weights = B.labels.map (angle B.weight) := by
  cases B with
  | real =>
    simp [arch, ArchBlock.weights, labels, weight, angle]
  | plane a b h =>
    simp [arch, ArchBlock.weights, labels, weight, angle, Int.toNat_of_nonneg (show 0 ≤ a-b by omega)]
    ring_nf
  | complex =>
    simp [arch, ArchBlock.weights, labels, weight, angle]
    ring_nf
    exact ⟨trivial,trivial⟩

private theorem real_angle (w a : ℤ) (h : w+2*a = 0) : -(w:ℂ)/2 = a := by
  rw [show w = -2*a by omega]
  push_cast
  ring

private theorem plus_angle (w a : ℤ) : (((a:ℂ) + ((-w-a : ℤ) : ℂ)) / 2) = -(w:ℂ)/2 := by
  push_cast
  ring

theorem lift_arch {b : ArchBlock} {w : ℤ}
    (h : ∀ x ∈ b.weights, x ∈ Set.range (angle w)) :
    ∃ B : HodgeBlock, B.arch = b ∧ B.weight = w := by
  cases b with
  | real e s =>
    obtain ⟨a, ha⟩ := h (0,s) (by simp [ArchBlock.weights])
    obtain ⟨ha', rfl⟩ := Prod.mk.inj ha
    exact ⟨real a (switch a e), by rw [arch, switch_switch, real_angle _ _ ha'],
      by rw [weight]; omega⟩
  | plane k s =>
    obtain ⟨a, ha⟩ := h (k.val, s) (by simp [ArchBlock.weights])
    obtain ⟨ha', rfl⟩ := Prod.mk.inj ha
    have hk := k.prop
    change 0 < k.val at hk
    refine ⟨plane a (-w-a) (by omega), ?_, by rw [weight]; omega⟩
    rw [arch, plus_angle]
    congr
    rw [show a - (-w-a) = k.val by omega, Int.toNat_natCast]
    rfl
  | complex m s =>
    obtain ⟨a, ha⟩ := h (m, s) (by simp [ArchBlock.weights])
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ha
    exact ⟨complex a (-w-a), by rw [arch, plus_angle]; congr 1; omega,
      by rw [weight]; omega⟩

end angle

/-- Trace at j. -/
@[expose] noncomputable def atJ : ArchBlock → ℂ
  | .real e _ => (-1)^e.val
  | .plane .. => 0
  | .complex .. => 1

/-- Correction by i^w applied at real places only. -/
@[expose] noncomputable def signCorrection (d : ℕ) (w : ℤ) : ℂ :=
  if d = 1 then Complex.I ^ w else 1

theorem sign_arch (B : HodgeBlock) :
    signCorrection B.degree B.weight * atJ B.arch = 2*(B.plus : ℂ) - B.labels.card := by
  cases B with
  | plane => simp [atJ, arch, plus, labels]
  | complex => simp [atJ, arch, plus, labels, degree, signCorrection]; ring
  | real a δ =>
    simp only [degree, signCorrection, ↓reduceIte, weight, arch, atJ, plus, labels]
    have sq : Complex.I ^ (-2:ℤ) = -1 := by
      rw [zpow_neg, zpow_ofNat, Complex.I_sq, inv_neg, inv_one]
    rw [zpow_mul, sq]
    have hd : δ = 0 ∨ δ = 1 := by omega
    by_cases e : a % 2 = 0
    · rw [(Int.even_iff.mpr e).neg_one_zpow, switch, ite_eq_left e]
      obtain rfl|rfl := hd <;> simp
      ring
    · have ho : Odd a := Int.odd_iff.mpr (by omega)
      rw [ho.neg_one_zpow, switch, ite_eq_right e]
      obtain rfl|rfl := hd <;> simp
      ring

variable {d : ℕ} {w : ℤ}

private theorem lift_list {m : Multiset ArchBlock}
    (h : ∀ x ∈ m.bind ArchBlock.weights, x ∈ Set.range (angle w)) :
    ∃ l : Multiset HodgeBlock, l.map arch = m ∧ ∀ B ∈ l, B.weight = w := by
  induction m using Multiset.induction with
  | empty => exact ⟨0, by simp, by simp⟩
  | cons b m ih =>
    rw [Multiset.cons_bind] at h
    obtain ⟨B,hb,hw⟩ := lift_arch (b := b) (fun x hx => h x (Multiset.mem_add.mpr (.inl hx)))
    obtain ⟨l,hm,hs⟩ := ih fun x hx => h x (Multiset.mem_add.mpr (.inr hx))
    refine ⟨B ::ₘ l, by rw [Multiset.map_cons,hb,hm], ?_⟩
    simpa only [Multiset.mem_cons,forall_eq_or_imp] using And.intro hw hs

private theorem weights_sign_list (l : Multiset HodgeBlock)
    (hd : ∀ B ∈ l, B.degree = d) (hw : ∀ B ∈ l, B.weight = w) :
    (l.map arch).bind ArchBlock.weights = (l.bind labels).map (angle w) ∧
    signCorrection d w * ((l.map arch).map atJ).sum =
      2 * ((l.map plus).sum : ℂ) - (l.bind labels).card := by
  induction l using Multiset.induction with
  | empty => simp
  | cons B l ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at hd hw
    obtain ⟨i,j⟩ := ih hd.2 hw.2
    constructor
    · rw [Multiset.map_cons, Multiset.cons_bind,Multiset.cons_bind,Multiset.map_add,
        i,weights_arch,hw.1]
    · simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.cons_bind,Multiset.card_add,
        Nat.cast_add]
      rw [mul_add,j,← hd.1,← hw.1,sign_arch]
      ring

/-- Block decomposition from angle and sign data, correcting sign at real places. -/
theorem exists_presentation {m : Multiset ArchBlock} {L : Multiset ℤ} {p : ℕ}
    (hd : ∀ b ∈ m, b.degree = d)
    (hang : m.bind ArchBlock.weights = L.map (angle w))
    (hsign : signCorrection d w * (m.map atJ).sum = 2*(p:ℂ) - L.card) :
    ∃ l, Presents l d w L p ∧ l.map arch = m := by
  have h : ∀ x ∈ m.bind ArchBlock.weights, x ∈ Set.range (angle w) := by
    rw [hang]
    intro x hx
    obtain ⟨a,_,ha⟩ := Multiset.mem_map.mp hx
    exact ⟨a,ha⟩
  obtain ⟨l,rfl,hw⟩ := lift_list h
  have hd' : ∀ B ∈ l, B.degree = d := fun B hB =>
    (degree_arch B).symm.trans (hd _ (Multiset.mem_map_of_mem arch hB))
  obtain ⟨i,j⟩ := weights_sign_list l hd' hw
  have hl : l.bind labels = L := Multiset.map_injective (angle_injective w) (i.symm.trans hang)
  refine ⟨l, ⟨hd',hw,hl,?_⟩, rfl⟩
  rw [j,hl] at hsign
  exact Nat.cast_injective (mul_left_cancel₀ (two_ne_zero' ℂ) (sub_left_inj.mp hsign))

end OAI.NumberTheory.Langlands.GaloisReciprocity.HodgeBlock

end

/-!
## Recovering archimedean blocks from labels and sign

For pure lists of fixed weight. P8.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.HodgeBlock

private def Fits (d : ℕ) (w : ℤ) (L : Multiset ℤ) (p : ℕ) : Prop :=
  d ≠ 2 → (planes w L).card ≤ p ∧ p + (planes w L).card ≤ L.card

set_option backward.isDefEq.respectTransparency.types false in
private theorem single (B : HodgeBlock) :
    Fits B.degree B.weight B.labels B.plus ∧
    decode B.degree B.weight B.labels B.plus = {B} := by
  cases B with
  | real a δ =>
    have h : 2 * a - a = a := by omega
    rcases δ with ⟨_ | _ | _, hd⟩
    · simp [degree, weight, labels, plus, Fits, decode, planes, h]
    · simp [degree, weight, labels, plus, Fits, decode, planes, h]
    · omega
  | plane a b h =>
    simp [degree, weight, labels, plus, Fits, decode, planes, h, not_lt.mpr h.le]
  | complex a b =>
    simp [degree, weight, labels, Fits, decode]

variable {d : ℕ} {w : ℤ} {L M : Multiset ℤ} {p q : ℕ}

private theorem add (h : Fits d w L p) (k : Fits d w M q) :
    Fits d w (L+M) (p+q) ∧
    decode d w (L+M) (p+q) = decode d w L p + decode d w M q := by
  by_cases e : d = 2
  · subst d
    simp [Fits, decode]
  specialize h e
  specialize k e
  have hp : planes w (L+M) = planes w L + planes w M := by simp [planes]
  simp only [Fits, decode, ite_eq_right e, hp, Multiset.card_add]
  constructor
  · omega
  rw [← show p - (planes w L).card + (q - (planes w M).card) =
        p + q - ((planes w L).card + (planes w M).card) by omega,
      ← show L.card - p - (planes w L).card + (M.card - q - (planes w M).card) =
        L.card + M.card - (p + q) - ((planes w L).card + (planes w M).card) by omega,
      Multiset.replicate_add, Multiset.replicate_add]
  ac_rfl

private theorem recover (l : Multiset HodgeBlock) (hd : ∀ B ∈ l, B.degree = d)
    (hw : ∀ B ∈ l, B.weight = w) :
    Fits d w (l.bind labels) ((l.map plus).sum) ∧
    decode d w (l.bind labels) ((l.map plus).sum) = l := by
  induction l using Multiset.induction with
  | empty =>
    by_cases e : d = 2
    · subst d; simp [Fits, decode]
    simp [Fits, decode, e, planes]
  | cons B l ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at hd hw
    have hs := single B
    rw [hd.1, hw.1] at hs
    specialize ih hd.2 hw.2
    have ha := add hs.1 ih.1
    rw [hs.2, ih.2] at ha
    simpa using ha

/-- Exact recovery from Hodge–Tate labels and the complex-conjugation (+)-dimension. -/
theorem Presents.decode_eq {l} (h : Presents l d w L p) :
    decode d w L p = l := by
  rw [← h.labels, ← h.plus]
  exact (recover l h.degree h.weight).2

end OAI.NumberTheory.Langlands.GaloisReciprocity.HodgeBlock

end

/-!
## Gamma-pole count for a pair of Tate duals

P9, mx:reflection, block-by-block identity. We count using Γℝ shifts;
the integer shift contributes a pole at zero precisely if non-positive even.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.HodgeBlock

def pole (s : ℤ) : Prop := s ≤ 0 ∧ s % 2 = 0

instance (s : ℤ) : Decidable (pole s) := inferInstanceAs (Decidable (_ ∧ _))

set_option backward.isDefEq.respectTransparency.types false in
theorem pair_poles (a : ℤ) :
    Multiset.countP pole {a, a+1} = if a ≤ 0 then 1 else 0 := by
  change Multiset.countP pole (a ::ₘ (a+1) ::ₘ 0) = _
  rw [Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_zero]
  simp only [pole]
  split_ifs <;> omega

/-- Labels including those at the conjugate embedding in the complex case. -/
def allLabels : HodgeBlock → Multiset ℤ
  | complex a b => {a,b}
  | B => B.labels

private theorem line_exists (a : ℤ) (δ : Fin 2) :
    pole (a + (switch a δ).val) ↔ a ≤ 0 ∧ δ.val = 0 := by
  simp only [pole, switch]
  split <;> simp [Fin.val_rev] <;> omega

private theorem pair_pos (a b : ℤ) :
    Multiset.countP (· > 0) {a,b} = (if a > 0 then 1 else 0) + (if b > 0 then 1 else 0) := by
  change Multiset.countP (· > 0) (a ::ₘ b ::ₘ 0) = _
  rw [Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_zero]
  split_ifs <;> omega

theorem dagger_pole (B : HodgeBlock) :
    (B.dagger.shifts.countP pole : ℤ) - B.shifts.countP pole =
    (B.allLabels.countP (· > 0) : ℤ) - B.plus := by
  cases B with
  | real a δ =>
    simp only [dagger, shifts, plus, allLabels, labels, ← Multiset.cons_zero,
      Multiset.countP_cons, Multiset.countP_zero, line_exists, Fin.val_rev]
    split_ifs <;> omega
  | plane a b h =>
    simp only [dagger, shifts, plus, pair_poles, allLabels, labels, pair_pos]
    split_ifs <;> omega
  | complex a b =>
    simp only [dagger, shifts, plus, pair_poles, allLabels, pair_pos]
    split_ifs <;> omega

theorem shift_bound {B : HodgeBlock} {s : ℤ} (h : s ∈ B.shifts) :
    0 ≤ 2*s + B.weight := by
  cases B <;> simp [shifts] at h <;> simp only [weight] <;> omega

set_option backward.isDefEq.respectTransparency.types false in
theorem allLabels_bind (l : Multiset HodgeBlock) (d : ℕ) (w : ℤ)
    (hd : ∀ B ∈ l, B.degree = d) (hw : ∀ B ∈ l, B.weight = w) :
    l.bind allLabels =
      l.bind labels + if d = 2 then (l.bind labels).map (fun a => -w-a) else 0 := by
  induction l using Multiset.induction with
  | empty => simp
  | cons B l ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at hd hw
    rw [Multiset.cons_bind, Multiset.cons_bind, ih hd.2 hw.2, ← hd.1, ← hw.1]
    cases B with
    | complex a b =>
      simp [allLabels, degree, weight, labels]
      rw [Multiset.cons_swap]

    | plane => simp [allLabels, degree]
    | real => simp [allLabels, degree]

set_option backward.isDefEq.respectTransparency.types false in
theorem dagger_poles (l : Multiset HodgeBlock) :
    (((l.map dagger).bind shifts).countP pole : ℤ) - (l.bind shifts).countP pole =
    ((l.bind allLabels).countP (· > 0) : ℤ) - (l.map plus).sum := by
  induction l using Multiset.induction with
  | empty => simp
  | cons B l ih =>
    simp only [Multiset.map_cons, Multiset.cons_bind, Multiset.countP_add, Multiset.sum_cons, Nat.cast_add]
    rw [add_sub_add_comm, dagger_pole, ih, ← add_sub_add_comm]

end OAI.NumberTheory.Langlands.GaloisReciprocity.HodgeBlock

end
