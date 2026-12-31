module

public import OAI.NumberTheory.Langlands.BL.Layer.LayerInterval
public import OAI.NumberTheory.Langlands.AbelLength
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Lengths on bounded lattices

Any length gives a directed gap on bounded lattices.
A real length gives a valuation normalized at the base, linear on scalar orbits.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Length

open BL

variable {C : Ac} [Abel C] [Tau C] {B D : FB C} {L M N : BL B} {P Q : BL D}

section
variable {G : Type*} [AddCommMonoid G] [PartialOrder G] (ℓ : Length C G)

def bGap (L M : BL B) : G :=
  ℓ (layer L M).obj

theorem eq_layer (R : Layer L M) : ℓ.bGap L M = ℓ R.obj := by
  apply ℓ.isIso ((R.embed_monic (layer L M) le_rfl).isIso ?_)
  intro a
  obtain ⟨x, hx, rfl⟩ := R.onto a
  exact ⟨_, R.embed_cl _ le_rfl hx⟩

theorem layer_sb (R : Layer L M) (h : N ≤ L) : ℓ.sb (R.sb h) = ℓ.bGap N M :=
  ℓ.rk_monic (R.embed_monic _ h)

theorem bGap_nonneg (L M : BL B) : 0 ≤ ℓ.bGap L M := ℓ.nonneg _

theorem bGap_add (h : N ≤ L) (k : L ⊓ M ≤ N) :
    ℓ.bGap L M = ℓ.bGap N M + ℓ.bGap L N :=
  ℓ.add ((layer L M).short (layer N M) (layer L N) h k)

theorem bGap_of_le (h : L ≤ M) : ℓ.bGap L M = 0 := by
  apply ℓ.isZero
  rw [IsZeroA.iff_elements]
  intro a
  obtain ⟨x, hx, rfl⟩ := (layer L M).onto a
  exact ((layer L M).ker hx).mpr (h hx)

theorem bGap_eq_zero (hf : ℓ.Faithful) : ℓ.bGap L M = 0 ↔ L ≤ M := by
  refine ⟨fun h x hx => ((layer L M).ker hx).mp ?_, ℓ.bGap_of_le⟩
  exact IsZeroA.all_eq_zero (hf _ h) _

@[simp] theorem bGap_inf (L M : BL B) : ℓ.bGap L (L ⊓ M) = ℓ.bGap L M :=
  (by simpa [ℓ.bGap_of_le (show L ⊓ M ≤ M from inf_le_right)] using
    (ℓ.bGap_add inf_le_left (le_refl (L ⊓ M))).symm)

theorem bGap_map {f : Tube B → Tube D} (hf : Tube.Bounded f)
    (h : ∀ x ∈ L, f x ∈ P)
    (k : ∀ x ∈ L, f x ∈ Q ↔ x ∈ M)
    (s : ∀ y ∈ P, ∃ x ∈ L, f x - y ∈ Q) : ℓ.bGap L M = ℓ.bGap P Q :=
  ℓ.isIso (((layer L M).map_monic (layer P Q) hf h (fun x hx => (k x hx).mpr)
    (fun x hx => (k x hx).mp)).isIso ((layer L M).map_epic _ hf _ _ s))

@[simp] theorem bGap_sup (L M : BL B) : ℓ.bGap (L ⊔ M) M = ℓ.bGap L M := by
  have h : L ≤ L ⊔ M := le_sup_left
  refine (ℓ.bGap_map (Tube.bounded_id B) (fun _ hx => h hx) (fun _ _ => Iff.rfl) ?_).symm
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact ⟨x, hx, by simpa using M.neg_mem hy⟩

@[simp] theorem bGap_move (L M : BL B) (t) :
    ℓ.bGap (L.move t) (M.move t) = ℓ.bGap L M := by
  refine (ℓ.bGap_map (Tube.bounded_move B t)
    (fun x hx => (move_mem_move ..).mpr hx) (fun _ _ => move_mem_move ..) ?_).symm
  exact fun y hy => ⟨Tube.move (-t) y, hy, by simp⟩

theorem bGap_iso (e : Tube.Iso B D) (L M : BL B) :
    ℓ.bGap (e.lattice L) (e.lattice M) = ℓ.bGap L M :=
  (ℓ.bGap_map (show Tube.Bounded e from e.bounded)
    (fun _ hx => (e.apply_mem_lattice _).mpr hx) (fun _ _ => e.apply_mem_lattice _)
    (fun y hy => ⟨e.symm y, hy, by simp⟩)).symm

theorem bGap_win (B : FB C) (t) :
    ℓ.bGap (base B) ((base B).move (-t)) = ℓ (win t B) :=
  ℓ.eq_layer (baseLayer B t)

end

variable (ℓ : Length C ℝ)

def bRank (L : BL B) : ℝ :=
  ℓ.bGap L (base B) - ℓ.bGap (base B) L

@[simp] theorem bRank_base (B : FB C) : ℓ.bRank (base B) = 0 := sub_self _

theorem bGap_sub {L M N : BL B} (h : N ≤ L) (k : N ≤ M) :
    ℓ.bGap L M - ℓ.bGap M L = ℓ.bGap L N - ℓ.bGap M N := by
  rw [ℓ.bGap_add inf_le_left (show L ⊓ N ≤ L ⊓ M from inf_le_inf le_rfl k),
    ℓ.bGap_add inf_le_left (show M ⊓ N ≤ M ⊓ L from inf_le_inf le_rfl h),
    ℓ.bGap_inf L M, ℓ.bGap_inf M L, inf_comm L M]
  linarith

theorem bRank_sub (L M : BL B) :
    ℓ.bRank L - ℓ.bRank M = ℓ.bGap L M - ℓ.bGap M L := by
  let N := L ⊓ M ⊓ base B
  have h : N ≤ L := inf_le_left.trans inf_le_left
  have k : N ≤ M := inf_le_left.trans inf_le_right
  have b : N ≤ base B := inf_le_right
  rw [bRank, bRank, ℓ.bGap_sub h b, ℓ.bGap_sub k b, ℓ.bGap_sub h k]
  linarith

theorem bRank_sub_of_le (h : L ≤ M) :
    ℓ.bRank M - ℓ.bRank L = ℓ.bGap M L := by
  rw [bRank_sub, ℓ.bGap_of_le h, sub_zero]

theorem bRank_mono : Monotone (ℓ.bRank (B := B)) := fun _ _ h =>
  sub_nonneg.mp (by rw [ℓ.bRank_sub_of_le h]; exact ℓ.bGap_nonneg ..)

theorem bRank_strictMono (hf : ℓ.Faithful) : StrictMono (ℓ.bRank (B := B)) := by
  intro L M h
  rw [← sub_pos, ℓ.bRank_sub_of_le h.le]
  exact lt_of_le_of_ne (ℓ.bGap_nonneg ..)
    (Ne.symm (mt (ℓ.bGap_eq_zero hf).mp h.not_ge))

theorem bRank_modular (L M : BL B) :
    ℓ.bRank (L ⊔ M) + ℓ.bRank (L ⊓ M) = ℓ.bRank L + ℓ.bRank M := by
  have h := ℓ.bRank_sub_of_le (show L ⊓ M ≤ L from inf_le_left)
  have k := ℓ.bRank_sub_of_le (show M ≤ L ⊔ M from le_sup_right)
  rw [bGap_inf] at h
  rw [bGap_sup] at k
  linarith

theorem bRank_move_eq (L : BL B) (t : ℝ) :
    ℓ.bRank (L.move t) = ℓ.bRank L + ℓ.bRank ((base B).move t) := by
  rw [← sub_eq_iff_eq_add, bRank_sub, bGap_move, bGap_move, bRank]

private theorem real_linear (f : ℝ →+ ℝ) (h : Monotone f) (x : ℝ) :
    f x = f 1 * x := by
  have hf : 0 ≤ f 1 := by simpa using h (show (0 : ℝ) ≤ 1 from zero_le_one)
  have le (y : ℝ) : f y ≤ f 1 * y := by
    by_contra! hd
    obtain ⟨n, hn⟩ := Archimedean.arch (f 1 + 1) (sub_pos.mpr hd)
    let k := ⌊n • y⌋
    have hlo : (k : ℝ) ≤ n • y := Int.floor_le _
    have hhi : n • y ≤ k • (1 : ℝ) + 1 := by
      rw [zsmul_eq_mul, mul_one]
      exact (Int.lt_floor_add_one _).le
    have e := h hhi
    rw [map_nsmul, map_add, map_zsmul, zsmul_eq_mul, nsmul_eq_mul] at e
    rw [nsmul_eq_mul] at hlo hn
    linarith [mul_le_mul_of_nonneg_left hlo hf]
  have g := le (-x)
  rw [map_neg, mul_neg, neg_le_neg_iff] at g
  exact le_antisymm (le x) g

theorem bRank_move (L : BL B) (t : ℝ) :
    ℓ.bRank (L.move t) = ℓ.bRank L + ℓ (win 1 B) * t := by
  let f : ℝ →+ ℝ :=
    { toFun := fun t => ℓ.bRank ((base B).move t)
      map_zero' := by simp
      map_add' := fun s t => by rw [← move_move, bRank_move_eq] }
  have hf : Monotone f := fun _ _ h => ℓ.bRank_mono (move_mono le_rfl h)
  have h : base B ≤ (base B).move 1 := by
    simpa using move_mono (le_refl (base B)) (show (0 : ℝ) ≤ 1 from zero_le_one)
  have hf1 : f 1 = ℓ (win 1 B) := by
    have he := ℓ.bRank_sub_of_le h
    rw [bRank_base, sub_zero, ← ℓ.bGap_move _ _ (-1), move_move, add_neg_cancel,
      move_zero, bGap_win] at he
    exact he
  rw [bRank_move_eq, ← hf1, ← real_linear f hf]
  rfl

theorem win_posWidth (B : FB C) {t : ℝ} (ht : 0 ≤ t) :
    ℓ (win t B) = ℓ (win 1 B) * t := by
  have h : (base B).move (-t) ≤ base B := by
    simpa using move_mono (le_refl (base B)) (neg_nonpos.mpr ht)
  rw [← bGap_win, ← ℓ.bRank_sub_of_le h, bRank_move]
  simp

end OAI.NumberTheory.Langlands.Length
