module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.ColLeg
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Positive
import OAI.NumberTheory.Langlands.Sb.Prod

/-!
# Peeling a column

Through the passive inclusion/projection squares, a regular cut
on a direct sum sorts to two regular cuts with no loss.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable {X : C} {s : Sheet S X} {c d : Col}

attribute [local instance_reducible] Sheet.col

open bip

omit [Tensor C] in
lemma bipSpread {Y : C} (U : Sb X) (V : Sb Y) :
    U.prod V = inl.push U ⊔ inr.push V := by
  apply eq_of_forall_ge_iff
  intro
  simp only [Sb.prod_le,sup_le_iff,Mor.push_le_iff]

lemma oneReg (K) : (s.col .one).reg K ↔ s.reg K := by
  change S.Regular s.w s.E ((seat s .one).push _) ↔ _
  rw [seat_one]
  rfl

lemma oneG (K) : (s.col .one).g K = s.g K := by
  change S.g s.w s.E ((seat s .one).push _) = _
  rw [seat_one]
  rfl

variable [Abel N] [Measured N] [Measured C] [TensorMeasured C] [Booth S]

lemma plusReg (U : Sb (c.eval X)) (V : Sb (d.eval X)) :
    (s.col (c.plus d)).reg (U.prod V) ↔ (s.col c).reg U ∧ (s.col d).reg V := by
  constructor
  · intro h
    exact ⟨by simpa using (Tied.projLeft s c d).reg h,
      by simpa using (Tied.projRight s c d).reg h⟩
  · rintro ⟨u,v⟩
    rw [bipSpread]
    exact bSup ((Tied.left s c d).reg u) ((Tied.right s c d).reg v)

omit [Abel N] [Measured N] [Measured C] [TensorMeasured C] [Booth S] in
private lemma Tied.detect {f g} (h : Tied s c d f g)
    (m : Board (s.col d)) {x y}
    (e : (seat s c) x = (seat s c) y) : f x = f y := by
  apply m.monic
  change (seat s d) _ = (seat s d) _
  rw [← Mor.seq_apply,h,Mor.seq_apply,e,← Mor.seq_apply,← h,Mor.seq_apply]

lemma Board.col (b : Board s) (c : Col) : Board (s.col c) := by
  induction c with
  | zero =>
    refine ⟨fun {x y} _ => Subsingleton.elim (α := El (0 : C)) x y,?_⟩
    have : (⊤ : Sb (0 : C)) = ⊥ := bot_unique fun _ _ => Subsingleton.elim (α := El (0 : C)) _ 0
    change (s.col .zero).reg (⊤ : Sb (0 : C))
    rw [this]
    exact bBot _
  | one =>
    refine ⟨?_,(oneReg _).mpr b.top⟩
    change (seat s _).Monic
    rw [seat_one]
    exact b.monic
  | plus c d i j =>
    exact ⟨fun {_ _} e => el_ext ((Tied.projLeft ..).detect i e)
        ((Tied.projRight ..).detect j e),
      by simpa using (plusReg _ _).mpr ⟨i.top,j.top⟩⟩

lemma Tied.sort {f g K} (h : Tied s c d f g) (b : Board s)
    (k : (s.col c).reg K) :
    (s.col c).reg (K ⊓ f.ker) ∧
    ∀ {P : M.Sq s.slot}, M.PSD P →
      M.eval ((s.col c).g K) P ≤
      M.eval ((s.col c).g (K ⊓ f.ker)) P + M.eval ((s.col d).g (f.push K)) P := by
  have m : (seat s d).Monic := (b.col d).monic
  have e : (s.col c).inc.push (K ⊓ f.ker) =
      (s.col c).inc.push K ⊓ (S.move s.w g).pull ⊥ := by
    change (seat s c).push _ = _
    rw [← m.ker_seq f,h,Mor.ker_seq,Mor.push_inf_pull,Mor.pull_bot]
    rfl
  have b0 := (Booth.laws (S := S)).regular_bot s.w (d.eval s.E)
  constructor
  · rw [Sheet.reg,e]
    exact Booth.laws.regular_inf k (Booth.laws.regular_pull g b0)
  intro P hp
  have l := Booth.laws.exchange g k b0 hp
  rw [sup_bot_eq, show S.d P (⊥ : Sb (S.room s.w (d.eval s.E))) = 0 by
    simp [Stage.d,Booth.laws.g_bot], add_zero] at l
  simp only [Sheet.g]
  rw [e,h.image]
  exact l

omit [Tensor C] [Measured C] [TensorMeasured C] in
lemma right_half {Y : C} (K : Sb (bip X Y)) :
    inr.push (inr.pull K) = K ⊓ fst.ker := by
  rw [Mor.push_pull]
  congr 1
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    simp
  · intro h
    exact ⟨snd.act x, el_ext (by simpa using (Eq.symm (show fst.act x = 0 from h))) (by simp)⟩

namespace Board

variable (b : Board s)
include b

lemma peel {K} (k : (s.col (c.plus d)).reg K) :
    (s.col c).reg (fst.push K) ∧ (s.col d).reg (inr.pull K) ∧
    ∀ {P : M.Sq s.slot}, M.PSD P →
      M.eval ((s.col (c.plus d)).g K) P ≤
      M.eval ((s.col c).g (fst.push K) + (s.col d).g (inr.pull K)) P := by
  let l := Tied.projLeft s c d
  obtain ⟨a,h⟩ := l.sort b k
  rw [← right_half K] at a h
  have u := (Tied.projRight s c d).reg a
  rw [← Mor.seq_push,inr_snd,Mor.aid_push] at u
  refine ⟨l.reg k,u, fun hp => ?_⟩
  rw [M.add_eval,LinearMap.add_apply,add_comm,← (Tied.right s c d).eq (inr_snd ..) u]
  exact h hp

omit b [Tensor C] [Measured C] [TensorMeasured C] in
lemma rightProd {Y : C} (U : Sb X) (V : Sb Y) :
    inr.pull (U.prod V) = V := by ext; simp

lemma plusG {U V} (u : (s.col c).reg U) (v : (s.col d).reg V) :
    (s.col (c.plus d)).g (U.prod V) = (s.col c).g U + (s.col d).g V := by
  have both := (plusReg ..).mpr ⟨u,v⟩
  refine M.ext_square (bHerm (s := s.col (c.plus d)) both)
    ((bHerm (s := s.col c) u).add (bHerm (s := s.col d) v)) ?_
  intro x
  apply le_antisymm
  · have k := (b.peel both).2.2 (M.psd_square x)
    rwa [Sb.push_fst_prod,rightProd] at k
  · have k := (b.col _).supMod ((Tied.left s c d).reg u)
      ((Tied.right s c d).reg v) (M.psd_square x)
    have z : inl.push U ⊓ inr.push V = ⊥ := by
      apply bot_unique
      rintro _ ⟨⟨a,_,rfl⟩,⟨j,_,e⟩⟩
      have : a = 0 := by simpa using congrArg (fun y => fst.act y) e.symm
      simp [this]
    rw [z,bZero,M.zero_eval,LinearMap.zero_apply, add_zero, ← bipSpread,
      (Tied.left s c d).eq (inl_fst ..) u, (Tied.right s c d).eq (inr_snd ..) v] at k
    rw [M.add_eval]
    exact k

end Board
end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
