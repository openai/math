module

public import OAI.NumberTheory.Langlands.Amplifier
public import OAI.NumberTheory.Langlands.WireSys.Emb.Factor
public import OAI.NumberTheory.Langlands.WireSys.Order

/-! # Range of an amplifier -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.Amplifier

open scoped Ac

variable {N : Ac} [Tensor N] {P Q R : WireSys N} {S : Store} {B : ChartBook S}
    {K : PackOn B N} (A : P.Amplifier K Q) {X : N}

theorem range_mono {i j} (h : B.loc i ≤ B.loc j) :
    (A.hide i).range ≤ (A.hide j).range := by
  obtain ⟨k, hk⟩ := B.exists_prefix h
  rintro X _ ⟨p, rfl⟩
  exact ⟨_, A.hide_install hk p⟩

theorem range_directed : Directed (· ≤ ·) (fun i => (A.hide i).range) := by
  intro i j
  obtain ⟨k, hi, hj⟩ := ((B.eventually_le i).and (B.eventually_le j)).exists
  exact ⟨k, A.range_mono hi, A.range_mono hj⟩

def range : Q.Sub := ⨆ i, (A.hide i).range

theorem mem_range {q : Q.pred X} : A.range.mem q ↔ ∃ i p, A.close i p = q := by
  let := B.tails.nonempty_of_neBot
  exact Sub.mem_iSup_of_directed A.range_directed

theorem range_base : A.base.range ≤ A.range := by
  obtain ⟨i, _⟩ := B.exists_loc S.tiny_bot
  rintro X _ ⟨p, rfl⟩
  exact A.mem_range.mpr ⟨i, _, A.hide_lcyl i p⟩

def liftThrough (f : R.Emb Q) (h : A.range ≤ f.range) : P.Amplifier K R where
  small := A.small
  base := A.base.liftThrough f (A.range_base.trans h)
  hide i := (A.hide i).liftThrough f ((le_iSup (fun i => (A.hide i).range) i).trans h)
  hide_install {_ _ _} s {_} p :=
    f.injective (by rw [Emb.app_liftThrough, Emb.app_liftThrough, hide_install])
  hide_lcyl i {_} p := f.injective (by rw [Emb.app_liftThrough, Emb.app_liftThrough, hide_lcyl])

theorem app_liftThrough (f : R.Emb Q) (h : A.range ≤ f.range)
    (i) (p : P.pred (K.bat i ⊗ₒ X)) :
    f ((A.liftThrough f h).close i p) = A.close i p :=
  (A.hide i).app_liftThrough f ((le_iSup (fun i => (A.hide i).range) i).trans h) p

theorem range_amp :
    ∃ C : P.Amplifier K A.range.sys, C.Full ∧
      ∀ {X} (i) (p : P.pred (K.bat i ⊗ₒ X)), A.range.incl (C.close i p) = A.close i p := by
  refine ⟨A.liftThrough A.range.incl (by simp), ?_, fun _ _ => A.app_liftThrough ..⟩
  intro X q
  obtain ⟨i, p, e⟩ := A.mem_range.mp (A.range.incl_mem q)
  exact ⟨i, p, A.range.incl.injective ((A.app_liftThrough ..).trans e)⟩

end OAI.NumberTheory.Langlands.WireSys.Amplifier
