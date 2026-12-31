module

public import OAI.NumberTheory.Langlands.Length.Detects.NExactBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.ProgramBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cylinder
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith

/-!
# Does a program respect an exact chain?

Criterion testing just the lengths of the terms and of the incoming-image
quotients of those terms, after the program. Applications: it suffices
to have a program computing charges on **quotients**, without having
to compute the action on maps.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Program

open CategoryTheory.Langlands

open scoped Ac

variable {S D : Ac} [Abel S] [Abel D] {X Y : S}
  {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

public lemma pull_add (l : Length S R) (f : Mor X Y) (U : Sb Y) :
    l (f.pull U).quot + l (f.range ⊔ U).quot = l U.quot := by
  have p := l.sb_pull f U
  rw [inf_comm] at p
  have k := l.ker_add_rk f
  unfold Length.rk at k
  linarith only [k, p, l.sb_add_quot (f.pull U), l.sb_add_quot (f.range ⊔ U),
    l.sb_add_quot U, l.modular f.range U]

lemma equal_quot {l : Length S R} {F : AF S D} (det : l.Detects F)
    {U V : Sb X} (e : F.sub U = F.sub V) : l U.quot = l V.quot := by
  have t := (det.sub_le_iff _ _).mp e.ge
  rw [inf_comm] at t
  apply add_left_cancel
  rw [l.sb_add_quot U, (det.sub_le_iff _ _).mp e.le, ← t, l.sb_add_quot]

variable [Tensor S] [TensorExact S]


lemma after_detect (p : Program X) {σ : Scale S R} {F : AF S D}
    (det : σ.ℓ.Detects F) (hb : σ.bat p.bat) {U V : Sb (X ⊗ₒ Y)}
    (h : σ.ℓ.SameSb U V) : F.sub (p.after U) = F.sub (p.after V) := by
  have d : σ.ℓ.Detects ((tLeft p.bat).seq F) :=
    ⟨(tLeft_exact _).seq det.exact, fun Z =>
      (det.null _).trans (by erw [σ.len Z hb])⟩
  have e := (d.sub_inj _ _).mpr h
  rw [(tLeft_exact _).seq_sub, (tLeft_exact _).seq_sub] at e
  rw [after, after, det.exact.sub_sup, det.exact.sub_sup,
    det.exact.sub_pull, det.exact.sub_pull,e]

public lemma after_pull (p : Program X) {a b : S} (f : Mor a b) (V : Sb (X ⊗ₒ b)) :
    p.after ((X ◁ₐ f).pull V) ≤ (p.wire ◁ₐ f).pull (p.after V) := by
  rw [after, after, left_pull, ← Mor.seq_pull, ← assoc_wl, Mor.seq_pull]
  refine sup_le ((p.wire ◁ₐ f).pull_mono le_sup_left)
    (le_trans ?_ ((p.wire ◁ₐ f).pull_mono le_sup_right))
  obtain ⟨_,g,e⟩ := p.cut.exists_range
  rw [← e,right_range,right_range, ← Mor.push_le_iff, ← Mor.range_seq, wr_seq_wl, ← wl_seq_wr]
  exact Mor.range_seq_le ..


public lemma chain (p : Program X) {σ : Scale S R} {F : AF S D}
    (det : σ.ℓ.Detects F) (hb : σ.bat p.bat)
    {b : ℕ → S} {f : ∀ n : ℕ, Mor (b n) (b (n+1))}
    {U : ∀ n, Sb (X ⊗ₒ b n)}
    (h : σ.ℓ.NExactMod (fun n => X ◁ₐ f n) U)
    (cost : let T n := (X ◁ₐ f n).pull (U (n+1))
      ∀ n, σ.ℓ (p.after (T n)).quot + σ.ℓ (p.after (T (n+1))).quot =
        σ.ℓ (p.after (U (n+1))).quot) :
    σ.ℓ.NExactMod (fun n => p.wire ◁ₐ f n) (fun n => p.after (U n)) := by
  let T n := (X ◁ₐ f n).pull (U (n+1))
  have e n : F.sub (p.after (T (n+1))) =
      F.sub ((p.wire ◁ₐ f n).range ⊔ p.after (U (n+1))) := by
    rw [p.after_detect det hb (h.succ n), sup_comm, ← left_range,
      p.after_sup_spectator, left_range, sup_comm]
  have r n :
      F.sub ((p.wire ◁ₐ f n).pull (p.after (U (n+1)))) =
      F.sub (p.after (T n)) := by
    have le := p.after_pull (f n) (U (n+1))
    apply (det.sub_inj ..).mpr
    rw [Length.SameSb,sup_eq_left.mpr le,inf_eq_right.mpr le]

    have t := pull_add σ.ℓ (p.wire ◁ₐ f n) (p.after (U (n+1)))
    rw [← equal_quot det (e n)] at t
    have eq := add_right_cancel (t.trans (cost n).symm)
    exact add_right_cancel ((σ.ℓ.sb_add_quot _).trans (by rw [eq, σ.ℓ.sb_add_quot]))
  exact ⟨(det.sub_inj ..).mp ((r 0).trans (p.after_detect det hb h.zero)),
    fun n => (det.sub_inj ..).mp ((r (n+1)).trans (e n))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Program
