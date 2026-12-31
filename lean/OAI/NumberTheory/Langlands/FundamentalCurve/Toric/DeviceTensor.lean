module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Device
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSIndep
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
import OAI.NumberTheory.Langlands.Sb.SbPairTensor
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Device external tensor rule
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable {ι : Type} {rel : ι → ι → Prop}

omit [Coherent R] in
lemma Reg.realize_clear {X : B.Cut} (x : B.b.Clear X) (n : X ≠ ⊥) :
    ∃ (C : Reg R) (g : Mor C.b.gen B.b.gen), C.b.Integral B.b g ∧ g.push ⊤ = X := by
  have hx : B.b.Rational X :=
    Bundle.d_ne_bot.mp (by change _ = 0 at x; simp [x])
  have p : 0 < rk X := (Sb.rk_bot _).symm.trans_lt
    (rk_strictMono (bot_lt_iff_ne_bot.mpr n))
  refine ⟨⟨hx.subbundle, Bundle.neutral_subbundle_of_clear B.neutral hx x, p⟩, X.incl,
    ⟨_, hx.subbundle_map⟩, ?_⟩
  rw [Mor.push_top, Sb.range_incl]

variable [NeutralTensor R]
open Link

namespace Device
variable (d : Device R rel) (X : Fleet rel A) (H : BS B)
  (f : H.Free) (s : H.Simple)

private def plus : BS ((d.aux ⊗ᵣ A) ⊗ᵣ B) :=
  (d.put (X.tensor (.const H f s))).mv (assoc ..).symm

private lemma plus_level (t u : ℝ) :
    ((d.put X).s.ge t).tensor (H.s.ge u) ≤ (d.plus X H f s).s.ge (t+u) := by
  by_cases n : H.s.ge u = ⊥
  · simp [n]
  obtain ⟨C,g,m,z⟩ := Reg.realize_clear (f u) n
  have a (i : ι) (v : ℝ) :
      (aid A.b.gen ⊗ₐ g).push (((X i) ⊗ₛ (0 : BS C)).s.ge v) ≤
        (X i ⊗ₛ H).s.ge (v+u) := by
    rw [BS.ge_tensor_zero, Sb.push_tensor, Mor.aid_push, z, ← Sb.rect_eq_tensor,
      BS.tensor_s, Score.tensor]
    exact IndepPair.rect_le_ge_tensor ..
  have b := d.natural (X := X.tensor (0 : Fleet rel C)) (Y := X.tensor (.const H f s))
    (A.b.integral_aid.tensor m) u a t
  rw [d.widen, BS.mv_s, IsoA.ge_score, BS.ge_tensor_zero] at b
  have c := (assoc d.aux A B).iso.inv.push_mono b
  change Mor.push _ (Mor.push _ ((assoc d.aux A C).iso.hom.push _)) ≤
    (d.plus X H f s).s.ge (t+u) at c
  have eqn :
      (assoc d.aux A C).iso.hom ≫ₐ (aid _ ⊗ₐ (aid _ ⊗ₐ g)) ≫ₐ
        (assoc d.aux A B).iso.inv = aid _ ⊗ₐ g := by cable
  -- iso.sub definition
  rwa [← Mor.seq_push, ← Mor.seq_push, eqn, Sb.push_tensor, Mor.aid_push, z] at c

lemma put_tensor [Fintype ι] [Nonempty ι] :
    d.put (X.tensor (.const H f s)) =
      ((d.put X) ⊗ₛ H).mv (assoc ..) := by
  have m : ((d.put X) ⊗ₛ H).mean = (d.plus X H f s).mean := by
    rw [BS.mean_tensor, plus, BS.mean_mv, put_mean, put_mean]
    simp_rw [Fleet.tensor_apply, Fleet.const_apply, BS.mean_tensor]
    rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
  symm
  rw [BS.mv_eq]
  change _ = d.plus X H f s
  apply BS.ext
  apply Score.eq_of_le_of_mean_ge (BS.l1 _) (BS.l1 _)
  · rw [BS.tensor_s, Score.tensor, IndepPair.tensor_le_iff]
    intro t u
    rw [Sb.rect_eq_tensor]
    exact d.plus_level X H f s t u
  · exact (div_le_div_iff_of_pos_right (Reg.rk_pos _)).mp m.ge

end Device
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
