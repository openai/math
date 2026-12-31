module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.TransmitterAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cylinder
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Rectangular kernels in a transmitter

Some calculus for rectKer: inserting batteries, composing the
second test with a spectator morphism, and battery replication.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open CategoryTheory.Langlands

open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S]
  {X T Y B Z : S}

lemma cyl_unit (U : Sb X) :
    (tRUnit X).hom.pull U = (tRight _).sub U := by
  apply Eq.trans (congrArg _ U.runit_push_tensor.symm)
  rw [Mor.pull_push, (tRUnit X).hom_monic.ker, sup_bot_eq, U.tensor_top]

variable [TensorExact S]

lemma cyl_ker (U : Sb X) (T : S) :
    (tRight T).sub U = (U.proj ▷ₐ T).ker :=
  (congrArg _ U.ker_proj.symm).trans ((tRight_exact T).sub_ker U.proj)

lemma cyl_pull (U : Sb X) (f : Mor T Y) :
    (X ◁ₐ f).pull ((tRight Y).sub U) = rectKer U f.ker := by
  rw [cyl_ker, ← Mor.ker_seq, wl_seq_wr, ← wr_seq_wl, Mor.ker_seq]
  have eq : (U.quot ◁ₐ f).ker = (U.proj ▷ₐ T).push ((tLeft X).sub f.ker) := by
    apply Eq.trans ((tLeft_exact U.quot).sub_ker f).symm
    rw [← Sb.top_tensor, ← Sb.top_tensor, Sb.push_tensor, Mor.push_top,
      U.proj_epic.range, Mor.aid_push]
  rw [eq, Mor.pull_push, sup_comm, rectKer, cyl_ker]

lemma cyl_monic (U : Sb X) {f : Mor T Y} (m : f.Monic) :
    (X ◁ₐ f).pull ((tRight Y).sub U) = (tRight T).sub U := by
  rw [cyl_pull, rectKer, m.ker, AF.sub_bot, sup_bot_eq]

lemma rect_test (U : Sb X) (V : Sb Y) :
    rectKer U V = (X ◁ₐ V.proj).pull ((tRight _).sub U) := by
  rw [cyl_pull, V.ker_proj]

lemma rect_pull (U : Sb X) (V : Sb Y) (f : Mor T Y) :
    (X ◁ₐ f).pull (rectKer U V) = rectKer U (f.pull V) := by
  rw [rect_test, ← Mor.seq_pull, ← wl_seq, cyl_pull, Mor.ker_seq, V.ker_proj]

lemma cyl_amp (B : S) (U : Sb X) (T : S) :
    amp B ((tRight T).sub U) = (tRight _).sub U := by
  rw [amp_eq, cross_sub_l]

lemma pull_amp (B : S) (U : Sb (X ⊗ₒ Y)) (f : Mor T Y) :
    (X ◁ₐ B ◁ₐ f).pull (amp B U) = amp B ((X ◁ₐ f).pull U) := by
  rw [amp_eq, amp_eq, left_pull, ← Mor.seq_pull, cross_nat, Mor.seq_pull]

/-- An explicit second test after extending. -/
def extendTest (q : Program Y) (V : Sb (Y ⊗ₒ B)) :
    Mor (q.wire ⊗ₒ B) (q.bat ⊗ₒ V.quot) :=
  (tAssoc ..).hom ≫ₐ q.bat ◁ₐ V.proj

lemma extend_rect (q : Program Y) (U : Sb X) (V : Sb (Y ⊗ₒ B)) :
    q.extendSecond (rectKer U V) = (X ◁ₐ extendTest q V).pull ((tRight _).sub U) := by
  rw [Program.extendSecond, rect_test, ← pull_amp, cyl_amp, extendTest, wl_seq, Mor.seq_pull]

variable {I : Type} [Finite I]

lemma amp_meet (B : S) (U : I → Sb (X ⊗ₒ Y)) :
    amp B (meet U) = meet (fun i => amp B (U i)) := by
  simp only [amp_eq, sub_meet (tLeft_exact B), pull_meet]

lemma extend_meet (q : Program Y) (U : I → Sb (X ⊗ₒ Y ⊗ₒ B)) :
    q.extendSecond (meet U) = meet (fun i => q.extendSecond (U i)) := by
  simp only [Program.extendSecond, amp_meet, pull_meet]

lemma lcyl_ker (U : Sb X) (B : S) :
    (tLeft B).sub U = (B ◁ₐ U.proj).ker :=
  (congrArg _ U.ker_proj.symm).trans ((tLeft_exact B).sub_ker U.proj)

lemma lcyl_bipro {D : I → S} (p : BiproData D) (U : Sb X) :
    (tLeft p.obj).sub U = meet (fun i => (p.proj i ▷ₐ X).pull ((tLeft (D i)).sub U)) := by
  simp only [lcyl_ker]
  refine (biproKer ((tRight U.quot).mapBipro p) _).trans ?_
  apply congrArg meet
  funext i
  change ((p.obj ◁ₐ U.proj) ≫ₐ p.proj i ▷ₐ U.quot).ker = _
  rw [wl_seq_wr, ← wr_seq_wl, Mor.ker_seq]

lemma amp_bipro {D : I → S} (p : BiproData D) (U : Sb (X ⊗ₒ T)) :
    amp p.obj U = meet (fun i => (X ◁ₐ (p.proj i ▷ₐ T)).pull (amp (D i) U)) := by
  simp only [amp_eq]
  rw [lcyl_bipro p, pull_meet]
  apply congrArg meet
  funext i
  rw [← Mor.seq_pull, ← Mor.seq_pull, cross_nat]
  rw [show aid X ⊗ₐ aid T = aid (X ⊗ₒ T) from (tLeft X).map_aid T]

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
