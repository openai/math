module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.PickTurn
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.PickCross
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.BiproConcrete

/-!
# Support of a detector reading
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections.Toric (DyadRoot)
open scoped Ac Reg

variable {R : Arith} [Compatible R] {H : Axes R} {l : Lens} {δ : ℝ}
variable {p : Picker H l δ} {s : Spin}

namespace Focus

open CategoryTheory.Langlands

variable (F : Focus p s)

variable (t : Grid s)

private abbrev beam : Mor F.Y.b.gen p.short :=
  (H p.y).rot t.1 ≫ₐ (p.pass ≫ₐ p.chop)

private lemma beam_ker : (F.beam t).ker = F.spot t.1 := by
  rw [beam, ← Mor.seq_assoc, p.spin, Mor.seq_assoc, Mor.ker_seq, Mor.ker_seq, p.ker,
    pull_rot_grid (F.law p.wp), ← inv_pow]
  rfl

private def sweep (i : l.Row) : Mor F.E.b.gen (p.short ⊗ₒ F.P.b.gen) :=
  ((H p.y).rot t.1 ⊗ₐ aid _) ≫ₐ (tAssoc ..).inv ≫ₐ
    (p.move i ⊗ₐ aid _) ≫ₐ (tAssoc ..).hom

private lemma sum_sweep : ∑ i, F.sweep t i = F.beam t ⊗ₐ aid _ := by
  rw [beam, ← Mor.aid_seq (aid _), tMap_seq]
  simp only [sweep, ← Mor.seq_sum, ← Mor.sum_seq, ← sum_tMap, p.add]
  rw [tAssoc_nat, IsoA.inv_hom_seq, tMap_aid]
  rfl

variable (S : Finset (Grid s))

omit [Compatible R] in
private lemma unassoc {X Y Z : R.G} (x : Sb X) (y : Sb Y) (z : Sb Z) :
    (tAssoc ..).inv.push (x.tensor (y.tensor z)) = (x.tensor y).tensor z := by
  rw [← Sb.assoc_push_tensor, ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push]

private lemma sweep_row (i : l.Row) :
    (F.sweep t i).push (F.row t S i) ≤ (⊤ : Sb p.short).tensor F.den := by
  rw [Mor.push_le_iff]
  refine Finset.sup_le fun u _ => Mor.push_le_iff.mp ?_
  unfold patch band jet
  rw [sweep, Mor.seq_push, Sb.push_tensor, Mor.aid_push, rot_grid (F.law p.yp),
    Mor.seq_push, unassoc, Mor.seq_push, Sb.push_tensor, Mor.aid_push]
  refine ((tAssoc ..).hom.push_mono (Sb.tensor_mono (p.packet i _) le_rfl)).trans ?_
  rw [Sb.assoc_push_tensor]
  exact Sb.tensor_mono le_rfl (le_iSup (fun u : Grid s =>
    ((H l.f).pkt (.ofDyad u.1) (2*l.h)).tensor (F.d.x u)) ((t*u) ^ Lens.step i))

lemma reading_le :
    F.reading t S ≤ (F.spot t.1 ⊗ₓ ⊤) ⊔ (⊤ ⊗ₓ F.den) := by
  have h : F.ker ≤ F.spot t.1 := by
    unfold ker spot
    rw [← Mor.pull_bot]
    exact p.pass.pull_mono bot_le
  refine sup_le ?_ (sup_le_sup (Sb.tensor_mono h le_rfl) le_rfl)
  rw [← F.beam_ker, band, band, ← pull_plane, ← Mor.push_le_iff, ← F.sum_sweep,
    ← Mor.sends_iff_push]
  intro x hx
  rw [Mor.sum_apply]
  refine Sb.sum_mem _ fun i _ => Mor.sends_iff_push.mpr ?_ hx
  exact ((F.sweep t i).push_mono (Finset.inf_le (Finset.mem_univ i))).trans (F.sweep_row t S i)

end Focus
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
