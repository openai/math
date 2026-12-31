module

public import OAI.NumberTheory.Langlands.Low.Cylinder
public import OAI.NumberTheory.Langlands.LowFlip
import OAI.NumberTheory.Langlands.Low.Opposite
import OAI.NumberTheory.Langlands.ThroughOp
import OAI.CategoryTheory.Langlands.LocalProfileTensor

/-!
Overlap of passive cylinders. The join has quotient given by tensor of
quotients. Its profile is therefore product of quotient profiles. Dually
the intersection profile is product of profiles.
-/

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac WindowOp

section
variable {C : Ac} [Abel C] [SemTensor C] {X Y Z : C}

private lemma join_ker [TensorRightExact C] (p : Sb X) (q : Sb Y) :
    (p.proj ⊗ₐ q.proj).ker = p.tensor ⊤ ⊔ (⊤ : Sb X).tensor q := by
  have h : (p.proj ▷ₐ Y).push ((⊤ : Sb X).tensor q) = (p.quot ◁ₐ q.proj).ker := by
    rw [Sb.push_tensor, Mor.push_top, p.proj_epic.range, Mor.aid_push, Sb.top_tensor]
    exact (tLeft_rightExact _).sub_eq_ker_proj q
  rw [← wr_seq_wl, Mor.ker_seq, ← h, Mor.pull_push, sup_comm, Sb.tensor_top]
  congr 1
  exact ((tRight_rightExact _).sub_eq_ker_proj p).symm

private lemma join_profile [TauDepth C] [Measured C] [ProfileTensor C]
    (p : Sb X) (q : Sb Y) (e : IsoA (X ⊗ₒ Y) Z) (t : ℝ) :
    (len C).profile (e.hom.push (p.tensor ⊤) ⊔ e.hom.push ((⊤ : Sb X).tensor q)).quot t =
      (len C).profile p.quot t * (len C).profile q.quot t := by
  rw [← ProfileTensor.profile_tensor, ← Mor.push_sup, ← join_ker]
  let k := e.hom.push (p.proj ⊗ₐ q.proj).ker
  have h : (e.inv ≫ₐ (p.proj ⊗ₐ q.proj)).ker = k.proj.ker := by
    rw [Mor.ker_seq, Sb.ker_proj]; exact (e.push_eq_pull _).symm
  exact ((len C).profile_iso' ((e.inv_epic.seq (p.proj_epic.tensor q.proj_epic)).iso k.proj_epic h) t).symm

end

namespace Low

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C] [TauDepth C] [LocalCore C]
    [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    (F : TFun N (FB C)) {d : ℝ} (hd : 0 < d) {X Y : N}

public lemma port_lcyl (X : N) (q : Sb (win d (F Y))) :
    lcyl F hd X q = ((win d).map (F.mul X Y).hom).push ((⊤ : Sb (win d (F X))).tensor q) := by
  change ((win d).map (F.map (tBraid Y X).hom)).push ((port F hd).cyl X q) = _
  rw [port_cyl, ← Mor.seq_push, ← AF.map_seq, F.braid, AF.map_seq, Mor.seq_push]
  exact congrArg _ (q.braid_push_tensor ⊤)

private lemma quot_overlap (p : Sb (win d (F X))) (q : Sb (win d (F Y))) (t : ℝ) :
    (len C).profile ((port F hd).cyl Y p ⊔ lcyl F hd X q).quot t =
      (len C).profile p.quot t * (len C).profile q.quot t := by
  rw [port_lcyl, port_cyl]
  exact join_profile p q ((win d).iso (F.mul X Y)) t

variable [StarTensor C] [wt : WindowTensor C] [ab : Abel C.op]

public lemma flip_lcyl (X : N) (q : Sb (win d (F Y))) :
    lcyl (flip F) hd X.op q.op = (lcyl F hd X q).op := by
  let e := (win d).iso (F.iso (tBraid Y X))
  change e.inv.op.push ((port (flip F) hd).cyl X.op q.op) =
    (e.hom.push ((port F hd).cyl X q)).op
  rw [flip_cyl, e.push_eq_pull, Sb.op_pull]

-- [WindowTensor] etc class dependencies through op, not in stated type.
include ab wt in
public lemma profile_overlap (p : Sb (win d (F X))) (q : Sb (win d (F Y))) (t : ℝ) :
    (len C).profile ((port F hd).cyl Y p ⊓ lcyl F hd X q).obj t =
      (len C).profile p.obj t * (len C).profile q.obj t := by
  rw [← profile_op_quot, ← profile_op_quot p, ← profile_op_quot q, Sb.op_inf]
  erw [← flip_cyl, ← flip_lcyl]
  exact quot_overlap (flip F) hd p.op q.op t

end Low
end OAI.NumberTheory.Langlands
