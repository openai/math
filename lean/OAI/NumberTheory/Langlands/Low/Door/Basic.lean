module

public import OAI.NumberTheory.Langlands.Low.Door.API
public import OAI.NumberTheory.Langlands.LengthRanked

/-! # Properties of the window dictionary -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Low

open CategoryTheory.Langlands

open scoped Ac

variable [Wires.ExtensionKit.{0,0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)]
namespace Door

variable {D : Cloud} [D.Central] {F : TFun D.N (FB C)}
  (L : Door D F) {d : ℝ} {X Y : D.N}

include L in
lemma rank_eq (X) : rank F X = D.W.rank X := by
  have h := L.size (L.top one_pos X)
  rw [Length.sb_top, Length.sb_top, D.W.len_eval, max_eq_left zero_le_one, one_mul] at h
  exact h.symm

variable {L} {hd : 0 < d} {u v : Sb (win d (F X))} {a b : Sb (D.W.eval d X)}

namespace Pair

variable (h : L.Pair hd u a) (k : L.Pair hd v b)

include h k

lemma gap : gap a b = gap u v :=
  congrArg₂ (· - ·) (L.size h) (L.size (L.inf h k))

lemma dist : dist a b = dist u v := congrArg₂ (· + ·) (h.gap k) (k.gap h)

lemma le : a ≤ b ↔ u ≤ v := by rw [← gap_eq_zero, h.gap k, gap_eq_zero]

lemma eq : a = b ↔ u = v := by rw [← dist_eq_zero, h.dist k, dist_eq_zero]

omit k

lemma cut : L.cut hd u = a := (h.on.pair.eq h).mpr rfl

lemma back : L.back hd a = u := ((L.pair_back hd h.free).eq h).mp rfl

end Pair

lemma Pair.leftCyl (h : L.Pair hd u a) (Y : D.N) :
    L.Pair hd ((gadget F hd).rectangle (⊤ : Sb (win d (F Y))) u)
      (((D.W.eval d).map (tBraid X Y).hom).push (D.R.cyl Y a)) := by
  have e : (((eval F d).map (tBraid X Y).hom).push ((port F hd).cyl Y u)) =
      (gadget F hd).rectangle ⊤ u := ((gadget F hd).braid u ⊤).2
  rw [← e]
  exact L.push _ (L.cyl Y h)

lemma Pair.rectangle {T : D.N} {v : Sb (win d (F Y))} {c}
    (h : L.Pair hd u a) (k : L.Pair hd v c)
    {f : Mor (D.W.eval d T) (D.W.eval d X)} (hf : f.range = a) :
    L.Pair hd ((gadget F hd).rectangle u v)
      (((D.R.activeAt d).wr f Y).push
        (((D.W.eval d).map (tBraid Y T).hom).push (D.R.cyl T c))) := by
  exact L.product f (hf ▸ h) k (k.leftCyl T)

lemma On.rectangle {v : Sb (win d (F Y))} (hu : L.On hd u) (hv : L.On hd v) :
    L.On hd ((gadget F hd).rectangle u v) := by
  obtain ⟨a,h⟩ := hu
  obtain ⟨T,f,hf⟩ := D.W.X_range_surj a
  exact (h.rectangle hv.pair hf).on

variable (L)

omit [D.Central] in
lemma closed_supports (d : ℝ) (X : D.N) (r) :
    IsClosed {a : Sb (D.W.eval d X) | D.R.SupportsSb r a} := by
  have hg (m) (a b : Sb (D.W.eval d X)) : gap (D.R.moveSb m a) (D.R.moveSb m b) = gap a b := by
    rw [gap, ← D.R.moveSb_inf, Sb.rk_eq, Sb.rk_eq, D.R.sb_moveSb, D.R.sb_moveSb]
    rfl
  have hi (m) : Isometry (D.R.moveSb (X := X) (d := d) m) :=
    Isometry.of_dist_eq fun a b => congrArg₂ (· + ·) (hg m a b) (hg m b a)
  simp only [Wires.Running.SupportsSb, Set.ofPred_forall]
  exact isClosed_iInter fun m => isClosed_iInter fun n => isClosed_iInter fun _ =>
    isClosed_eq (hi m).continuous (hi n).continuous

lemma closed_on [LengthComplete D.C] (hd : 0 < d) (X : D.N) :
    IsClosed {u : Sb (win d (F X)) | L.On hd u} := by
  let T := {a : Sb (D.W.eval d X) | D.R.SupportsSb ⊥ a}
  let f : T → _ := fun a => L.back hd a.val
  have hi : Isometry f := Isometry.of_dist_eq fun a b =>
    ((L.pair_back hd a.2).dist (L.pair_back hd b.2)).symm
  have : CompleteSpace T := (closed_supports d X ⊥).completeSpace_coe
  convert hi.isClosedEmbedding.isClosed_range using 1
  ext u
  exact ⟨fun ⟨a,h⟩ => ⟨⟨a,h.free⟩,h.back⟩, by rintro ⟨a,rfl⟩; exact (L.pair_back hd a.2).on⟩

end Door
end OAI.NumberTheory.Langlands.Low
