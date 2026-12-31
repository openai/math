module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Stem.Matchmaker
public import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasAmplify
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.LabelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.DualTape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Assemble
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Stem.Wet
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.DualNarrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.NarrowKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PostKernel
import OAI.NumberTheory.Langlands.GaloisReciprocity.Rim.Direct

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Stem

open ArithmeticIntersections Mixed Arith FundamentalCurve

namespace Liner

/-! Construction of the integral lining and unit atlas.
We track compatibility with zonal profiles via an auxiliary
trivial-group label on the tape, passed through amplification.
No need to compare nontrivial labels here.
-/

variable {B E : Base} {r : Reversal E.R B.R} {L : ℝ} {t : Tape B.P L}

private def Basewear (E : Base) (r : Reversal E.R B.R) (t : Tape B.P L) :=
  ∃ l : t.Label (⊥ : GField).G, l.Valid ∧ Nonempty (Lining E r t.T t.radT l.kernel)

private theorem pal [HaveCanSpec] (E : Base) [E.Valid] :
    Palettes.Ready E.pal Set.univ :=
  ⟨trivial, fun _ _ => HaveCanSpec.good _⟩

private theorem trivialLabel {l l' : t.Label (⊥ : GField).G}
    (h : l.Valid) (h' : l'.Valid) : l = l' := by
  let := Rim.trivial_G
  suffices l.cell = l'.cell by cases l; cases l'; congr
  funext M w s
  rcases Set.eq_empty_or_nonempty s with rfl | hs
  · rw [h.cell_empty, h'.cell_empty]
  · rw [hs.eq_univ, h.cell_univ, h'.cell_univ]

private theorem seed [DualSpindleAPI] (d : DualSpindle B) (hd : d.Good) :
    ∃ t : Tape B.P (1/50), t.Valid ∧ t.Full ∧ t.uses = Set.univ ∧ t.mult = 1 ∧
      Basewear d.E d.r t := by
  let := hd.primal
  have h : (1:ℝ)/50 ≤ 0.54 := by norm_num
  have hp : (0:ℝ) < 1/50 := by norm_num
  have a := hd.laws.artin ⊥
  have b := a.back h hp
  exact ⟨_,b.tape,b.full,b.uses,rfl,_,b.label,⟨{
    spin := d.s
    valid := hd.spindle
    m := fun _ => Mirror.refl d.r _
    agrees := fun _ {_ _} _ _ => Mirror.agrees_refl (r := d.r) _
    cut_slot := fun hw f => by
      refine (Mirror.refl_cut (r := d.r) _).trans ?_
      exact (hd.laws.kernel _ hw f).symm.trans
        (a.label.narrow_kernel a.tape h hp hw f).symm
  }⟩⟩

private theorem amp [B.Valid] [E.Valid] [HaveCanSpec] [HaveTiltTrick]
    [TapeMap.LabelAPI] [Avg.HubAPI]
    (ht : t.Valid) (h : Basewear E r t)
    (X : B.R.Bundle) (hx : X.Neutral) (hr : X.rank = 1) :
    Basewear E r (t.amplify X) := by
  obtain ⟨l,hl,⟨g⟩⟩ := h
  have a := TapeMap.LabelAPI.amplify hx (hr.symm ▸ zero_lt_one) ht hl
  exact ⟨_,a.valid,⟨(g.amp (pal E) hx hr).congr (fun w _ f => (a.kernel w f).symm)⟩⟩

private theorem seat [B.Valid] {T : Tower B} (A : T.Atlas) [A.Valid]
    (h : Basewear E r A.tape) (c : Backdrop T) :
    Nonempty (Seated E r (c.seat A)) := by
  obtain ⟨l,hl,⟨g⟩⟩ := h
  have hl' : (c.seat A).l.Valid :=
    A.labelValid.post c.q.proj c.q.proj_surjective
  have surj : Function.Surjective (1 : c.sky.G →ₜ* (⊥ : GField).G) := by
    let := Rim.trivial_G
    exact fun _ => ⟨1,Subsingleton.elim ..⟩
  have e : l = (c.seat A).l.post (1 : c.sky.G →ₜ* (⊥ : GField).G) :=
    trivialLabel hl (hl'.post _ surj)
  subst l
  exact ⟨g.congr (fun w _ f => hl'.kernel_post A.tapeValid 1 surj w f)⟩

theorem lining [DualSpindleAPI] [TapeMap.LabelAPI] [Avg.HubAPI]
    [HaveCanSpec] [HaveTiltTrick] [AtlasAmplifyAPI]
    (T : Tower B) [T.Valid] (d : DualSpindle B) (hd : d.Good) :
    ∃ A, Ready T A d.E := by
  let := hd.primal
  let := hd.emitter
  obtain ⟨t,ht,hf,hu,hm,h⟩ := seed d hd
  obtain ⟨X,l,hx,hr,hv,hn⟩ := T.amplify ht hf hu hm
  let A : T.Atlas := ⟨_,l⟩
  have : A.Valid := hv
  refine ⟨A,hv,hn,?_⟩
  intro c S b
  obtain ⟨g⟩ := seat A (amp ht h X hx hr) c
  exact g.spools (pal _) (windows hd.dual).some b

end Liner
end OAI.NumberTheory.Langlands.GaloisReciprocity.Stem
