module

public import OAI.NumberTheory.ShaFiniteness.Tape.Kit
public import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Basic

/-!
# Construction of the tape's register

Limit of reserved slots, with volumes rescaled to one.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Tape

open Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR Filter Topology
variable {D : Script} {S : Square D}

namespace Builder

def scale : ScoreScale ℕ :=
  { ScoreScale.seq (Ultrafilter.of atTop) with
    wt := fun n => (n+1 : ℝ)⁻¹
    pos := fun _ => by positivity }

lemma free : scale.Free := Ultrafilter.of_le _

lemma reads {x : ℕ → ℝ} {r}
    (h : Tendsto (fun n => x n / (n+1 : ℝ)) atTop (𝓝 r)) : scale.Reads x r :=
  (h.mono_left free).congr fun _ => by
    simp [scale, ScoreScale.seq, ScoreScale.total, div_eq_inv_mul]

abbrev rolls (S : Square D) : ObFam (fun _ : ℕ => S.W.C) :=
  fun n => (S.slot (S.long n)).obj

lemma unit (S : Square D) : scale.Reads (fun n => (rolls S n).vol) 1 :=
  reads (tendsto_const_nhds.congr fun n => by
    rw [S.slot_vol, S.long_width, div_self (by positivity)])

lemma register [StagePortalTheory] (A : S.Patch) :
    ∃ t : Tape S, t.patch = A ∧ t.Register ∧ t.Low := by
  obtain ⟨C,_,_,hC,⟨P⟩⟩ := StagePortalTheory.create scale (fun _ => S.W.C)
  obtain ⟨R,⟨l⟩⟩ := P.has (X := rolls S) (unit S).bound
  have := hC free
  let op (f : D.R) n := (S.slot (S.long n)).vert f
  let t : Tape S := ⟨C,R,l.cut,fun f => l.map l (op f),A.vert,A.put,S.low,S.lowAct⟩
  refine ⟨t,rfl,?_,⟨rfl,rfl⟩⟩
  refine {
    total_cut := l.reads_vol.unique (unit S)
    act_one := (congrArg (l.map l) (funext fun _ => BAction.vert_one _)).trans l.map_id
    act_add := fun h k => (congrArg (l.map l)
      (funext fun _ => BAction.vert_add _ h k)).trans (l.map_add l _ _)
    act_mul := fun h k => (congrArg (l.map l)
      (funext fun _ => BAction.vert_mul _ h k)).trans (l.map_comp l l _ _)
    len_act_range := ?_
    take_bot := l.cut_bot
    take_top := l.cut_top
    take_inf := l.cut_inf
    take_sup := l.cut_sup
    len_take := fun X _ h => (l.reads_len X).unique (reads h)
    take_act := fun _ _ => l.cut_map l _ _ }
  intro f hf hp
  change len (l.map l (op f)).range = _
  rw [← l.cut_range]
  apply (l.reads_len _).unique
  simpa only [one_mul] using ((unit S).mul_const f.rank).congr fun n =>
    ((S.full (S.long n)).rank_vert hp hf).symm

end Builder

end OAI.NumberTheory.ShaFiniteness.Tape
