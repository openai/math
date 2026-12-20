module
public import OAI.NumberTheory.RankCircuits.Dynamo.CodeRun
public import OAI.NumberTheory.RankCircuits.Dynamo.Start

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth ScaleSeq Igneous Dynamo Hearth Harp Arena
set_option synthInstance.maxSize 4096

variable {A : Arena topS} {E : EC.Env} {V : A.Obj} (D : Instrument E V)
variable {I : NSA.Obj}

variable [A.BoxCompact]
open Classical

theorem codeStage : Code D.stage := by
  unfold stage
  exact D.codeRun _ _ _ _

theorem codeSingle (r : I → Row) (s : I → Dynamo.Solo)
    (hr : IsInternal r := by is_internal) (hs : IsInternal s := by is_internal) :
    Code (fun i => D.single (r i) (s i)) := by
  obtain ⟨r,rfl⟩ := hr; obtain ⟨s,rfl⟩ := hs
  unfold single
  exact D.codeRun _ _ _ _

theorem codeDuoseg (r : I → Row) (s : I → Duo)
    (hr : IsInternal r := by is_internal) (hs : IsInternal s := by is_internal) :
    Code (fun i => D.duoseg (r i) (s i)) := by
  obtain ⟨r,rfl⟩ := hr; obtain ⟨s,rfl⟩ := hs
  code_via [D.codeSingle r (fun i => Duo.a (s i)),D.codeSingle r (fun i => Duo.b (s i)),
    encodeRes (fun i => Duo.ratio (s i)) (fun _ => by trop)]
  intro i j a b c
  funext X
  rw [duoseg,duoseg,a,b,c]

theorem codeAdvance (k : I → Marker) (c : I → Cmd)
    (hk : IsInternal k := by is_internal) (hc : IsInternal c := by is_internal) :
    Code (fun i => D.advance (k i) (c i)) := by
  obtain ⟨k,rfl⟩ := hk; obtain ⟨c,rfl⟩ := hc
  code_via [encodeTest (fun i => Cmd.Pulse (c i)),
    D.codePulseCost (fun i => Cmd.row (c i)) (fun i => Cmd.time (c i)) k,
    D.codeStage.pull (fun i => Fuel.one (Cmd.row (c i)) (Cmd.time (c i))),
    D.codeDuoseg (fun i => Cmd.row (c i)) (fun i => Cmd.duo (c i))]
  intro i j test fee src chord
  funext X
  simp only [advance,pulse,test,fee,src,chord]

variable (S : V.Pt)

private theorem codeSkip : Code (fun h Y => D.skip S Y h) := by
  code_via [encodeTest (fun h : Hist => h.OK ∧ 0 < h.len),
    encodeSmall (fun h : Hist => h.prev.pos),
    D.codeAdvance (fun h : Hist => wick h.prev.retire) Hist.cmd]
  intro i j a b c; funext Y
  simp only [skip,a,b,c]

theorem codeStart : Code (D.start S) := by
  have op : Code (fun h i Y => D.rewind S h Y i) := by
    apply code_pi
    exact (D.codeSkip S).pull (fun i => Hist.atPos (ifst i) (isnd i))
  code_via [op,encodeSmall Hist.pos]
  intro h k a b
  have c : D.rewind S h = D.rewind S k := by
    funext Y i; exact congrFun (congrFun a i) Y
  rw [start,start,timeline,timeline,c,b]

end OAI.NumberTheory.RankCircuits.Harp.Instrument
