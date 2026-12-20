module
public import OAI.NumberTheory.RankCircuits.Dynamo.CodeHeat
public import OAI.NumberTheory.RankCircuits.Dynamo.Run

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth ScaleSeq Igneous Dynamo Hearth Harp Arena
set_option synthInstance.maxSize 4096

variable {A : Arena topS} {E : EC.Env} {V : A.Obj} (D : Instrument E V)
variable {I : NSA.Obj}

variable [A.BoxCompact]

private theorem weightCode : Code (fun w : Weights => w.E (g:=topS)) := by
  code_via [encodeRes Weights.a (fun _ => by trop),
    encodeRes Weights.b (fun _ => by trop), encodeRes Weights.c (fun _ => by trop)]
  intro i j a b c; funext f
  rw [Weights.E,Weights.E,a,b,c]

open Classical

private theorem codeUpdate (e : I → Template) (r : I → ℝˢ) (f : I → Fuel) (q : I → Foot)
    (he : IsInternal e := by is_internal)
    (hr : IsInternal r := by is_internal)
    (hf : IsInternal f := by is_internal)
    (hq : IsInternal q := by is_internal) :
    Code (fun i X Y => D.update (e i) (r i) (f i) X Y (q i)) := by
  obtain ⟨e,rfl⟩ := he; obtain ⟨r,rfl⟩ := hr; obtain ⟨f,rfl⟩ := hf; obtain ⟨q,rfl⟩ := hq
  let v (i : I) := ival (q i)
  have wt := weightCode.pull (fun i => Template.dist (e i) (r i) (v i)) (by unfold v; is_internal)
  have wt2 := encodeRes (fun i => Template.scale (e i) (r i) (v i))
    (fun i => by trop [Template.scale_bounds (e i) (r i) (v i)]) (by unfold v; is_internal)
  have co := D.codeFire.pull (fun i => Template.fuel (e i) (f i) (v i)) (by unfold v; is_internal)
  have wire : Code (fun i p => foot (Template.wire (e i) (v i) p)) := by
    unfold v
    code_via [
      encodeSmall (fun i => foot (Template.prev (e i) (ival (q i)))),
      encodeSmall (fun i => foot (Template.next (e i) (ival (q i)))),
      encodeSmall (fun i => foot (Template.back (e i) (ival (q i))))]
    intro i j a b c; funext p; cases p <;> assumption
  code_via [encodeTest (fun i => Template.Good (e i) ∧ Damp (r i) ∧ Template.On (e i) (ival (q i))),
    wt,wt2,co,wire]
  intro i j good avg coeff fire branch
  unfold v at *
  funext X Y
  simp only [update]
  split
  swap
  · rename_i h; rw [good] at h
    rw [ite_eq_right h]
  rename_i s
  have t := Eq.mp good s
  rw [ite_eq_left t]
  have cost : D.cost (Template.tag (e i) (r i) (f i) (ival (q i))) =
      D.cost (Template.tag (e j) (r j) (f j) (ival (q j))) := by
    ext
    rw [s.1.cost D s.2.1 s.2.2, t.1.cost D t.2.1 t.2.2, coeff, fire]
  have op :
      (fun p => Y (foot (Template.wire (e i) (ival (q i)) p))) =
      (fun p => Y (foot (Template.wire (e j) (ival (q j)) p))) :=
    funext (fun p => congrArg Y (congrFun branch p))
  rw [cost,op]
  apply Loss.prox_eq
  simp only [fid]
  rw [avg]
  exact Loss.prox_le ..

/-- Exact execution (including as function of starting point) factorizes through small code,
even in variation over ALL templates and numerical parameters. -/
theorem codeRun (e : I → Template) (r : I → ℝˢ) (f : I → Fuel) (q : I → Site)
    (he : IsInternal e := by is_internal)
    (hr : IsInternal r := by is_internal)
    (hf : IsInternal f := by is_internal)
    (hq : IsInternal q := by is_internal) :
    Code (fun i X => D.run (e i) (r i) (f i) X (q i)) := by
  obtain ⟨e,rfl⟩ := he; obtain ⟨r,rfl⟩ := hr; obtain ⟨f,rfl⟩ := hf; obtain ⟨q,rfl⟩ := hq
  have op : Code (fun i v X Y => D.update (e i) (r i) (f i) X Y v) := by
    apply code_pi
    exact D.codeUpdate _ _ _ _
  code_via [op,encodeSmall (fun i => foot (q i))]
  intro i j u t
  funext X
  have s : D.update (e i) (r i) (f i) X = D.update (e j) (r j) (f j) X := by
    funext Y v
    exact congrFun (congrFun (congrFun u v) X) Y
  rw [run,run,s,t]

end OAI.NumberTheory.RankCircuits.Harp.Instrument
