module

public import OAI.NumberTheory.Transcendence.MumfordTate.E.ExternalDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.A.Seed
import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecRead
import OAI.NumberTheory.Transcendence.Eff.ZMod

/-! # Writing the Algorithm E answers as finite codes -/

namespace OAI.NumberTheory.Transcendence.MumfordTate.E

open Effective Codec

variable (pp : Deep.PP)

private lemma codec_residue :
    Can (ALL (n : ℕ) [NeZero n] (x : ZMod n), codec (.nat x.val) (getE x)) := by
  eff_intro n _ x
  rw [getE_zmod_eq]
  eff

private lemma write_equations :
    Can (ALL (r : Request pp) [ERep r.m], getE r.m.label ⟶ₑ getE r.b ⟶ₑ
      ComputeEquations r.ρ ⟶ₑ r.equations.task) := by
  eff_intro r _ _ _ he
  eff_obtain l hl := he r.b
  · eff
  rw [Request.equations, task_provide]
  eff_use l.1
  rw [task_provide]
  eff_use l.2
  rw [task_require]
  eff_split
  · eff_apply encode (getE l.1 ∧ₑ getE l.2)
    · eff
    · eff
  · exact hl

private lemma write_orbit :
    Can (ALL (r : Request pp) [ERep r.m], getE r.m.label ⟶ₑ getE r.v ⟶ₑ
      OrbitExact r.ρ ⟶ₑ OrbitCongruences r.ρ ⟶ₑ r.orbit.task) := by
  eff_intro r _ _ _ e c
  eff_obtain z hz := e r.v
  · eff
  have hd : NeZero z.2 := ⟨hz.d_pos.ne'⟩
  eff_obtain l hl := c r.v z.1 z.2 hz
  · eff
  · eff
  · eff
  eff_have := can_label_finData _ r.m.label
  · eff
  eff_have : getE z.1.B ∧ₑ getE z.1.s
  · eff_change getE z.1
    eff
  rw [Request.orbit, task_provide]
  eff_use z.1
  eff_apply Codec.can_pair
  · eff_apply encode (getE z.1.B.val) <;> eff
  eff_apply Codec.can_pair
  · eff_apply encode (getE (fun i => decide (i ∈ z.1.s))) <;> eff
  rw [task_provide]
  eff_use z.2
  eff_apply Codec.can_pair
  · eff
  rw [task_require, task_provide]
  eff_split
  · eff_use hd
    rw [task_provide]
    eff_use l
    rw [task_require]
    eff_split
    · eff_apply encode (getE l)
      · eff [codec_residue]
      · eff
    · exact hl
  · exact hz

private lemma write_output :
    Can (ALL (r : Request pp) [ERep r.m], getE r.m.label ⟶ₑ getE r.v ⟶ₑ getE r.b ⟶ₑ
      EffectiveConclusion r.ρ ⟶ₑ r.output.task) := by
  eff_intro r _ _ _ _ h
  eff_obtain he := h
  rw [Request.output, task_require]
  eff_split
  · eff [write_orbit, write_equations]
  · exact he

private def payload (r : Request pp) : Format :=
  .matrix r.i.label r.u.label .rat r.j ∧ₙ
  .matrix r.m.label r.u.label .rat r.q ∧ₙ
  .vec r.m.label .int r.v ∧ₙ
  .nat r.b

private lemma has_input (h : ∀ x : Problem, x.input.Admits) (r : Request pp) :
    r.input.Admits := by
  let := r.i.label.rep
  let := r.u.label.rep
  let := r.m.label.rep
  have li : Eff r.i.label := eff_label _
  have lu : Eff r.u.label := eff_label _
  have lm : Eff r.m.label := eff_label _
  have fi : Can (finData r.i) := by
    eff_apply can_label_finData _ r.i.label; eff
  have fu : Can (finData r.u) := by
    eff_apply can_label_finData _ r.u.label; eff
  have fm : Can (finData r.m) := by
    eff_apply can_label_finData _ r.m.label; eff
  have hj : Eff r.j := Can.of_enumerate (by eff) _
  have hq : Eff r.q := Can.of_enumerate (by eff) _
  have hv : Eff r.v := Can.of_enumerate (by eff) _
  have hb : Eff r.b := Can.of_enumerate (by eff) _
  have := (admits_iff _).mp (h r.toProblem)
  rw [admits_iff, Request.input]
  eff_apply Codec.can_pair
  · eff
  eff_apply Codec.can_pair
  · eff
  eff_apply Codec.can_pair
  · eff
  eff_apply encode (getE r.j ∧ₑ getE r.q ∧ₑ getE r.v ∧ₑ getE r.b) <;> eff

public theorem Algorithm.external [GeneratorInput] (h : Algorithm (geoSeed pp))
    (hp : ∀ x : Problem, x.input.Admits) : External pp where
  input := has_input _ hp
  algorithm := by
    apply Codec.algorithm
    eff_intro r h₀
    eff_have := Codec.can_unpair r.toProblem.input
      (.nat r.u.label.n ∧ₙ .nat r.m.label.n ∧ₙ payload pp r)
    · eff_apply h₀
    eff_have := Expr.unpack r.u.label.n r.m.label.n (payload pp r)
    · eff
    eff_have hparse := (Problem.parse pp) r.toProblem
    · eff
    eff_have pe : r.expr.parsed pp
    · eff
    eff_obtain ri t ht := pe
    let := r.u.label.rep
    let := r.m.label.rep
    eff_have := Label.can_from_size _ r.u.label
    · eff
    eff_have := Label.can_from_size _ r.m.label
    · eff
    eff_have := decode (payload pp r) (getE r.j ∧ₑ getE r.q ∧ₑ getE r.v ∧ₑ getE r.b)
    · unfold payload; eff
    · eff
    eff_apply (write_output pp)
    · eff
    · eff
    · eff
    unfold Algorithm at h
    eff_apply h r.K (.of _) t (.of _) (.of _) r.j r.q r.X ((ht _).mp r.fits) r.ρ r.flag
    · eff
    · eff
    · eff_apply can_label_finData _ r.u.label; eff
    · eff_apply can_label_finData _ r.m.label; eff
    · eff
    · eff

end OAI.NumberTheory.Transcendence.MumfordTate.E
