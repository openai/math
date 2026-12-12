module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactMoves
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactTaylor

/-!
# Ribbon after power-map pullback
-/

@[expose] public section
noncomputable section

open Matrix Polynomial Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Curves RH


open Groups

local notation "qc" => algebraMap ℚ ℂ
local notation "ic" => algebraMap ℤ ℂ
local notation "iq" => algebraMap ℤ ℚ
local notation "cp" => Polynomial.C (R := ℚ)

namespace Power

variable {B : L.Base} {n F I : Type}
  [Fintype n] [DecidableEq n] [Fintype F] [DecidableEq F]
variable {C : L.Base} {e : ℕ} (h : Power B C e)

def ribbon (R : Ribbon C n F I) : Ribbon B n F I where
  basis := R.basis
  mon := R.mon ∘ h.loop
  read := R.read
  write := R.write
  twist := R.twist
  P := R.P ∘ h.route
  N := h.finiteMatrix R.N

variable {R : Ribbon C n F I} {Ω : GL n ℂ}

lemma spans (r : R.Shape Ω) : (h.ribbon R).Spans := by
  have m (p q) : R.mon (p.trans q) = R.mon q * R.mon p :=
    r.travels.loopRep.trans p q
  refine ⟨r.spans.ne, top_unique ?_, top_unique ?_⟩
  · rw [← r.spans.readers]
    apply Submodule.span_mono
    rintro _ ⟨⟨i,p⟩,rfl⟩
    obtain ⟨b,c,⟨c,rfl,hc⟩,t⟩ := h.loops_post p
    refine ⟨(i,b),?_⟩
    change (iq ∘ R.read i) ᵥ* (R.mon (h.loop b)).map iq = _
    rw [t, m, Matrix.map_mul, ← vecMul_vecMul, ← cast_vecMul, r.fixed.reader c hc i]
    rfl

  · rw [← r.spans.writers]
    apply Submodule.span_mono
    rintro _ ⟨⟨i,p⟩,rfl⟩
    obtain ⟨b,c,⟨c,rfl,hc⟩,t⟩ := h.loops_pre p
    refine ⟨(i,b),?_⟩
    rw [Front.writeMove_eq, Front.writeMove_eq]
    change _ *ᵥ (R.mon (h.loop b)).map ic *ᵥ R.pad i = _
    rw [t, m, Matrix.map_mul, ← mulVec_mulVec, r.fixed.writer c hc i]

theorem shape (r : R.Shape Ω) : (h.ribbon R).Shape Ω := by
  have k := h.runs r.runs
  rw [transform_finite] at k
  exact ⟨h.travels r.travels, k, Ribbon.quotient_iff.mpr (fun x => r.snd (h.route x)),
    h.spans r, fun i => (r.reader i).elim fun _ t => ⟨_,t.power h⟩,
    fun i => (r.writer i).elim fun _ t => ⟨_,t.power h⟩⟩

end Power
end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
