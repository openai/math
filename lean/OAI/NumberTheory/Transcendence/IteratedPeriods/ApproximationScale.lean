module

public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Germ

/-!
# Integer scales for subpower growth

An increasing scale along an ultrafilter defines a logarithmic growth
bound. A quantity is subpower when every positive power of the scale
eventually bounds its norm.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Filter Schanuel.MovingFlags

structure ApproximationScale (Ω : Type) where
  u : Ultrafilter Ω
  k : Ω → ℕ
  large : ∀ i, 2 ≤ k i
  grows : Tendsto k u atTop

namespace ApproximationScale

variable {Ω : Type}

def growthScale (s : ApproximationScale Ω) : LogScale s.u :=
  ⟨fun i => s.k i, tendsto_natCast_atTop_atTop.comp s.grows⟩

/-- Subpower growth in `k`. -/
def Subpower (s : ApproximationScale Ω) {A : Type*} [Norm A] (f : Ω → A) : Prop :=
  s.growthScale.log.Sub (seqGerm s.u f)

variable {A B : Type*} [Norm A] [Norm B]

lemma subpower_iff (s : ApproximationScale Ω) (f : Ω → A) :
    s.Subpower f ↔ ∀ c : ℝ, 0 < c → ∀ᶠ n in s.u, ‖f n‖ ≤ (s.k n : ℝ)^c :=
  s.growthScale.sub_log f

lemma subpower_const (s : ApproximationScale Ω) (a : A) : s.Subpower (fun _ => a) :=
  s.growthScale.log.sub_const a

lemma Subpower.bound {s : ApproximationScale Ω} {f : Ω → A} (hf : s.Subpower f) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in s.u, ‖f n‖ ≤ (s.k n : ℝ)^c :=
  (s.subpower_iff f).mp hf c hc

lemma Subpower.mono {s : ApproximationScale Ω} {f : Ω → A} {g : Ω → B} (hf : s.Subpower f)
    (h : ∀ᶠ n in s.u, ‖g n‖ ≤ ‖f n‖) : s.Subpower g :=
  LogScale.Good.mono hf h

end ApproximationScale

end OAI.NumberTheory.Transcendence.IteratedPeriods
