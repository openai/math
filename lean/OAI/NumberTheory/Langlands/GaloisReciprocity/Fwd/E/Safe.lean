module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Audit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Max
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.SoftGaussian
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.Gaussian
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.Gas
import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Ask

/-! Supplying soft bounds for pulse projection. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Physics Pitch _root_.Filter
open scoped Topology

variable {P : Seed} {I : Type} {U : UFrame I}

namespace Station

variable (e : Station P)

/-- Moderate-size static experiment. -/
structure Safe {A : Alphabet} (x : e.g.S.Flag A) : Prop where
  passive : x ∈ Set.range e.c.embed
  size : dist x 0 ≤ e.cycle

namespace Healthy

variable {e} (h : e.Healthy) {A B : Alphabet}
include h

lemma safe_gas {x : EN.State e.c.G A} (l : dist (e.showGas x) 0 ≤ e.cycle) :
    e.Safe (e.showGas x) :=
  ⟨⟨_, (h.valid.gas_eq e.W x).symm⟩, l⟩

lemma safe_tag {p : Port A B} {t} (l : dist (e.c.tag p t) 0 ≤ e.cycle) :
    e.Safe (e.c.tag p t) :=
  ⟨⟨_, (h.valid.tag_eq p t).symm⟩, l⟩

lemma le_cycle : e.H ≤ e.cycle := by
  simpa [cycle] using h.mono (by decide : 1 ≤ 40)

lemma safe_dark (p : Port e.hidden A) : e.Safe (e.dark p) :=
  h.safe_tag ((h.dark_le p).trans h.le_cycle)

lemma safe_initial : e.Safe e.initial :=
  h.safe_tag (h.initial_le.trans (h.mono (by decide)))

lemma safe_scalar (j t) : e.Safe (e.showGas (e.scalar j t)) :=
  h.safe_gas ((h.gas_le j t).trans h.le_cycle)

lemma safe_cooled {t} (ht : |t| ≤ e.H ^ 21) (j) :
    e.Safe (e.showGas (e.cooled j t)) := by
  refine h.safe_gas ((h.gas_cooled j t).trans ?_)
  unfold cycle
  linarith only [h.gain 21 40, h.gain 1 40, ht, h.xm, h.unit 40]

lemma safe_pivot (p : Port e.hidden A) (b r) : e.Safe (pivot e.c p b r) := by
  have := h.nt
  exact h.safe_tag ((pivot_norm p b h.valid r).le.trans (h.one.trans h.le_cycle))

lemma safe_wire (p : Port e.wire A) {t} (ht : |t| ≤ e.cycle) :
    e.Safe (e.c.tag p (t * temp e.W)) := by
  have := h.nt
  exact h.safe_tag ((tag_wire_norm h.valid p t).le.trans ht)

lemma safe_shift (p : Port e.hidden A) {a} (ha : 0 ≤ a) :
    e.Safe (e.c.tag p (P.Δ a * temp e.W)) := by
  have := h.nt
  apply h.safe_tag
  rw [tag_group_norm _ h.valid, abs_of_pos (P.Δ_pos ..)]
  exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (P.Δ_le ha)).trans
    (h.sqrt_dim.trans h.le_cycle)

end Healthy
end Station

namespace Farm

open Analysis.Langlands

variable (f : Farm P U)

def bound (i) := (f i).M * (f i).cycle

lemma moderate_bound : Moderate f.s.M (U.cls f.bound) := by
  have g : U.cls f.bound = f.s.M * U.cls (fun i => (f i).cycle) := by
    unfold Frame.M
    ultra with i
    rfl
  rw [g]
  exact moderate_self.mul (f.moderate_H 40)

namespace Healthy

variable {f} (h : f.Healthy) {A : I → Alphabet}
include h

lemma cycle_pos : 0 < U.cls (fun i => (f i).cycle) := by
  ultra [h.ok] with i hi
  exact hi.cycle_pos

lemma bound_pos : 0 < U.cls f.bound := by
  ultra [h.ok] with i hi
  exact mul_pos hi.large.pos hi.cycle_pos

lemma soft_safe {x : ∀ i, (f i).g.S.Flag (A i)} (hx : ∀ᶠ i in U.f, (f i).Safe (x i)) :
    f.s.Soft f.bound x := by
  refine f.s.soft_gaussian h.cycle_pos (f.moderate_H 40) ?_
  filter_upwards [h.ok, hx] with i hi hx
  obtain ⟨z, hz⟩ := hx.passive
  rw [← hz]
  refine ⟨_, hi.valid.law_embed z, ?_⟩
  rw [← hi.valid.pairing_embed, pairing_self, Real.coe_toNNReal _ (sq_nonneg _)]
  exact pow_le_pow_left₀ dist_nonneg ((congrArg (dist · 0) hz).le.trans hx.size) _

lemma tame_safe {x : ∀ i, (f i).g.S.Flag (A i)} (hx : ∀ᶠ i in U.f, (f i).Safe (x i)) :
    f.s.Tame x :=
  ⟨_, f.moderate_bound, h.soft_safe hx⟩

lemma test_uniform (p : ∀ i, Port (f i).hidden (A i)) :
    f.s.Uniform (g := f.geo) (fun i => (f i).test (p i)) :=
  ⟨_, f.moderate_bound, fun _ => h.soft_safe (h.ok.mono fun _ hi => hi.safe_pivot ..)⟩

lemma pulse_safe (y : f.State) {a} (ha : 0 ≤ a) :
    f.s.Safe (g := f.geo) (fun i => (y i).pulse a) f.bound := by
  refine ⟨Eventually.of_forall fun _ => ⟨zero_le_one, le_rfl⟩, ?_, ?_, ?_, ?_⟩
  · exact h.soft_safe (h.ok.mono fun _ hi => hi.safe_scalar ..)
  · exact h.soft_safe (h.ok.mono fun _ hi => hi.safe_wire _ (by rw [abs_neg, abs_of_pos hi.cycle_pos]))
  · exact h.soft_safe (h.ok.mono fun _ hi => hi.safe_wire _ (abs_of_pos hi.cycle_pos).le)
  · exact h.soft_safe (h.ok.mono fun _ hi => hi.safe_shift _ ha)

end Healthy
end Farm

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
