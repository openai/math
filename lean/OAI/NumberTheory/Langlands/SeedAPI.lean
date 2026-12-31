module

public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.TanStab
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Stabilizer
public import OAI.NumberTheory.Langlands.Cover
public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.CompactBasic

/-!
# Seed for recognizing the displacement

Paper 2, `fc:M:visible` and input to `fc:M:motion`. In a Lie horizontal cover,
one can fix a **countable** family of code probes making the tangent stabilizer discrete
(no short times or compact kernel) for all sufficiently large primes and all evaluations.
In particular the stabilizer on the cover is also discrete. If these probes pass as tests,
one can extract the motion. This allows recognition even as one varies the qualifying
label and adds other probes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith FundamentalCurve Jet Filter

variable {R : Arith} [R.NeutralTensor] {G : Type} [Group G]

namespace WireSys.SubRightAct

variable (D : R.wires.SubRightAct (TimeGroup G))

/-- Probe by all translates of a wire cut. -/
def probe (X : R.N) (x : R.wires.pred X) : Probe R G :=
  ⟨R.ofN X, fun z => D.eval z x⟩

/-- Probes from every wire cut in the system. -/
def probes : Set (Probe R G) := {q | ∃ X x, D.sub.mem x ∧ D.probe X x = q}

theorem probe_mem (X : R.N) {x} (hx : D.sub.mem x) : D.probe X x ∈ D.probes :=
  ⟨X,x,hx,rfl⟩

theorem tanStab_iff {v : R.Place} (s : Specialization v) (e : v.Eval) (g) :
    D.TanStab s e g ↔ Stabilizes D.probes s e g := by
  constructor
  · rintro h _ ⟨X,x,_,rfl⟩ z
    change e.tanDist s (R.ofN X) (D.eval z x) (D.eval (z*g) x) = 0
    rw [D.eval_mul]
    exact h _ _ (D.eval_mem ..)
  · intro h X x hx
    have h' := h.oneTest (D.probe_mem X hx)
    change e.tanDist s (R.ofN X) (D.eval 1 x) (D.eval g x) = 0 at h'
    rwa [D.eval_one hx] at h'

theorem shift_probe (X : R.N) (x : R.wires.pred X) (z) :
    (D.probe X x).shift z = D.probe X (D.eval z x) := by
  unfold Probe.shift probe
  simp [D.eval_mul]

theorem shift_mem {q} (h : q ∈ D.probes) (z) : q.shift z ∈ D.probes := by
  obtain ⟨X,x,_,rfl⟩ := h
  rw [shift_probe]
  exact D.probe_mem _ (D.eval_mem ..)

theorem probe_continuous [TopologicalSpace G] (h : D.IsContinuous) :
    ∀ q ∈ D.probes, Continuous q.Y := by
  rintro _ ⟨X,x,_,rfl⟩
  exact h.eval x

end WireSys.SubRightAct

namespace FundamentalCurve.Jet

variable [TopologicalSpace G] (P : PrimePlaces R)
variable (D : R.wires.SubRightAct (TimeGroup G)) (Q : Set (Probe R G))

structure Seed : Prop where
  countable : Q.Countable
  member : ∀ q ∈ Q, ∃ X x, D.sub.mem x ∧ R.wireDeg x ≠ ⊥ ∧ D.probe X x = q
  continuous : ∀ q ∈ Q, Continuous q.Y
  shift_dense : ∀ q ∈ Q, Dense {z | q.shift z ∈ Q}
  thin : ∀ᶠ p in cofinite, ThinStab Q P p

class VisibilityAPI : Prop where
  seed : ∀ (B : Base) [B.Valid] [B.R.NeutralTensor] {G : Type}
    [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
    (D : B.R.wires.SubRightAct (TimeGroup G)),
    IsCover B D → ∃ Q, Seed B.P D Q

variable {P D Q}

theorem Seed.stab {v : R.Place} {s : Specialization v} (h : Seed P D Q)
    {e z} (hh : D.TanStab s e z) : Stabilizes Q s e z := by
  intro q hq
  obtain ⟨X,x,hx,_,rfl⟩ := h.member q hq
  exact (D.tanStab_iff s e z).mp hh _ (D.probe_mem _ hx)

variable [TangentAPI] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem Seed.extract (h : Seed P D Q) {L} {t : Tape P L} {l : t.Label G}
    (hr : RecoveryLaws l) (ht : ∀ q ∈ Q, Tested l q.C q.Y)
    {p} [(P.spec p).Good] (hp : p ∈ t.uses) (hs : ThinStab Q P p) :
    ∃ g, l.LocalAt p g ∧ Continuous g ∧ ∀ e, Stabilizes Q (P.spec p) e (pitch p (g e)) :=
  hs.extract _ h.continuous h.shift_dense ht hr hp

end FundamentalCurve.Jet
end OAI.NumberTheory.Langlands
