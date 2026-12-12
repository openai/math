module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.ExpectedBounds
public import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Scales

/-!
# Choosing samples and phases

Each request has a phase space and a system of expected upper bounds.
An ultrafilter refinement gives a sample and phases satisfying each fixed
test whose failure bound is negligible compared with the packet mass.
A mandatory condition on samples can be imposed under the same bound.

Adapts the archimedean calibration selection argument.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

open OAI.NumberTheory.Transcendence.Schanuel.Calibration Filter Classical

variable {A : Type}

structure SelectionProblem (U : Ultrafilter A) (S Q : Type) where
  m : A → ℝ
  pos (a) : 0 < m a
  Ω : A → ℕ → Type 1
  Z : Q → A → ℕ → Type
  [phase (q a b) : Nonempty (Z q a b)]
  expectationSpace (a b) : ExpectationSpace (Ω a b)
  bounds (q a b) : ExpectedBounds (expectationSpace a b) (Z q a b)
  packet (a b) : S → Ω a b → Prop
  must (a b) : Ω a b → Prop
  mass : ∀ᶠ a in U, ∀ b s, m a ≤ (expectationSpace a b).failureProbability (fun x => ¬ packet a b s x)
  low : ∀ᶠ a in U, ∀ᶠ b in cloud, (expectationSpace a b).failureProbability (must a b) ≤ (1/4) * m a

attribute [instance] SelectionProblem.phase

namespace SelectionProblem

variable {U : Ultrafilter A} {S Q : Type} (d : SelectionProblem U S Q)

abbrev Request (q : Q) := ∀ a b, d.Ω a b → d.Z q a b → Prop

def HasSmallFailure (q : Q) (R : d.Request q) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ a in U, ∀ᶠ b in cloud,
    (d.bounds q a b).HasFailureBound (R a b) (ε * d.m a)

/-- Selection on a refined macro ultrafilter. -/
structure Selection where
  I : Type
  V : Ultrafilter I
  a : I → A
  tends : Tendsto a V U
  x (i : I) (b : ℕ) (s : S) : d.Ω (a i) b
  z (q : Q) (i : I) (b : ℕ) (s : S) : d.Z q (a i) b
  mem (i b s) : d.packet (a i) b s (x i b s)
  required (i s) : ∀ᶠ b in cloud, d.must (a i) b (x i b s)
  pass (q : Q) (R : d.Request q) : d.HasSmallFailure q R →
    ∀ᶠ i in V, ∀ s, ∀ᶠ b in cloud, R (a i) b (x i b s) (z q i b s)

namespace HasSmallFailure
variable {q : Q}

lemma trivial : d.HasSmallFailure q (fun _ _ _ _ => True) :=
  fun _ h => .of_forall fun a => .of_forall fun b =>
    (d.bounds q a b).hasFailureBound_true.mono (mul_nonneg h.le (d.pos _).le)

variable {d}

lemma and {R R' : d.Request q} (h : d.HasSmallFailure q R) (k : d.HasSmallFailure q R') :
    d.HasSmallFailure q (fun a b x z => R a b x z ∧ R' a b x z) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with a h₁ h₂
  filter_upwards [h₁, h₂] with b ha hb
  exact (ha.and hb).mono (by rw [← add_mul, add_halves])

end HasSmallFailure

private abbrev ScaledFamily := ∀ q, {R : d.Request q // d.HasSmallFailure q R}

private abbrev Choice (a : A) (b : ℕ) (s : S) :=
  {x : d.Ω a b // d.packet a b s x} × (∀ q, d.Z q a b)

private abbrev Picks (a : A) :=
  {v : ∀ s b, d.Choice a b s //
    ∀ s, ∀ᶠ b in cloud, d.must a b (v s b).1}

private def passes (w : Finset Q) (r : d.ScaledFamily) {a : A} (v : d.Picks a) : Prop :=
  ∀ s, ∀ᶠ b in cloud, ∀ q ∈ w, (r q).val a b (v.1 s b).1 ((v.1 s b).2 q)

private lemma risk_batch (r : d.ScaledFamily) (w : Finset Q) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ a in U, ∀ᶠ b in cloud,
      (d.expectationSpace a b).failureProbability (fun x => ∀ q ∈ w, ∃ z, (r q).val a b x z) ≤ ε * d.m a := by
  induction w using Finset.induction_on generalizing ε with
  | empty =>
    refine .of_forall fun a => .of_forall fun b => ?_
    simpa [ExpectationSpace.failureProbability_true] using mul_nonneg hε.le (d.pos a).le
  | @insert q w _ ih =>
    filter_upwards [(r q).property _ (half_pos hε), ih _ (half_pos hε)] with a h k
    filter_upwards [h, k] with b hrequest kk
    simp only [Finset.forall_mem_insert]
    exact ((d.expectationSpace a b).failureProbability_and_le_add _ _).trans
      ((add_le_add hrequest.failureProbability kk).trans (by rw [← add_mul, add_halves]))

private lemma feasible (w : Finset Q) (r : d.ScaledFamily) :
    ∀ᶠ a in U, ∃ v : d.Picks a, d.passes w r v := by
  filter_upwards [d.mass, d.low, risk_batch d r w (1/4) (by norm_num)]
    with a mass lo risk
  have : ∀ b s, Nonempty (d.Choice a b s) := by
    intro b s
    obtain ⟨x, hx, _⟩ := (d.expectationSpace a b).overlap (d.packet a b s) (fun _ => True)
      (by rw [ExpectationSpace.failureProbability_true]; exact (d.pos a).trans_le (mass b s))
    exact ⟨⟨x, hx⟩, fun q => Classical.ofNonempty⟩
  have per (s) : ∃ v : ∀ b, d.Choice a b s,
      ∀ᶠ b in cloud,
        d.must a b (v b).1 ∧ ∀ q ∈ w, (r q).val a b (v b).1 ((v b).2 q) := by
    let R := fun b (c : d.Choice a b s) =>
      d.must a b c.1 ∧ ∀ q ∈ w, (r q).val a b c.1 (c.2 q)
    refine ⟨fun b => Classical.epsilon (R b), ?_⟩
    filter_upwards [lo, risk] with b hlo hr
    obtain ⟨x, hx, hm, he⟩ := (d.expectationSpace a b).overlap (d.packet a b s)
      (fun x => d.must a b x ∧ ∀ q ∈ w, ∃ z, (r q).val a b x z)
      ((((d.expectationSpace a b).failureProbability_and_le_add _ _).trans (add_le_add hlo hr)).trans_lt
        (by linarith only [mass b s, d.pos a]))
    exact Classical.epsilon_spec (p := R b) ⟨⟨⟨x, hx⟩, fun q => Classical.epsilon ((r q).val a b x)⟩, hm,
      fun q hq => Classical.epsilon_spec (he q hq)⟩
  choose v hv using per
  exact ⟨⟨v, fun s => (hv s).mono fun _ h => h.1⟩, fun s => (hv s).mono fun _ h => h.2⟩

theorem nonempty_selection [∀ a b, Small.{0} (d.Ω a b)] : Nonempty d.Selection := by
  let T := (a : A) × d.Picks a
  let I := Shrink.{0} T
  let e : I ≃ T := (equivShrink _).symm
  let a (i : I) := (e i).1
  let v (i : I) : d.Picks (a i) := (e i).2
  let empty : d.ScaledFamily := fun _ => ⟨_, HasSmallFailure.trivial d⟩
  have basis : IsBasis (fun req : Set A × Finset Q × d.ScaledFamily => req.1 ∈ U)
      (fun req => {i | a i ∈ req.1 ∧ d.passes req.2.1 req.2.2 (v i)}) := by
    refine ⟨⟨(_, ∅, empty), univ_mem⟩, ?_⟩
    rintro ⟨s, w, r⟩ ⟨t, w', r'⟩ hs ht
    refine ⟨(s ∩ t, w ∪ w', fun q => ⟨_, (r q).property.and (r' q).property⟩),
      inter_mem hs ht, ?_⟩
    rintro i ⟨⟨hi, hi'⟩, h⟩
    exact ⟨⟨hi, fun l => (h l).mono fun _ hb q hq =>
      (hb q (Finset.mem_union.mpr (.inl hq))).1⟩,
      hi', fun l => (h l).mono fun _ hb q hq =>
      (hb q (Finset.mem_union.mpr (.inr hq))).2⟩
  have : basis.filter.NeBot := by
    rw [basis.hasBasis.neBot_iff]
    rintro ⟨s, w, r⟩ hs
    have h : ∀ᶠ a in U, a ∈ s := hs
    obtain ⟨c, hc, p, hp⟩ := (h.and (feasible d w r)).exists
    obtain ⟨i, hi⟩ := e.surjective ⟨c, p⟩
    refine ⟨i, ?_⟩
    change (e i).1 ∈ s ∧ d.passes w r (e i).2
    rw [hi]
    exact ⟨hc, hp⟩
  let V := Ultrafilter.of basis.filter
  have event (s : Set A) (hs : s ∈ U) (w : Finset Q) (r : d.ScaledFamily) :
      ∀ᶠ i in V, a i ∈ s ∧ d.passes w r (v i) :=
    Ultrafilter.of_le _ (basis.hasBasis.mem_of_mem (i := (s,w,r)) hs)
  refine ⟨{
    I, V, a
    tends := fun s hs => (event s hs ∅ empty).mono fun _ h => h.1
    x i b s := ((v i).1 s b).1
    z q i b s := ((v i).1 s b).2 q
    mem i b s := ((v i).1 s b).1.2
    required i := (v i).2
    pass := ?_ }⟩
  intro q R h
  filter_upwards [event _ univ_mem {q} (Function.update empty q ⟨R, h⟩)] with i hi s
  filter_upwards [hi.2 s] with b hb
  have ok := hb q (Finset.mem_singleton_self q)
  rw [Function.update_self] at ok
  exact ok

namespace Selection

variable {d}

lemma reliable (w : d.Selection) (q : Q)
    (r : ∀ a b, d.Ω a b → Prop)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ a in U, ∀ᶠ b in cloud,
      (d.expectationSpace a b).failureProbability (r a b) ≤ ε * d.m a) :
    ∀ᶠ i in w.V, ∀ s, ∀ᶠ b in cloud, r (w.a i) b (w.x i b s) :=
  w.pass q (fun a b x _ => r a b x) fun ε hε =>
    (h ε hε).mono fun a ha => ha.mono fun b hb =>
      ((d.bounds q a b).hasFailureBound _).mono hb

lemma reflect (w : d.Selection) (P : A → Prop)
    (h : ∀ᶠ i in w.V, P (w.a i)) : ∀ᶠ a in U, P a := by
  by_contra g
  have e : ∀ᶠ a in U, ¬ P a := Ultrafilter.eventually_not.mpr g
  obtain ⟨_, hp, hn⟩ := (h.and (w.tends.eventually e)).exists
  exact hn hp

end Selection
end SelectionProblem
end OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling
