module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Aperture
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Octave
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.ApertureOps

/-!
# Orbit cylinders from a bounded pixel

Peel/weather masks determined by per-pitch tags on all integer translates
at once. There are only finitely many genuine rays at any one band; their
masks are finite intersections of shadows (step visits a location cell).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open ArithmeticIntersections

variable {g : Geo}

lemma bandwidth_lt (p : Nat.Primes) : bandwidth < logPrime p := by
  have h : (2:ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.property.two_le
  calc
    _ < 1 - (2 : ℝ)⁻¹ := by norm_num [bandwidth]
    _ ≤ Real.log 2 := Real.one_sub_inv_le_log_of_pos (by norm_num)
    _ ≤ _ := Real.log_le_log (by norm_num) h

@[simp] lemma step_zero (K : Sky) (p k z) : step K p k z 0 = z := by simp [step]

lemma step_mem {K : Sky} (p k z a i) :
    (step K p k z i).1.toAdd ∈ (pitched p a i).region ↔ z.1.toAdd ∈ a.region := by
  simp [time_step,pitched,FBand.region,FBand.shift]

lemma step_unique {K : Sky} {p k z} {a : Arc} {i j}
    (hi : (step K p k z i).1.toAdd ∈ a.region)
    (hj : (step K p k z j).1.toAdd ∈ a.region) : i = j := by
  wlog h : i ≤ j generalizing i j
  · exact (this hj hi (not_le.mp h).le).symm
  by_contra ne
  have hj' : (i : ℝ)+1 ≤ j := by exact_mod_cast Int.add_one_le_of_lt (lt_of_le_of_ne h ne)
  rw [time_step] at hi hj
  linarith [a.short, hi.1, hj.2, bandwidth_lt p,
    mul_le_mul_of_nonneg_right hj' (logPrime_pos p).le]

/-- True rays indexed by actual visible elements. -/
abbrev Rays (g : Geo) (p : Nat.Primes) (a : Arc) :=
  {τ : Ray g // TrueAt p a τ}

def traceRay (g : Geo) (p : Nat.Primes) (k : g.K.G) (z : g.K.Z) : Ray g :=
  fun i => g.C.tag (step g.K p k z i)

variable {p : Nat.Primes} {a b : Arc} {k : g.K.G} {z : g.K.Z}

lemma trace_trueAt (hz : z.1.toAdd ∈ a.region) : TrueAt p a (traceRay g p k z) :=
  ⟨z, k, hz, fun _ => rfl⟩

lemma rays_nonempty (g : Geo) (p) (a) : Nonempty (Rays g p a) := by
  let z : g.K.Z := (Multiplicative.ofAdd a.hi, 1)
  exact ⟨⟨traceRay g p 1 z, trace_trueAt ⟨a.lt, le_rfl⟩⟩⟩

/-- An orbit hits the band, with a specified ray. -/
def Visits (p : Nat.Primes) (a : Arc) (τ : Ray g) (k : g.K.G) (z : g.K.Z) : Prop :=
  ∃ i, (step g.K p k z i).1.toAdd ∈ a.region ∧ traceRay g p k (step g.K p k z i) = τ

variable {τ τ' : Ray g}

theorem Visits.unique (h : Visits p a τ k z) (h' : Visits p a τ' k z) : τ = τ' := by
  obtain ⟨i,hi,rfl⟩ := h
  obtain ⟨j,hj,rfl⟩ := h'
  rw [step_unique hi hj]

theorem Visits.trueAt (h : Visits p a τ k z) : TrueAt p a τ := by
  obtain ⟨_,hi,rfl⟩ := h
  exact trace_trueAt hi

lemma Visits.up (h : Visits p a τ k z) (hab : a ≤ b) : Visits p b τ k z := by
  obtain ⟨i,hi,e⟩ := h
  exact ⟨i, ⟨hab.1.trans_lt hi.1, hi.2.trans hab.2⟩, e⟩

lemma visits_trace (hz : z.1.toAdd ∈ a.region) : Visits p a (traceRay g p k z) k z :=
  ⟨0, by rw [step_zero]; exact ⟨hz, rfl⟩⟩

lemma visits_iff {j} (hj : (step g.K p k z j).1.toAdd ∈ a.region) :
    Visits p a τ k z ↔ traceRay g p k (step g.K p k z j) = τ :=
  ⟨fun h => Visits.unique ⟨j, hj, rfl⟩ h, fun e => ⟨j, hj, e⟩⟩

lemma visits_trace_iff (hz : z.1.toAdd ∈ a.region) :
    Visits p a τ k z ↔ traceRay g p k z = τ :=
  ⟨fun h => (visits_trace hz).unique h, by rintro rfl; exact visits_trace hz⟩

lemma visits_pitch {i} : Visits p (pitched p a i) τ k z ↔ Visits p a (rebase i τ) k z := by
  constructor
  · rintro ⟨j,hj,e⟩
    refine ⟨j-i, (step_mem p k _ a i).mp ?_, ?_⟩
    · rw [← step_add, sub_add_cancel]
      exact hj
    · rw [← e]
      funext l
      unfold rebase traceRay
      rw [← step_add, ← step_add, show j-i+l = j+(l-i) by omega]

  · rintro ⟨j,hj,e⟩
    refine ⟨j+i, ?_, ?_⟩
    · rwa [step_add, step_mem]
    · funext l
      unfold traceRay
      rw [← step_add, show j+i+l = j+(l+i) by omega, step_add]
      change traceRay _ _ _ _ _ = _
      rw [e, rebase, add_sub_cancel_right]

lemma Visits.pitch_tag {i} (h : Visits p a τ k z)
    (hz : z.1.toAdd ∈ (pitched p a i).region) : g.C.tag z = τ i := by
  rw [((visits_pitch.mp (visits_trace hz)).unique h).symm,
    rebase, sub_self, traceRay, step_zero]

lemma visits_pitch_trace {i} (hz : z.1.toAdd ∈ (pitched p a i).region) :
    Visits p a τ k z ↔ rebase i (traceRay g p k z) = τ :=
  ⟨(visits_pitch.mp (visits_trace hz)).unique,
    by rintro rfl; exact visits_pitch.mp (visits_trace hz)⟩

theorem TrueAt.up (h : TrueAt p a τ) (hab : a ≤ b) : TrueAt p b τ := by
  obtain ⟨z,k,hz,e⟩ := h
  exact ⟨z,k,⟨hab.1.trans_lt hz.1, hz.2.trans hab.2⟩,e⟩

theorem distinguishing (h : g.C.FiniteSpan) (p : Nat.Primes) (a : Arc) :
    ∃ s : Finset ℤ, 0 ∈ s ∧ ∀ τ : Ray g, TrueAt p a τ →
      ∀ τ' : Ray g, TrueAt p a τ' → (∀ i ∈ s, τ i = τ' i) → τ = τ' := by
  obtain ⟨L,t,hL⟩ := h
  obtain ⟨m,hm⟩ := exists_int_lt ((-L - a.hi) / logPrime p)
  obtain ⟨n,hn⟩ := exists_int_gt ((L - a.lo) / logPrime p)
  rw [lt_div_iff₀ (logPrime_pos p)] at hm
  rw [div_lt_iff₀ (logPrime_pos p)] at hn
  refine ⟨insert 0 (Finset.Icc m n), Finset.mem_insert_self .., ?_⟩
  intro τ h τ' h' e
  funext i
  by_cases hi : i ∈ Finset.Icc m n
  · exact e i (Finset.mem_insert_of_mem hi)
  suffices ∀ τ : Ray g, TrueAt p a τ → τ i = t from
    (this _ h).trans (this _ h').symm
  rintro ν ⟨z,k,hz,e⟩
  rw [← e]
  apply hL
  rw [time_step, lt_abs]
  rw [Finset.mem_Icc, not_and_or] at hi
  rcases hi with hi | hi
  · right
    have hi' : (i:ℝ) < m := by exact_mod_cast not_le.mp hi
    linarith [hz.2, mul_lt_mul_of_pos_right hi' (logPrime_pos p)]
  · left
    have hi' : (n:ℝ) < i := by exact_mod_cast not_le.mp hi
    linarith [hz.1, mul_lt_mul_of_pos_right hi' (logPrime_pos p)]

lemma rays_finite (h : g.C.FiniteSpan) (p : Nat.Primes) (a : Arc) : Finite (Rays g p a) := by
  obtain ⟨s,_,hs⟩ := distinguishing h p a
  let f (τ : Rays g p a) (i : s) := τ.val i
  exact Finite.of_injective f fun τ τ' e => Subtype.ext <|
    hs _ τ.property _ τ'.property fun i hi => congrFun e ⟨i,hi⟩

lemma visits_shadows (h : g.C.FiniteSpan) (p : Nat.Primes) (a : Arc) :
    ∃ s : Finset ℤ, ∀ τ : Ray g, TrueAt p a τ → ∀ k z,
      (Visits p a τ k z ↔ ∀ i ∈ s, ∃ j,
        (step g.K p k z j).1.toAdd ∈ (pitched p a i).region ∧
        g.C.tag (step g.K p k z j) = τ i) := by
  obtain ⟨s,zs,hs⟩ := distinguishing h p a
  refine ⟨s,fun τ ht k z => ⟨?_,?_⟩⟩
  · rintro ⟨n,hn,rfl⟩ i _
    refine ⟨n+i,?_⟩
    rw [step_add, step_mem]
    exact ⟨hn,rfl⟩
  · intro hits
    obtain ⟨n,hn,_⟩ := hits 0 zs
    rw [pitch_zero] at hn
    refine ⟨n, hn, hs _ (trace_trueAt hn) _ ht fun i hi => ?_⟩
    obtain ⟨j,hj,e⟩ := hits i hi
    rw [traceRay, ← step_add, step_unique (i := n + i) _ hj]
    · exact e
    · rwa [step_add, step_mem]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
