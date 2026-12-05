module

public import OAI.Yamabe.Boundary.TraceDef
public import OAI.Yamabe.Sobolev.EvalDefs
public import OAI.Yamabe.Manifolds.Space.Smoothness
public import OAI.Yamabe.Sobolev.Eval
public import OAI.Yamabe.Sobolev.Order
public import OAI.Yamabe.Manifolds.Space.Local

namespace OAI

@[expose] public section
noncomputable section

namespace Yamabe.Boundary

open Filter Topology
open Yamabe.Sobolev Yamabe.Manifolds

local notation "T" => UnitAddTorus (Fin 3)

variable {P E : Type*} [TopologicalSpace P] [Space P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pack a function on the boundary torus into the trace space.
Junk value outside the trace space. -/
def Trace.pack (m : ℕ) (f : T → E) : Trace m E :=
  modeOf _ f

/-- Membership in the trace Sobolev space. Use at high regularity only. -/
def IsTrace (m : ℕ) (f : T → E) : Prop :=
  ∃ a : Trace m E, a.eval = f

/-- Smoothness within parameters of a family of boundary data
in the trace Sobolev space. Use at high regularity only. -/
def TraceFamilyWithin (n : ℕ∞) (m : ℕ) (f : P → T → E) (s : Set P) (p : P) : Prop :=
  ∃ a : P → Trace m E, SmoothWithin n a s p ∧
    ∀ᶠ q in 𝓝[insert p s] p, (a q).eval = f q

abbrev TraceFamilyAt (n : ℕ∞) (m : ℕ) (f : P → T → E) (p : P) : Prop :=
  TraceFamilyWithin n m f Set.univ p

end Yamabe.Boundary

end
end
end OAI

namespace OAI

/-!
Continuity and algebraic properties of Sobolev traces.
-/

public noncomputable section

namespace Yamabe.Boundary

open Filter Set Topology
open Yamabe.Sobolev Yamabe.Manifolds

local notation "T" => UnitAddTorus (Fin 3)

variable {P E F : Type*} [TopologicalSpace P] [Space P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {m : ℕ} {n : ℕ∞} {f f' : P → T → E} {s : Set P} {p : P}

section

omit [FiniteDimensional ℝ E]

lemma Trace.isTrace_eval (a : Trace m E) : IsTrace m a.eval := ⟨a, rfl⟩

lemma traceFamilyWithin_eval {a : P → Trace m E} (h : SmoothWithin n a s p) :
    TraceFamilyWithin n m (fun q => (a q).eval) s p :=
  ⟨a, h, Eventually.of_forall fun _ => rfl⟩

lemma TraceFamilyWithin.eventually_isTrace (hf : TraceFamilyWithin n m f s p) :
    ∀ᶠ q in 𝓝[insert p s] p, IsTrace m (f q) := by
  obtain ⟨a, _, h⟩ := hf
  exact h.mono fun q hq => ⟨a q, hq⟩

lemma TraceFamilyWithin.isTrace (hf : TraceFamilyWithin n m f s p) : IsTrace m (f p) :=
  hf.eventually_isTrace.self_of_nhdsWithin (mem_insert ..)

lemma TraceFamilyWithin.congr_of_eventuallyEq_insert (hf : TraceFamilyWithin n m f s p)
    (he : f' =ᶠ[𝓝[insert p s] p] f) : TraceFamilyWithin n m f' s p := by
  obtain ⟨a, ha, h⟩ := hf
  exact ⟨a, ha, (h.and he).mono fun _ hx => hx.1.trans hx.2.symm⟩

lemma TraceFamilyWithin.mono (hf : TraceFamilyWithin n m f s p) {t : Set P} (ht : t ⊆ s) :
    TraceFamilyWithin n m f t p := by
  obtain ⟨a, ha, h⟩ := hf
  exact ⟨a, ha.mono ht, h.filter_mono (nhdsWithin_mono p (insert_subset_insert ht))⟩

lemma TraceFamilyWithin.of_le (hf : TraceFamilyWithin n m f s p) {k : ℕ∞} (hk : k ≤ n) :
    TraceFamilyWithin k m f s p := by
  obtain ⟨a, ha, h⟩ := hf
  exact ⟨a, ha.of_le hk, h⟩

end

variable [HighOrder m]

lemma Trace.bound (m : ℕ) [HighOrder m] :
    (Fintype.card (Fin 3) : ℝ) / 2 < (m : ℝ) - 1 / 2 := by
  have h : (16 : ℝ) ≤ m := by exact_mod_cast high_order m
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  linarith

lemma Trace.bound0 (m : ℕ) [HighOrder m] : 0 ≤ (m : ℝ) - 1 / 2 :=
  le_trans (by positivity) (Trace.bound m).le

lemma Trace.ext_eval {a b : Trace m E} (h : ∀ x, a.eval x = b.eval x) : a = b :=
  Modes.eval_injective (Trace.bound m) (funext h)

lemma Trace.pack_eval (a : Trace m E) : Trace.pack m a.eval = a := by
  have h := a.hartleyCoefficient_eval (Trace.bound m)
  exact Modes.ext ((coef_modeOf (by rw [h]; exact a.mem)).trans h)

lemma IsTrace.eval_pack {u : T → E} (hu : IsTrace m u) : (Trace.pack m u).eval = u := by
  obtain ⟨a, rfl⟩ := hu
  rw [Trace.pack_eval]

lemma IsTrace.coef_pack {u : T → E} (hu : IsTrace m u) :
    (Trace.pack m u).coef = hartleyCoefficient u :=
  (Eq.symm ((Trace.pack m u).hartleyCoefficient_eval (Trace.bound m))).trans (congrArg hartleyCoefficient hu.eval_pack)

lemma IsTrace.continuous {u : T → E} (hu : IsTrace m u) : Continuous u := by
  obtain ⟨a, rfl⟩ := hu
  exact a.continuous_eval (Trace.bound m)

lemma isTrace_iff {u : T → E} :
    IsTrace m u ↔ Continuous u ∧ WeightedSquareSummable ((m : ℝ) - 1 / 2) (hartleyCoefficient u) := by
  constructor
  · intro hu
    exact ⟨hu.continuous, hu.coef_pack ▸ (Trace.pack m u).mem⟩
  · rintro ⟨hc, hu⟩
    exact ⟨_, eval_modeOf (Trace.bound m) hc hu⟩

lemma TraceFamilyWithin.pack (hf : TraceFamilyWithin n m f s p) : SmoothWithin n
    (fun q => Trace.pack m (f q)) s p := by
  obtain ⟨a, ha, h⟩ := hf
  refine ha.congr_of_eventuallyEq_insert ?_
  filter_upwards [h] with q hq
  rw [← hq, Trace.pack_eval]

lemma traceFamilyWithin_iff :
    TraceFamilyWithin n m f s p ↔ SmoothWithin n (fun q => Trace.pack m (f q)) s p ∧
      ∀ᶠ q in 𝓝[insert p s] p, IsTrace m (f q) :=
  ⟨fun h => ⟨h.pack, h.eventually_isTrace⟩,
    fun h => ⟨_, h.1, h.2.mono fun _ hq => hq.eval_pack⟩⟩

lemma traceFamilyWithin_eval_iff {a : P → Trace m E} :
    TraceFamilyWithin n m (fun q => (a q).eval) s p ↔ SmoothWithin n a s p := by
  refine ⟨fun h => ?_, traceFamilyWithin_eval⟩
  simpa only [Trace.pack_eval] using h.pack

def Trace.evalL (x : T) : Trace m E →L[ℝ] E :=
  (ContinuousMap.evalCLM ℝ x) ∘L Modes.toContinuous (Trace.bound m)

@[simp] lemma Trace.evalL_apply (x : T) (a : Trace m E) : Trace.evalL x a = a.eval x := by
  simp [Trace.evalL]

lemma Trace.eval_zero_hi (x : T) : (0 : Trace m E).eval x = 0 := by
  rw [← Trace.evalL_apply, map_zero]

lemma Trace.eval_add_hi (a b : Trace m E) (x : T) : (a + b).eval x = a.eval x + b.eval x := by
  rw [← Trace.evalL_apply, map_add, Trace.evalL_apply, Trace.evalL_apply]

lemma Trace.eval_sub_hi (a b : Trace m E) (x : T) : (a - b).eval x = a.eval x - b.eval x := by
  rw [← Trace.evalL_apply, map_sub, Trace.evalL_apply, Trace.evalL_apply]

lemma Trace.eval_neg_hi (a : Trace m E) (x : T) : (-a).eval x = -a.eval x := by
  rw [← Trace.evalL_apply, map_neg, Trace.evalL_apply]

lemma Trace.eval_smul_hi (r : ℝ) (a : Trace m E) (x : T) : (r • a).eval x = r • a.eval x := by
  rw [← Trace.evalL_apply, map_smul, Trace.evalL_apply]

lemma Trace.eval_map_hi (L : E →L[ℝ] F) (a : Trace m E) (x : T) :
    (Modes.map L a).eval x = L (a.eval x) :=
  congrFun (Modes.eval_map (Trace.bound m) L a) x

def Trace.prodL : (Trace m E × Trace m F) →L[ℝ] Trace m (E × F) :=
  (Modes.map (ContinuousLinearMap.inl ℝ E F)).coprod
    (Modes.map (ContinuousLinearMap.inr ℝ E F))

lemma Trace.eval_prodL (a : Trace m E) (b : Trace m F) (x : T) :
    (Trace.prodL (a, b)).eval x = (a.eval x, b.eval x) := by
  simp [Trace.prodL, Trace.eval_add_hi, Trace.eval_map_hi]

end Yamabe.Boundary

end

end OAI
