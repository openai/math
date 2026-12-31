module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Trim

/-!
# Window sandwich

Recovery of the upper bill in the critical square. High width gives
all lower charges (including stabilization). Trimmed lower widths cap
charges from above at any fixed window up to target-size error times
duration; send size defect to zero. Likewise for wandering-window and
generic epicness. Thus recover `Capped` and a bound for the inverse.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires

open Filter Topology
open scoped Ac ENNReal

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
  {W : Wires A k} {X Y Z T : W.C}

abbrev Claim (G : Ground) := G.Z → G.Z → G.Pt → ℝ≥0∞

def Awake (W : Wires A k) {X Y : W.C} (U : Pattern G.Z) (Ω : Claim G)
    (d : G.Z → G.Z → Mor X Y) : Prop :=
  ∀ x y, U (x/y) = 0 → ∀ χ,
    ∃ l : ℝ → ℝ≥0∞,
      Tendsto l atTop (𝓝 (Ω x y χ)) ∧
      (∀ t, 0 ≤ t → l t ≤ ENNReal.ofReal (W.cokernelLength χ t (d x y))) ∧
      (∀ t, 0 ≤ t → G.D U x y χ ≤ ENNReal.ofReal t → l t = Ω x y χ)

def Asleep (W : Wires A k) {X Y : W.C} (U : Pattern G.Z) (Ω : Claim G)
    (d : G.Z → G.Z → Mor X Y) : Prop :=
  ∀ x y, U (x/y) = 0 → ∀ χ t, 0 ≤ t →
    ENNReal.ofReal (W.cokernelLength χ t (d x y)) ≤ Ω x y χ

variable {U : Pattern G.Z} {Ω : Claim G}
variable {f : G.Z → G.Z → Mor X Y}

theorem awake
    (h : ∀ x y, U (x/y) = 0 → W.Capped (G.D U x y) (Ω x y) (f x y)) :
    W.Awake U Ω f :=
  fun x y hu χ =>
    ⟨_,(h x y hu).tends χ,fun _ _ => le_rfl,(h x y hu).settled χ⟩

lemma Awake.dominate (h : W.Awake U Ω f) {g : G.Z → G.Z → Mor Z T}
    (e : ∀ x y χ t, 0 ≤ t →
      W.cokernelLength χ t (f x y) ≤ W.cokernelLength χ t (g x y)) :
    W.Awake U Ω g :=
  fun x y hu χ =>
    let ⟨_,t,b,s⟩ := h x y hu χ
    ⟨_,t,fun t ht => (b t ht).trans (ENNReal.ofReal_le_ofReal (e x y χ t ht)),s⟩

section

variable [W.Laws]

lemma cokernelLength_wr {d : Mor X Y}
    (h : W.score.Strict d) (hz : W.size Z = 1) (χ t) :
    W.cokernelLength χ t (d ▷ₐ Z) = W.cokernelLength χ t d := by
  rw [cokernelLength,cokernelLength,
    (W.whisker Z (hz.symm ▸ zero_lt_one)).q _ (h.strictAt _),W.size_tensor,hz,mul_one,mul_one]

lemma Awake.pre (h : W.Awake U Ω f) (hf : ∀ x y, W.score.Strict (f x y))
    {g : G.Z → G.Z → Mor Z X} (hg : ∀ x y, W.score.Strict (g x y)) :
    W.Awake U Ω (fun x y => g x y ≫ₐ f x y) :=
  h.dominate fun x y _ t ht =>
    mul_le_mul_of_nonneg_left (sub_le_sub_left
      (W.seq.q_right t ((hg x y).strictAt _) ((hf x y).strictAt _)) _) ht

lemma Awake.post (h : W.Awake U Ω f) (hf : ∀ x y, W.score.Strict (f x y))
    {g : G.Z → G.Z → Mor Y Z} (hg : ∀ x y, W.score.Strict (g x y))
    (hz : W.size Y ≤ W.size Z) :
    W.Awake U Ω (fun x y => f x y ≫ₐ g x y) :=
  h.dominate fun x y _ t ht =>
    mul_le_mul_of_nonneg_left (sub_le_sub hz
      (W.seq.q_left t ((hf x y).strictAt _) ((hg x y).strictAt _))) ht

lemma Awake.wr (h : W.Awake U Ω f) (hf : ∀ x y, W.score.Strict (f x y)) (hz : W.size Z = 1) :
    W.Awake U Ω (fun x y => f x y ▷ₐ Z) :=
  h.dominate fun x y _ _ _ => (cokernelLength_wr (hf x y) hz ..).ge

lemma Asleep.wr (h : W.Asleep U Ω f) (hf : ∀ x y, W.score.Strict (f x y)) (hz : W.size Z = 1) :
    W.Asleep U Ω (fun x y => f x y ▷ₐ Z) := by
  intro x y hu χ t ht
  rw [cokernelLength_wr (hf x y) hz]
  exact h x y hu χ t ht

end

namespace Denoms

def Bites (D : W.Denoms) (U : Pattern G.Z) (Ω : Claim G)
    (d : G.Z → G.Z → Mor X X) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (Y Z : W.C) (i : G.Z → G.Z → Mor Y X) (p : G.Z → G.Z → Mor X Z),
      D.Admits i ∧ D.Admits p ∧
      D.Has U (fun x y => i x y ≫ₐ d x y ≫ₐ p x y) ∧
      W.Asleep U Ω (fun x y => i x y ≫ₐ d x y ≫ₐ p x y) ∧
      W.size X < W.size Y + ε

variable {D : W.Denoms} {d : G.Z → G.Z → Mor X X}

lemma Bites.trims (h : D.Bites U Ω d) : D.Trims U d :=
  fun ε he =>
    let ⟨_,_,_,_,i,p,g,_,e⟩ := h ε he
    ⟨_,_,_,_,i,p,g,e⟩

variable [W.Laws] [D.Laws] [G.LambdaRules] [A.Top] [W.AmpPack]

theorem Bites.capped (h : D.Bites U Ω d) (b : W.Awake U Ω d) (a : D.Admits d)
    (x y : G.Z) (hu : U (x/y) = 0) :
    W.Capped (G.D U x y) (Ω x y) (d x y) := by
  have s := a.strict x y
  have low (ε : ℝ) (he : 0 < ε) :
      W.size X ≤ W.score.rank (d x y) + ε ∧
      (∀ r, A.Wandering r → W.size X ≤ W.score.q r 0 (d x y) + ε) ∧
      ∀ χ t, 0 ≤ t → ENNReal.ofReal (W.cokernelLength χ t (d x y) - t * ε) ≤ Ω x y χ := by
    obtain ⟨Y,Z,i,p,hi,hp,g,k,gap⟩ := h _ he
    obtain ⟨e,eq,m⟩ := D.pole g x y hu
    have si := hi.strict x y
    have sp := hp.strict x y
    have c r t : W.score.q r t e.hom ≤ W.score.q r t (d x y) := by
      rw [eq]
      exact (W.seq.q_right t (si.strictAt _) ((s.seq sp).strictAt _)).trans
        (W.seq.q_left t (s.strictAt _) (sp.strictAt _))
    refine ⟨gap.le.trans (add_le_add_left ?_ _),fun r hr => gap.le.trans (add_le_add_left ?_ _),
      fun χ t ht => le_trans (ENNReal.ofReal_le_ofReal ?_) (k x y hu χ t ht)⟩
    · rw [← W.rank_iso e,eq]
      exact (W.seq.rank_right ..).trans (W.seq.rank_left ..)
    · have se : W.score.Strict e.hom := eq.symm ▸ si.seq (s.seq sp)
      rw [← W.rank_iso e, ← ((W.inverse e).strictAt (se.strictAt _)).mp (m.wandering hr)]
      exact c r _
    · dsimp only
      rw [← eq,cokernelLength,cokernelLength,← mul_sub, ← W.size_iso e]
      exact mul_le_mul_of_nonneg_left (by linarith only [gap,c (A.inc χ) t]) ht
  have bound χ t (ht : 0 ≤ t) : ENNReal.ofReal (W.cokernelLength χ t (d x y)) ≤ Ω x y χ := by
    let c := W.cokernelLength χ t (d x y)
    have lim : Tendsto (fun ε => c - t * ε) (𝓝[>] 0) (𝓝 c) := by
      simpa [ContinuousWithinAt] using (show Continuous (fun ε => c - t * ε) by fun_prop).continuousWithinAt
        (s := Set.Ioi (0:ℝ)) (x := 0)
    exact le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp lim)
      (eventually_nhdsWithin_of_forall fun ε he => (low ε he).2.2 χ t ht)
  refine ⟨s,le_antisymm (W.rank_le_src _)
    (le_of_forall_pos_le_add fun ε he => (low ε he).1),fun {r} hr => ?_,bound,
    fun χ => ?_,fun χ t ht hd => le_antisymm (bound χ t ht) ?_⟩
  · exact le_antisymm ((W.score.q_le _ (s.strictAt _)).trans (W.rank_le_src _))
      (le_of_forall_pos_le_add fun ε he => (low ε he).2.1 r hr)
  · obtain ⟨_,t,l,_⟩ := b x y hu χ
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' t tendsto_const_nhds
      ((eventually_ge_atTop 0).mono l) ((eventually_ge_atTop 0).mono (bound χ))
  · obtain ⟨_,_,l,f⟩ := b x y hu χ
    exact (f t ht hd).ge.trans (l t ht)

theorem Bites.shield (h : D.Bites U Ω d) (b : W.Awake U Ω d) (a : D.Admits d) :
    W.Shield U d :=
  fun x y hu => (h.capped b a x y hu).inversePole (fun _ => le_rfl) rfl

end Denoms
end OAI.NumberTheory.Langlands.FundamentalCurve.Wires
