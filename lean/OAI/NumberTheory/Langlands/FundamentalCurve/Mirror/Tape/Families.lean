module

public import Mathlib.Topology.Semicontinuity.Basic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Tape

/-!
# Words in families

We continue the elementary Tape API for elliptic mirror codes.
Arbitrary conjunctions of linear tests can only be imposed categorically.
A convenient element calculus uses words in families (generalized elements);
since all the infinite tests occur "positively" this elementary approach
suffices.

`T.has f` says the family `f` of words is valid. The basic monotonicity property
therefore evaluates at every element of the parameter; transformations
typically proved elementwise. This avoids explicit composition of parametrizations.

Here we provide the core API and the first mass estimates we will need.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Tape

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z A B : C} {ι κ : Type*} {S T : Tape ι X}

/-- Valid word family. -/
def has (T : Tape ι X) (f : ι → Mor A X) : Prop := ∀ x, (fun i => f i x) ∈ T

theorem has_val (T : Tape ι X) : T.has T.val := fun _ => read_mem ..

theorem le_iff : S ≤ T ↔ T.has S.val := by
  refine ⟨fun h x => h (read_mem _ x), ?_⟩
  rintro h _ ⟨x, rfl⟩
  exact h x

variable {f g : ι → Mor A X}

theorem has.mono (h : S.has f) (h' : S ≤ T) : T.has f := fun x => h' (h x)

theorem has.comp (h : T.has f) (p : Mor B A) : T.has (fun i => p ≫ₐ f i) := by
  intro x; simpa only [Mor.seq_apply] using h (p x)

theorem has.lift (h : T.has f) : ∃ p : Mor A T.src, (fun i => p ≫ₐ T.val i) = f := by
  obtain ⟨p, hp⟩ := T.decode f h
  refine ⟨p, ?_⟩
  funext i; apply Mor.ext; intro x
  rw [Mor.seq_apply, hp]

theorem has.lift_monic (h : T.has f)
    (hf : ∀ x y, (∀ i, f i x = f i y) → x = y) :
    ∃ p : Mor A T.src, p.Monic ∧ (fun i => p ≫ₐ T.val i) = f := by
  obtain ⟨p, rfl⟩ := h.lift
  exact ⟨p, fun x y e => hf x y fun i => by simp [e], rfl⟩

theorem has.range_le (h : T.has f) (i) : (f i).range ≤ T.image i := by
  rintro _ ⟨x, rfl⟩
  exact value_mem (h x) i

theorem has.mass [Measured C] (h : T.has f)
    (hf : ∀ x y, (∀ i, f i x = f i y) → x = y) :
    len C A ≤ T.mass := by
  obtain ⟨_, hm, _⟩ := h.lift_monic hf
  exact (len C).monic_le hm

theorem has.le_mass [Measured C] (h : T.has f)
    (hf : ∀ x, ∃ a, ∀ i, f i a = T.val i x) :
    T.mass ≤ len C A := by
  obtain ⟨p, rfl⟩ := h.lift
  apply (len C).epic_le (f := p)
  intro x
  obtain ⟨a, ha⟩ := hf x
  exact ⟨a, T.read_injective (funext fun i => by simpa [read] using ha i)⟩

theorem has_cut_iff {p : Mor A T.src} {J : Sb T.src} :
    (T.cut J).has (fun i => p ≫ₐ T.val i) ↔ p.range ≤ J := by
  simp only [has, Mor.seq_apply]
  change (∀ x, T.read (p x) ∈ T.cut J) ↔ _
  simp only [read_mem_cut]
  constructor
  · rintro h _ ⟨x, rfl⟩; exact h x
  · exact fun h x => h ⟨x, rfl⟩

@[simp]
theorem has_test {i J} :
    (T.test i J).has f ↔ T.has f ∧ ∀ x, f i x ∈ J := by
  simp [has, forall_and]

@[simp]
theorem has_tests [Measured C] [LengthComplete C] {i : κ → ι} {J} :
    (T.tests i J).has f ↔ T.has f ∧ ∀ k x, f (i k) x ∈ J k := by
  refine ⟨fun h => ⟨h.mono (tests_le ..), fun k x => mem_of_tests (h x) k⟩, ?_⟩
  rintro ⟨h, hx⟩
  obtain ⟨p, rfl⟩ := h.lift
  apply has_cut_iff.mpr
  apply le_iInf
  rintro k _ ⟨x, rfl⟩
  simpa using hx k x

theorem test_mass [Measured C] (T : Tape ι X) (i J) :
    (T.test i J).mass = T.mass - gap (T.image i) J := by
  unfold image test mass
  rw [← Mor.push_top, Mor.gap_gc]
  simp [gap]
  rfl

section

variable [Measured C] [LengthComplete C] (T : Tape ι X) (i : κ → ι)

theorem tests_mono {P Q} (h : P ≤ Q) : T.tests i P ≤ T.tests i Q := by
  rw [le_iff, has_tests]
  obtain ⟨a, b⟩ := has_tests.mp (T.tests i P).has_val
  exact ⟨a, fun k x => h k (b k x)⟩

theorem tests_mod (P Q) :
    (T.tests i P).mass + (T.tests i Q).mass ≤
    (T.tests i (P ⊓ Q)).mass + (T.tests i (P ⊔ Q)).mass := by
  simp only [tests, cut_mass]
  rw [← rk_sup_add_rk_inf, add_comm]
  apply add_le_add
  · apply rk_mono
    apply le_iInf
    intro k
    rw [Pi.inf_apply, Mor.pull_inf]
    exact inf_le_inf (iInf_le _ k) (iInf_le _ k)
  · exact rk_mono (sup_le
      (cut_le_cut.mp (tests_mono _ _ le_sup_left))
      (cut_le_cut.mp (tests_mono _ _ le_sup_right)))


open Filter Topology

private theorem finset_lim (p : κ → Sb X) :
    Tendsto (fun s : Finset κ => s.inf p) atTop (𝓝 (⨅ k, p k)) := by
  let := RankMetric.infConvergenceClass (Sb X)
  have eq : (⨅ k, p k) = ⨅ s : Finset κ, s.inf p := by
    apply le_antisymm
    · exact le_iInf fun s => Finset.le_inf fun k _ => iInf_le _ k
    · apply le_iInf
      intro k
      simpa using (iInf_le (fun s : Finset κ => s.inf p) {k})
  rw [eq]
  exact tendsto_atTop_iInf (fun _ _ h => Finset.inf_mono h)

theorem tests_upperSemicontinuous :
    UpperSemicontinuous fun P => (T.tests i P).mass := by
  simp only [tests, cut_mass]
  intro P r hr
  let p (Q : κ → Sb X) (k) := (T.val (i k)).pull (Q k)
  obtain ⟨s, hs⟩ := ((continuous_rk.continuousAt.tendsto.comp
    (finset_lim (p P))).eventually (gt_mem_nhds hr)).exists
  have := RankMetric.topologicalLattice (Sb T.src)
  have cont : Continuous fun Q => rk (s.inf (p Q)) :=
    continuous_rk.comp (Continuous.finset_inf_apply (fun k _ =>
      (Mor.continuous_pull _).comp (continuous_apply _)))
  filter_upwards [cont.continuousAt.eventually (gt_mem_nhds hs)] with Q h
  exact lt_of_le_of_lt (rk_mono (Finset.le_inf fun k _ => iInf_le _ k)) h

end

section

/-- Routing property for a simple wiring diagram (reindexing, applying a morphism).
This specializes to reindexing, multipliers, retwists, etc. -/
def routes (S : Tape ι X) (R : Tape κ Y) (i : κ → ι) (w : κ → Mor X Y) : Prop :=
  ∀ f ∈ S, (fun k => w k (f (i k))) ∈ R

namespace routes

variable {R : Tape κ Y} {i : κ → ι} {w : κ → Mor X Y}
variable (h : S.routes R i w)

include h

theorem has (hf : S.has f) : R.has (fun k => f (i k) ≫ₐ w k) := by
  intro x
  simp only [Mor.seq_apply]
  exact h _ (hf x)

theorem image (k) : (w k).push (S.image (i k)) ≤ R.image k := by
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact value_mem (h _ (read_mem _ x)) k

theorem lift : ∃ p : Mor S.src R.src, ∀ x k, R.val k (p x) = w k (S.val (i k) x) := by
  obtain ⟨p, hp⟩ := (h.has S.has_val).lift
  exact ⟨p, fun x k => by simpa using Mor.congr (congrFun hp k) x⟩

/-- Encoding of this wire. -/
def enc : Mor S.src R.src := h.lift.choose

@[simp]
theorem enc_read (x k) :
    R.read (h.enc x) k = w k (S.read x (i k)) := h.lift.choose_spec x k

@[simp]
theorem enc_val (k) : h.enc ≫ₐ R.val k = S.val (i k) ≫ₐ w k := by
  apply Mor.ext; simpa [enc] using fun x => h.lift.choose_spec x k

theorem ker_iff (x) : x ∈ h.enc.ker ↔ ∀ k, w k (S.read x (i k)) = 0 := by
  rw [Mor.mem_ker, ← R.read_injective.eq_iff, funext_iff]
  simp

def ker : Tape ι X := S.cut h.enc.ker
def span : Tape κ Y := R.cut h.enc.range

theorem ker_le : h.ker ≤ S := cut_le ..
theorem span_le : h.span ≤ R := cut_le ..

@[simp]
theorem mem_ker {u} : u ∈ h.ker ↔ u ∈ S ∧ ∀ k, w k (u (i k)) = 0 := by
  rw [ker, mem_cut]
  simp only [ker_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨read_mem .., hx⟩
  · rintro ⟨⟨x, rfl⟩, hx⟩; exact ⟨x, hx, rfl⟩

@[simp]
theorem mem_span {u} : u ∈ h.span ↔ ∃ g ∈ S, ∀ k, w k (g (i k)) = u k := by
  rw [span, mem_cut]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, read_mem _ x, by simp⟩
  · rintro ⟨_, ⟨x, rfl⟩, hx⟩
    exact ⟨_, ⟨x, rfl⟩, funext fun k => by simp [hx]⟩

theorem routes_span : S.routes h.span i w :=
  fun u hu => h.mem_span.mpr ⟨u, hu, fun _ => rfl⟩

theorem rank [Measured C] : h.ker.mass + h.span.mass = S.mass := (len C).ker_add_rk _

theorem monic (hm : ∀ u ∈ S, (∀ k, w k (u (i k)) = 0) → u = 0) : h.enc.Monic := by
  intro x y e
  have : x - y ∈ h.enc.ker := by simp [e]
  exact sub_eq_zero.mp (S.read_injective (by
    rw [read_zero]; exact hm _ (read_mem ..) ((h.ker_iff _).mp this)))

theorem mass_le [Measured C] (hm : ∀ u ∈ S, (∀ k, w k (u (i k)) = 0) → u = 0) :
    S.mass ≤ R.mass := (len C).monic_le (h.monic hm)

omit h in
theorem iff : S.routes R i w ↔ R.has (fun k => S.val (i k) ≫ₐ w k) := by
  refine ⟨fun h => h.has S.has_val, ?_⟩
  rintro H _ ⟨x, rfl⟩
  simpa [read] using H x

theorem src_mono (h' : T ≤ S) : T.routes R i w := fun _ hu => h _ (h' hu)

theorem tgt_mono {R' : Tape κ Y} (h' : R ≤ R') : S.routes R' i w :=
  fun _ hu => h' (h _ hu)

theorem comp {σ : Type*} {U : Tape σ Z} {j v} (h' : R.routes U j v) :
    S.routes U (i ∘ j) (fun l => w (j l) ≫ₐ v l) := by
  intro u hu
  simp only [Function.comp_apply, Mor.seq_apply]
  exact h' _ (h _ hu)

theorem tests [Measured C] [LengthComplete C] {ν : Type*} {j : ν → κ} {J : ν → Sb Y}
    (hb : ∀ u ∈ S, ∀ k, w (j k) (u (i (j k))) ∈ J k) :
    S.routes (R.tests j J) i w := by
  rw [iff, has_tests]
  refine ⟨iff.mp h, fun k x => ?_⟩
  rw [Mor.seq_apply]
  exact hb _ (read_mem _ x) k

end routes
end

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Tape
