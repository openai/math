module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Grid
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Tape.Weave

/-! Bands on grids: a stored family of seed codes travelling across the grid. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED
open scoped Ac Space

/--
A scalar grid band on a group `G`. A place-wise code, uniform
finite observability, with shifts.
-/
structure Band (ι G : Type) where
  code : G → Submodule K0 (ι → K0)
  finite : ∃ S : Finset ι, ∀ g, ∀ f ∈ code g, (∀ i ∈ S, f i = 0) → f = 0
  adr : ι → G

namespace Band

variable {ι G : Type} (b : Band ι G)

/-- One seed, simultaneously choosing a scalar codeword at each point g. -/
abbrev Seed := ∀ g, b.code g

def test {J : Type} (e : J → ι) : Prop :=
  ∀ g, ∀ f ∈ b.code g, (∀ j, f (e j) = 0) → f = 0

lemma exists_test : ∃ (J : Type) (_ : Fintype J) (e : J → ι), b.test e := by
  obtain ⟨S, h⟩ := b.finite
  exact ⟨S, inferInstance, Subtype.val, fun g f hf hz => h g f hf (fun i hi => hz ⟨i, hi⟩)⟩

variable {J : Type} {b} {e : J → ι}

def ev (b : Band ι G) (e : J → ι) (g) : b.code g →ₗ[K0] (J → K0) where
  toFun f j := f.val (e j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma test.inj (h : b.test e) (g) : (b.ev e g).ker = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  exact fun f hf => Subtype.ext (h _ _ f.property (fun j => congrFun hf j))

instance finite_code (b : Band ι G) (g) : FiniteDimensional K0 (b.code g) := by
  obtain ⟨J, _, e, he⟩ := b.exists_test
  exact FiniteDimensional.of_injective _ (LinearMap.ker_eq_bot.mp (he.inj g))

lemma test.interpolate [Fintype J] (h : b.test e) :
    ∃ w : J → b.Seed, ∀ g (f : b.code g), ∑ j, f.val (e j) • w j g = f := by
  classical
  choose m hm using fun g => LinearMap.exists_leftInverse_of_injective _ (h.inj g)
  refine ⟨fun j g => m g (Pi.single j 1), fun g f => ?_⟩
  have he : ∑ j, f.val (e j) • (Pi.single j 1 : J → K0) = (b.ev e g) f := by
    funext j; simp [ev, Finset.sum_apply, Pi.single_apply]
  simpa [← he] using LinearMap.congr_fun (hm g) f

variable {C : Ac} [Space C] [AddCommGroup G] {X : C} (b) (a : Grid G X)

/-- The family of travellers from one seed. -/
def send (w : b.Seed) (i : ι) : Mor X X := a.move (b.adr i) (fun g => (w g).val i)

/-- Remove the address shift at a coordinate. -/
def un (i) := a.shift (-b.adr i)

lemma send_un (w : b.Seed) (i) :
    b.send a w i ≫ₐ b.un a i = a.mark (fun g => (w g).val i) := by
  simp [send, Grid.move, un]

/-- Seed recombination. -/
lemma recombine [Fintype J] (w : b.Seed) (v : J → b.Seed) (c : J → G → K0)
    (h : ∀ g, ∑ j, c j g • v j g = w g) (i : ι) :
    b.send a w i = ∑ j, a.mark (c j) ≫ₐ b.send a (v j) i := by
  unfold send
  simp only [Grid.mark_move]
  simp only [Grid.move, ← Mor.sum_seq, ← map_sum]
  congr 2
  funext g
  rw [← h]
  simp [Finset.sum_apply]

variable [Abel C]

lemma exists_weave : ∃ T : Tape ι X, T.Weave (b.send a) := by
  obtain ⟨J, _, e, he⟩ := b.exists_test
  obtain ⟨v, hv⟩ := he.interpolate
  refine Tape.weave v e (fun j => b.un a (e j)) (fun w i => ?_)
  simp only [← Mor.seq_assoc, send_un]
  exact b.recombine _ _ _ _ (fun g => hv g (w g)) i

def tape : Tape ι X := (b.exists_weave a).choose

lemma weave : (b.tape a).Weave (b.send a) := (b.exists_weave a).choose_spec

lemma mem_send (w x) : (fun i => b.send a w i x) ∈ b.tape a := b.weave a |>.ok w x

omit [Abel C] in
/-- Read a functional from sampled coordinates. -/
lemma read_lin [Fintype J] (h : b.test e) (L : ∀ g, b.code g →ₗ[K0] K0) :
    ∃ d : J → Mor X X, ∀ w : b.Seed,
      (∑ j, b.send a w (e j) ≫ₐ d j) = a.mark (fun g => L g (w g)) := by
  obtain ⟨v, hv⟩ := h.interpolate
  refine ⟨fun j => b.un a (e j) ≫ₐ a.mark (fun g => L g (v j g)), fun w => ?_⟩
  simp only [← Mor.seq_assoc, send_un, Grid.mark_mark, ← map_sum]
  congr 1
  funext g
  simpa [Finset.sum_apply] using congrArg (L g) (hv g (w g))

/-- Linear combination test on entries of sums of seeds. -/
lemma detect_lin {I : Type*} [Fintype I] (w : I → b.Seed) (x : I → El X)
    [Fintype J] (h : b.test e) (hz : ∀ j, ∑ i, b.send a (w i) (e j) (x i) = 0)
    (L : ∀ g, b.code g →ₗ[K0] K0) :
    ∑ i, a.mark (fun g => L g (w i g)) (x i) = 0 := by
  obtain ⟨d, hd⟩ := b.read_lin a h L
  simp_rw [← hd, Mor.sum_apply, Mor.seq_apply]
  rw [Finset.sum_comm]
  simp [← Mor.map_sum, hz]

lemma detect [Fintype J] (h : b.test e) {u} (hu : u ∈ b.tape a)
    (hz : ∀ j, u (e j) = 0) : u = 0 := by
  obtain ⟨I, _, w, x, hx⟩ := (b.weave a).expand hu
  funext i
  let L (g) : b.code g →ₗ[K0] K0 := (LinearMap.proj i).comp (b.code g).subtype
  have H := b.detect_lin a w x h (by simpa [← hx]) L
  simp only [send, Grid.move, Mor.seq_apply, ← Mor.map_sum, Pi.zero_apply, hx]
  exact (congrArg (a.shift (b.adr i)).act H).trans (Mor.map_zero _)

/-- Basis generators are independent. -/
lemma basis_indep {I : Type} [Fintype I] (B : ∀ g, Module.Basis I K0 (b.code g))
    (x : I → El X)
    (hz : ∀ s, ∑ i, b.send a (fun g => B g i) s (x i) = 0)
    (i : I) : x i = 0 := by
  classical
  obtain ⟨J, _, e, he⟩ := b.exists_test
  have H := b.detect_lin a (fun i g => B g i) x he (fun _ => hz _) (fun g => (B g).coord i)
  have heq (j : I) :
      (fun g => (B g).coord i (B g j)) = if j = i then 1 else 0 := by
    by_cases h : j = i <;> ext g <;> simp [h]
  rw [Finset.sum_eq_single i] at H
  · rw [heq, ite_eq_left rfl, Grid.mark_apply_one, Mor.aid_apply] at H
    exact H
  · intro j _ h
    rw [heq, ite_eq_right h]; simp
  · simp

lemma mass [Measured C] {q : ℕ} (h : ∀ g, Module.finrank K0 (b.code g) = q) :
    (b.tape a).mass = q * len C X := by
  let B g : Module.Basis (Fin q) K0 (b.code g) := Module.finBasisOfFinrankEq _ _ (h g)
  have := (b.weave a).mass (fun i g => B g i) ?_ (b.basis_indep a B)
  · simpa using this
  · intro w
    exact ⟨fun i => a.mark (fun g => (B g).repr (w g) i),
      b.recombine _ _ _ _ (fun g => (B g).sum_repr _)⟩

omit [Abel C] in
lemma send_sub (w v : b.Seed) (i : ι) :
    b.send a (w - v) i = b.send a w i - b.send a v i := by
  simp only [send, Grid.move, ← Mor.sub_seq, ← map_sub]; rfl

omit [Abel C] in
lemma send_rescale (w : b.Seed) (c : G → K0) (i : ι) :
    b.send a (fun g => c g • w g) i = a.mark c ≫ₐ b.send a w i := by
  rw [send, send, Grid.mark_move]; rfl

omit [Abel C] [AddCommGroup G] in
lemma pivot (s : ι) :
    ∃ w : b.Seed, ∀ g (f : b.code g), f.val s * (w g).val s = f.val s := by
  have H (g) : ∃ w : b.code g, ∀ f : b.code g, f.val s * w.val s = f.val s := by
    by_cases h : ∃ f : b.code g, f.val s ≠ 0
    · obtain ⟨w, hw⟩ := h
      exact ⟨(w.val s)⁻¹ • w, by simp [hw]⟩
    · push Not at h
      exact ⟨0, by simp [h]⟩
  choose w hw using H
  exact ⟨w, hw⟩

lemma expand_zero {s : ι} {u} (hu : u ∈ b.tape a) (hz : u s = 0) :
    ∃ (I : Type) (_ : Fintype I) (w : I → b.Seed) (x : I → El X),
      (∀ i g, (w i g).val s = 0) ∧ ∀ t, u t = ∑ i, b.send a (w i) t (x i) := by
  obtain ⟨w, hw⟩ := b.pivot s
  obtain ⟨I, _, v, x, hx⟩ := (b.weave a).expand hu
  let c i g := (v i g).val s
  have he : ∑ i, a.mark (c i) (x i) = 0 := by
    simpa only [hx, Mor.map_sum, ← Mor.seq_apply, send_un, Mor.map_zero]
      using congrArg (b.un a s).act hz
  refine ⟨I, ‹_›, fun i => v i - (fun g => c i g • w g), x, ?_, ?_⟩
  · intro i g
    simpa [c, sub_eq_zero] using (hw g (v i g)).symm
  · intro t
    simp only [send_sub, send_rescale, Mor.sub_apply, Mor.seq_apply, Finset.sum_sub_distrib]
    rw [← Mor.map_sum, he, Mor.map_zero, sub_zero]
    exact hx t

end Band

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
