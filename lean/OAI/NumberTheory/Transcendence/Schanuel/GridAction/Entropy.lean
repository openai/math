module

public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Entropy
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Entropy germs

The filter on pairs of sequences tests eventual agreement of statistics
whose entropies tend to zero along a free ultrafilter. Agreement controls
the entropy cost of composing finite permutations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GridAction

open Filter Topology

abbrev gridFilter : Filter ℕ := Filter.hyperfilter ℕ

abbrev Pairs (A : ℕ → Type) := (∀ n, A n) × (∀ n, A n)

variable {A B : ℕ → Type} [∀ n, Alphabet (A n)]

/-- Tagging: partition with entropy tending to zero. -/
structure Tag (A : ℕ → Type) [∀ n, Alphabet (A n)] where
  val : ℕ → Type
  mark : ∀ n, A n → val n
  small : Tendsto (fun n => shannon (mark n)) gridFilter (𝓝 0)

instance : Nonempty (Tag A) := ⟨{
  val := fun _ => Unit
  mark := fun _ _ => ()
  small := by simp [shannon_const]
}⟩

def Tag.zip (p q : Tag A) : Tag A where
  val n := p.val n × q.val n
  mark n a := (p.mark n a, q.mark n a)
  small := squeeze_zero (fun _ => shannon_nonneg _)
    (fun n => shannon_pair_le (p.mark n) (q.mark n))
    (by simpa using p.small.add q.small)

def Tag.Agree (p : Tag A) (x : Pairs A) : Prop :=
  ∀ᶠ n in gridFilter, p.mark n (x.1 n) = p.mark n (x.2 n)

/-- Germwise (`∀ᶠ x in germ A, ...`) means: given suitable tagging, holds
on every pair of label sequences agreeing on tag. -/
def germ (A : ℕ → Type) [∀ n, Alphabet (A n)] : Filter (Pairs A) where
  sets := {s | ∃ p : Tag A, ∀ x, p.Agree x → x ∈ s}
  univ_sets := ⟨Classical.ofNonempty, fun _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro s t ⟨p,h⟩ i
    exact ⟨p, fun x e => i (h x e)⟩
  inter_sets := by
    rintro s t ⟨p,h⟩ ⟨q,k⟩
    refine ⟨p.zip q, fun x e => ⟨h x ?_, k x ?_⟩⟩
    · exact e.mono fun _ h => congrArg Prod.fst h
    · exact e.mono fun _ h => congrArg Prod.snd h

lemma Tag.agree (p : Tag A) : ∀ᶠ x in germ A, p.Agree x :=
  ⟨p, fun _ h => h⟩

lemma agree_of_small (t : ∀ n, A n → B n)
    (h : Tendsto (fun n => shannon (t n)) gridFilter (𝓝 0)) :
    ∀ᶠ x in germ A, ∀ᶠ n in gridFilter, t n (x.1 n) = t n (x.2 n) :=
  Tag.agree ⟨B, t, h⟩

section Fair

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation

variable {X Y Z : Type} [Alphabet X] [Alphabet Y] [Alphabet Z]

/-- Label map carrying uniform law to uniform law. -/
def Fair (f : X → Y) : Prop := (unif X).map f = unif Y

lemma Fair.equivalence (e : X ≃ Y) : Fair e := map_unif e

lemma Fair.comp {f : X → Y} {g : Y → Z} (hg : Fair g) (hf : Fair f) :
    Fair (fun x => g (f x)) := by
  rw [Fair, ← Law.map_map, hf, hg]

lemma Fair.fst : Fair (Prod.fst : X × Y → X) := by
  rw [Fair, unif_prod, Law.map_fst_prod]

lemma Fair.snd : Fair (Prod.snd : X × Y → Y) := by
  rw [Fair, unif_prod, Law.map_snd_prod]

lemma Fair.eval {ι : Type} [Finite ι] {F : ι → Type} [∀ i, Alphabet (F i)]
    (i : ι) : Fair (fun x : ∀ i, F i => x i) := by
  classical
  exact Fair.fst.comp (.equivalence (Equiv.piSplitAt i F))

lemma Fair.shannon_comp {f : X → Y} (hf : Fair f) {S : Type} (p : Y → S) :
    shannon (fun x => p (f x)) = shannon p := by
  unfold shannon
  change (unif X).H (p ∘ f) = _
  rw [← Law.H_map, hf]

lemma Fair.shannon {f : X → Y} (hf : Fair f) : shannon f = width Y :=
  (hf.shannon_comp id).trans (shannon_id Y)

end Fair

omit [∀ n, Alphabet (A n)] in
def both (f : ∀ n, A n → B n) (x : Pairs A) : Pairs B :=
  (fun n => f n (x.1 n), fun n => f n (x.2 n))

section

variable [∀ n, Alphabet (B n)]

lemma tendsto_germ (f : ∀ n, A n → B n) (hf : ∀ᶠ n in gridFilter, Fair (f n)) :
    Tendsto (both f) (germ A) (germ B) := by
  rintro s ⟨p, h⟩
  let t : Tag A := {
    val := p.val
    mark n x := p.mark n (f n x)
    small := p.small.congr' (hf.mono fun _ hn => (hn.shannon_comp _).symm)
  }
  exact ⟨t, fun x e => h (both f x) e⟩

lemma germ_pull (f : ∀ n, A n → B n) (hf : ∀ n, Fair (f n))
    {P : Pairs B → Prop} (h : ∀ᶠ x in germ B, P x) :
    ∀ᶠ x in germ A, P (both f x) :=
  (tendsto_germ f (.of_forall hf)).eventually h

lemma germ_equiv_iff (e : ∀ n, A n ≃ B n)
    (P : Pairs B → Prop) :
    (∀ᶠ x in germ B, P x) ↔ ∀ᶠ x in germ A, P (both (fun n => e n) x) := by
  refine ⟨germ_pull _ (fun n => .equivalence _), fun h => ?_⟩
  simpa [both] using
    germ_pull (fun n => (e n).symm) (fun n => .equivalence _) h

end

/-! ## Transfer -/

open scoped Alphabet

lemma forall_gridFilter {P : ∀ n, B n → Prop} [∀ n, Nonempty (B n)]
    (h : ∀ x : ∀ n, B n, ∀ᶠ n in gridFilter, P n (x n)) :
    ∀ᶠ n in gridFilter, ∀ b, P n b := by
  classical
  have this (n) : ∃ b, P n b → ∀ c, P n c := by
    by_cases w : ∀ c, P n c
    · exact ⟨Classical.ofNonempty, fun _ => w⟩
    · obtain ⟨b,w⟩ := not_forall.mp w
      exact ⟨b, fun e => (w e).elim⟩
  choose x w using this
  exact (h x).mono w

lemma Tag.transfer (p : Tag A) (P : ∀ n, A n → A n → Prop)
    (h : ∀ x : Pairs A, p.Agree x → ∀ᶠ n in gridFilter, P n (x.1 n) (x.2 n)) :
    ∀ᶠ n in gridFilter, ∀ a b, p.mark n a = p.mark n b → P n a b := by
  apply forall_gridFilter
  intro x
  apply forall_gridFilter
  intro y
  exact Ultrafilter.eventually_imp.mpr (h (x,y))

lemma cost_of_germ {C : ℕ → Type} (f : ∀ n, A n → B n) (g : ∀ n, A n → C n)
    (h : ∀ᶠ x in germ A,
      (∀ᶠ n in gridFilter, f n (x.1 n) = f n (x.2 n)) →
      ∀ᶠ n in gridFilter, g n (x.1 n) = g n (x.2 n)) :
    Tendsto (fun n => shannon (fun a => (f n a, g n a)) - shannon (f n))
      gridFilter (𝓝 0) := by
  obtain ⟨p,h⟩ := h
  refine squeeze_zero' (.of_forall fun n => sub_nonneg.mpr
    (shannon_mono Refines.fst)) ?_ p.small
  filter_upwards [p.transfer (fun n a b => f n a = f n b → g n a = g n b)
    (fun x hx => Ultrafilter.eventually_imp.mpr (h x hx))]
    with n hn
  refine (sub_le_iff_le_add'.mpr (le_trans (shannon_mono ?_)
    (shannon_pair_le (f n) (p.mark n))))
  refine Refines.fst.pair ?_
  intro a b e
  exact hn a b (congrArg Prod.snd e) (congrArg Prod.fst e)

lemma slow (P : ℕ → ℕ → Prop) (h : ∀ k, ∀ᶠ n in gridFilter, P n k) :
    ∃ t : ℕ → ℕ, Tendsto t gridFilter atTop ∧ (∀ n, t n ≤ n) ∧ ∀ᶠ n in gridFilter, P n (t n) := by
  classical
  refine ⟨fun n => Nat.findGreatest (P n) n, tendsto_atTop.2 (fun k => ?_),
    fun _ => Nat.findGreatest_le _, (h 0).mono (fun n => Nat.findGreatest_spec (Nat.zero_le n))⟩
  have hk : ∀ᶠ n in gridFilter, k ≤ n := (eventually_ge_atTop k).filter_mono Nat.hyperfilter_le_atTop
  exact (hk.and (h k)).mono fun n hw => Nat.le_findGreatest hw.1 hw.2

/-- Germwise overspill with a fixed tagging witness across k. -/
lemma slow_germ {P : ∀ n, ℕ → A n → A n → Prop}
    (h : ∀ᶠ x in germ A, ∀ k, ∀ᶠ n in gridFilter, P n k (x.1 n) (x.2 n)) :
    ∃ t : ℕ → ℕ, Tendsto t gridFilter atTop ∧ (∀ n, t n ≤ n) ∧
      ∀ᶠ x in germ A, ∀ᶠ n in gridFilter, P n (t n) (x.1 n) (x.2 n) := by
  obtain ⟨p,h⟩ := h
  obtain ⟨t,ht,hle,w⟩ := slow
    (fun n k => ∀ a b, p.mark n a = p.mark n b → P n k a b)
    (fun k => p.transfer _ (fun x hx => h x hx k))
  refine ⟨t,ht,hle,p,fun x hx => ?_⟩
  exact (w.and hx).mono fun _ e => e.1 _ _ e.2

end OAI.NumberTheory.Transcendence.Schanuel.GridAction
