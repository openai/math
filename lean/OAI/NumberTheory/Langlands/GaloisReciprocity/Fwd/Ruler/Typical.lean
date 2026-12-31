module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Ruler.Select

/-!
# Typical selectors

A configuration consists of a flat layer selector and a good subsequence
(in the form of an ultrafilter) of integer positions. `Typical P b`
means we can guarantee a predicate on the configuration with exception
budget b. These budgets add even for a countable family of predicates.
The countably complete notion of almost-sure (arbitrarily small budget)
is nontrivial by `select`.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Ruler

structure Config {A : Type*} [PartialOrder A] [BoundedOrder A] (r : Ruler A) where
  layer : Ultrafilter (Layer A)
  pos : Ultrafilter ℤ
  flat : r.FlatLimit layer
  large : (pos : Filter ℤ) ≤ atTop

variable {A : Type*} [PartialOrder A] [BoundedOrder A] {r : Ruler A}

abbrev Config.layers (c : r.Config) : Filter (Layer A) := c.layer
abbrev Config.positions (c : r.Config) : Filter ℤ := c.pos

def Typical (r : Ruler A) (P : r.Config → Prop) (b : ℝ) : Prop :=
  ∃ p : ℤ → Layer A → Prop, (∀ n, r.Most (p n) b) ∧
    ∀ c : r.Config, (∀ᶠ n in c.positions, ∀ᶠ L in c.layers, p n L) → P c

def Almost (r : Ruler A) (P : r.Config → Prop) : Prop :=
  ∀ ε, 0 < ε → r.Typical P ε

variable {P Q : r.Config → Prop} {a b : ℝ}

theorem Typical.exists (h : r.Typical P b) (hb : b < 1) : ∃ c, P c := by
  obtain ⟨p,hp,hP⟩ := h
  obtain ⟨u,hf,hu⟩ := select (fun n => hp n) hb
  have he : ∃ᶠ n : ℤ in atTop, ∀ᶠ L in (u : Filter _), p n L :=
    tendsto_natCast_atTop_atTop.frequently hu
  let S := {n | ∀ᶠ L in (u : Filter (Layer A)), p n L}
  have : (atTop ⊓ 𝓟 S).NeBot := frequently_iff_neBot.mp he
  let v := Ultrafilter.of (atTop ⊓ 𝓟 S)
  have hv : (v : Filter ℤ) ≤ atTop := (Ultrafilter.of_le _).trans inf_le_left
  have hl : S ∈ (v : Filter ℤ) := le_principal_iff.mp ((Ultrafilter.of_le _).trans inf_le_right)
  exact ⟨⟨u,v,hf,hv⟩, hP _ hl⟩

theorem Almost.exists (h : r.Almost P) : ∃ c, P c :=
  (h _ (half_pos zero_lt_one)).exists (half_lt_self zero_lt_one)

theorem Typical.mono (h : r.Typical P a) (hp : ∀ c, P c → Q c) (hle : a ≤ b) :
    r.Typical Q b := by
  obtain ⟨p,hb,hP⟩ := h
  exact ⟨p,fun n => (hb n).mono (by tauto) hle, fun c he => hp c (hP c he)⟩

theorem Almost.mono (h : r.Almost P) (hp : ∀ c, P c → Q c) : r.Almost Q :=
  fun ε he => (h ε he).mono hp le_rfl

theorem Typical.all (h : ∀ c, P c) : r.Typical P 0 :=
  ⟨fun _ _ => True, fun _ => most_all (by simp), fun c _ => h c⟩

theorem Almost.all (h : ∀ c, P c) : r.Almost P :=
  fun _ he => (Typical.all h).mono (fun _ => id) he.le

theorem Typical.and (h : r.Typical P a) (k : r.Typical Q b) :
    r.Typical (fun c => P c ∧ Q c) (a+b) := by
  obtain ⟨p,hp,hP⟩ := h
  obtain ⟨q,hq,hQ⟩ := k
  exact ⟨fun n L => _ ∧ _, fun n => (hp n).and (hq n),
    fun c he => ⟨hP c (he.mono fun _ hn => hn.mono (fun _ => And.left)),
      hQ c (he.mono fun _ hn => hn.mono (fun _ => And.right))⟩⟩

theorem Almost.and (h : r.Almost P) (k : r.Almost Q) :
    r.Almost (fun c => P c ∧ Q c) := by
  intro ε he
  simpa only [add_halves] using (h _ (half_pos he)).and (k _ (half_pos he))

theorem Most.typical {p : Layer A → Prop} (h : r.Most p b) :
    r.Typical (fun c => ∀ᶠ L in c.layers, p L) b :=
  ⟨fun _ => p, fun _ => h, fun _ => eventually_const.mp⟩

variable {ι : Type*} [Countable ι]

theorem Typical.forall_countable {F : ι → r.Config → Prop} {f : ι → ℝ}
    (h : ∀ i, r.Typical (F i) (f i))
    (hf : ∀ s : Finset ι, ∑ i ∈ s, f i ≤ b) :
    r.Typical (fun c => ∀ i, F i c) b := by
  classical
  choose p hp hF using h
  obtain ⟨s,hs⟩ := exists_seq_tendsto (atTop : Filter (Finset ι))
  refine ⟨fun n L => ∀ i ∈ s n.toNat, p i n L,
    fun n => (Most.finset (fun i _ => hp i n)).mono (fun _ => id) (hf _),
    fun c hcn i => hF i c ?_⟩
  have he : ∀ᶠ n : ℤ in atTop, {i} ≤ s n.toNat :=
    (hs.comp (show Tendsto Int.toNat atTop atTop from
      tendsto_atTop.2 fun k => (eventually_ge_atTop (k:ℤ)).mono fun n hn => by omega)).eventually
        (eventually_ge_atTop {i})
  filter_upwards [he.filter_mono c.large, hcn] with n hn hL
  exact hL.mono fun _ hL => hL _ (hn (Finset.mem_singleton_self _))

theorem Almost.forall_countable {F : ι → r.Config → Prop}
    (h : ∀ i, r.Almost (F i)) : r.Almost (fun c => ∀ i, F i c) := by
  intro ε he
  obtain ⟨d,dp,ds⟩ := (countable_univ (α := ι)).exists_pos_forall_sum_le he
  exact Typical.forall_countable (fun i => h i _ (dp i)) (fun s => ds s (subset_univ _))

/-- If individual requests have exceptional budget tending to zero,
one can almost surely hit them all along some common subsequence. -/
theorem almost_subsequence {F : ι → ℕ → r.Config → Prop}
    (h : ∀ i, ∀ ε > 0, ∀ᶠ m in atTop, r.Typical (F i m) ε) :
    r.Almost fun c => ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      ∀ i, ∀ᶠ k in atTop, F i (f k) c := by
  classical
  intro ε he
  obtain ⟨s,hs⟩ := exists_seq_tendsto (atTop : Filter (Finset ι))
  let D := (k : ℕ) × (s k)
  obtain ⟨d,dp,ds⟩ := (countable_univ (α := D)).exists_pos_forall_sum_le he
  have pick (k) : ∃ m ≥ k, ∀ i : s k, r.Typical (F i m) (d ⟨k,i⟩) :=
    ((eventually_ge_atTop k).and (eventually_all.mpr
      fun i : s k => h i _ (dp ⟨k,i⟩))).exists
  choose f hf hF using pick
  have all : r.Typical (fun c => ∀ j : D, F j.2 (f j.1) c) ε :=
    Typical.forall_countable (f := d) (fun j => hF _ _) (fun t => ds t (subset_univ _))
  refine all.mono (fun c hc => ⟨f, tendsto_atTop_mono hf tendsto_id, fun i => ?_⟩) le_rfl
  filter_upwards [hs.eventually (eventually_ge_atTop {i})] with k hk
  exact hc ⟨k,i,hk (Finset.mem_singleton_self _)⟩

def choices (r : Ruler A) : Filter r.Config where
  sets := {s | r.Almost (· ∈ s)}
  univ_sets := Almost.all (fun _ => mem_univ _)
  sets_of_superset h hs := Almost.mono h (fun _ hc => hs hc)
  inter_sets h k := Almost.and h k

theorem eventually_iff : (∀ᶠ c in r.choices, P c) ↔ r.Almost P := Iff.rfl

instance : r.choices.NeBot := by
  constructor
  intro h
  obtain ⟨_,hf⟩ := Almost.exists ((eventually_iff (r := r) (P := fun _ => False)).mp (by rw [h]; simp))
  exact hf

instance : CountableInterFilter r.choices where
  countable_sInter_mem s hs h :=
    letI := hs.to_subtype
    (Almost.forall_countable (F := fun i : s => (· ∈ i.val)) (fun i => h _ i.property)).mono
      (fun _ hc u hu => hc ⟨u,hu⟩)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Ruler
