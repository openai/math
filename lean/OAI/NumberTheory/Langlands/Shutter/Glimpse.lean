module

public import OAI.NumberTheory.Langlands.Shutter.Line
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Localizing by splitting

An ultrafilter of nonzero cuts. It can be refined so as to decide each of
a commuting family of shutters, retaining a predicate (e.g. counterexample)
satisfying a binary splitting principle.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.Shutter
open Filter

variable {C : Ac} [Abel C] {X : C}

structure Glimpse (X : C) where
  ultra : Ultrafilter (Sb X)
  ne : ∀ᶠ U in ultra.toFilter, U ≠ ⊥

namespace Glimpse

variable (g h : Glimpse X)

abbrev f := g.ultra.toFilter

def pure (U : Sb X) (e : U ≠ ⊥) : Glimpse X := ⟨Pure.pure U, e⟩

/-- Eventually supported inside. -/
def At (U : Sb X) := ∀ᶠ V in g.f, V ≤ U

def Reads (a : Shutter X) := g.At a.lit ∨ g.At a.dim

structure Value (r : ℝ → Shutter X) (x : ℝ) : Prop where
  high {y} : x < y → g.At (r y).lit
  low {y} : y < x → g.At (r y).dim

instance : LE (Glimpse X) := ⟨fun g h => ∀ ⦃U⦄, h.At U → g.At U⟩

lemma top : g.At ⊤ := Eventually.of_forall (fun _ => le_top)

lemma bot : ¬ g.At ⊥ := fun h =>
  let ⟨_,j,k⟩ := ((show ∀ᶠ V in g.f, V ≤ ⊥ from h).and g.ne).exists
  k (le_bot_iff.mp j)

variable {g h} {U V : Sb X} {r : ℝ → Shutter X} {x y : ℝ}

lemma At.up (p : g.At U) (l : U ≤ V) : g.At V :=
  Eventually.mono p (fun _ q => q.trans l)

lemma At.inf (p : g.At U) (q : g.At V) : g.At (U ⊓ V) :=
  (Eventually.and p q).mono (fun _ k => le_inf k.1 k.2)

lemma exclusive {a : Shutter X} (p : g.At a.lit) (q : g.At a.dim) : False :=
  g.bot (a.lit_inf_dim ▸ p.inf q)

lemma Value.refine (p : g.Value r x) (l : h ≤ g) : h.Value r x :=
  ⟨fun k => l (p.high k),fun k => l (p.low k)⟩

lemma Value.unique (p : g.Value r x) (q : g.Value r y) : x = y := by
  rcases lt_trichotomy x y with k|k|k
  · obtain ⟨_,u,v⟩ := exists_between k
    exact (exclusive (p.high u) (q.low v)).elim
  · exact k
  · obtain ⟨_,u,v⟩ := exists_between k
    exact (exclusive (q.high u) (p.low v)).elim

lemma exists_value (m : Monotone r) (a b)
    (lo : r a = ⊥) (hi : r b = ⊤)
    (k : ∀ z, g.Reads (r z)) : ∃ x, g.Value r x := by
  let s := {z | g.At (r z).lit}
  have n : s.Nonempty := ⟨b,by show g.At _; rw [hi]; exact g.top⟩
  have l : BddBelow s := ⟨a,fun _ p => le_of_not_gt fun i =>
    g.bot ((At.up p (m i.le).1).up (by rw [lo]; exact le_rfl))⟩
  refine ⟨sInf s,?_,?_⟩
  · intro z p
    obtain ⟨_,q,i⟩ := exists_lt_of_csInf_lt n p
    exact At.up q (m i.le).1
  · intro z p
    exact (k z).resolve_left fun q => p.not_ge (csInf_le l q)

variable {s : Strip} {L : Line X s}

lemma Value.bounds (p : g.Value L.pre x) : x ∈ Set.Icc s.lo s.hi := by
  constructor
  · exact le_of_not_gt fun k => g.bot (by simpa using p.high k)
  · exact le_of_not_gt fun k => g.bot (by simpa using p.low k)

lemma refine_reads (A : Set (Shutter X)) (P : Sb X → Prop)
    (ne : ¬ P ⊥)
    (split : ∀ U, P U → ∀ a ∈ A, P (a.lit ⊓ U) ∨ P (a.dim ⊓ U))
    (ok : ∀ᶠ U in g.f, P U) :
    ∃ h ≤ g, (∀ᶠ U in h.f, P U) ∧ ∀ a ∈ A, h.Reads a := by
  classical
  have aux (s : Finset A) (U : Sb X) : ∃ V, P U → P V ∧ V ≤ U ∧
      ∀ a ∈ s, V ≤ a.1.lit ∨ V ≤ a.1.dim := by
    by_cases k : P U
    case neg => exact ⟨U,fun z => (k z).elim⟩
    induction s using Finset.induction with
    | empty => exact ⟨U,fun _ => ⟨k,le_rfl, by simp⟩⟩
    | @insert a s _ ih =>
      obtain ⟨V, q⟩ := ih
      obtain ⟨p,l,r⟩ := q k
      obtain ⟨W,i,j,m⟩ : ∃ W, P W ∧ W ≤ V ∧ (W ≤ a.1.lit ∨ W ≤ a.1.dim) :=
        (split V p a a.2).elim
          (fun w => ⟨_,w,inf_le_right,.inl inf_le_left⟩)
          (fun w => ⟨_,w,inf_le_right,.inr inf_le_left⟩)
      refine ⟨W,fun _ => ⟨i,j.trans l,fun b t => ?_⟩⟩
      rcases Finset.mem_insert.mp t with rfl|t
      exact m
      exact (r b t).imp (j.trans) (j.trans)
  choose v r using aux
  let u := (Ultrafilter.of atTop).bind fun s => g.ultra.map (v s)
  have out {R : Sb X → Prop} (p : ∀ᶠ s in atTop, ∀ᶠ U in g.f, R (v s U)) :
      ∀ᶠ V in u.toFilter, R V :=
    p.filter_mono (Ultrafilter.of_le _)
  have z : ∀ᶠ V in u.toFilter, P V :=
    out (Eventually.of_forall fun s => ok.mono fun U k => (r s U k).1)
  refine ⟨⟨u,z.mono fun U k l => ne (l ▸ k)⟩, fun U k => ?_,z,fun a m => ?_⟩
  · exact out (Eventually.of_forall fun s => (ok.and k).mono fun V l =>
      (r s V l.1).2.1.trans l.2)
  · apply Ultrafilter.eventually_or.mp
    apply out
    exact (eventually_ge_atTop ({⟨a,m⟩} : Finset A)).mono (fun s e =>
      ok.mono fun U k => (r s U k).2.2 ⟨_,m⟩ (e (by simp)))

lemma start_reads (A : Set (Shutter X)) (P : Sb X → Prop)
    (ne : ¬ P ⊥)
    (split : ∀ U, P U → ∀ a ∈ A, P (a.lit ⊓ U) ∨ P (a.dim ⊓ U))
    (base : P ⊤) :
    ∃ h : Glimpse X, (∀ᶠ U in h.f, P U) ∧ ∀ a ∈ A, h.Reads a :=
  let ⟨_,_,k⟩ := refine_reads (g := pure ⊤ (fun e => ne (e ▸ base))) A P ne split base
  ⟨_,k⟩


lemma Value.clip (p : g.Value L.pre x) {a b : ℝ} (h : a < x) (k : x < b) :
    g.At (L.pre (max a s.lo)).dim ∧ g.At (L.pre (min b s.hi)).lit := by
  constructor
  · rcases le_total a s.lo with i|i
    · simpa [max_eq_right i] using g.top
    · rw [max_eq_left i]; exact p.low h
  · rcases le_total s.hi b with i|i
    · simpa [min_eq_right i] using g.top
    · rw [min_eq_left i]; exact p.high k

end OAI.NumberTheory.Langlands.Shutter.Glimpse
