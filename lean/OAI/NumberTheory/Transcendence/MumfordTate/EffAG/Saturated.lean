module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Lower
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Validity
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Finsupp.Encodable

/-!
# Countable saturation for symbolic computation

We extend `Expr` syntax slightly to allow finite lists of universally
quantified implications between coherent formulas ("sequents").

A direct ultraproduct argument, to provide the compactness/saturation for
lower approximations. In particular, if we have a cover of the saturated
models by sequents, **all** models are covered by a finite subfamily.

The two classes of models are all local rings, and algebraically closed
fields (`Cert.Model` with parameter false and true respectively).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.PP

abbrev Sequent (R ι : Type) [CommRing R] :=
  Σ n : ℕ, Expr R (ι ⊕ Fin n) × Expr R (ι ⊕ Fin n)

/-- A conjunction of sequents. -/
abbrev SeqExpr (R ι : Type) [CommRing R] :=
  List (Sequent R ι)

variable {R S ι κ : Type} [CommRing R] [CommRing S]

def sequentHolds (e : Sequent R ι) (ρ : R →+* S) (a : ι → S) : Prop :=
  ∀ b, holds e.2.1 ρ (Sum.elim a b) → holds e.2.2 ρ (Sum.elim a b)

def seqHolds (e : SeqExpr R ι) (ρ : R →+* S) (a : ι → S) : Prop :=
  ∀ f ∈ e, sequentHolds f ρ a

open Lower

def Saturated (ρ : R →+* S) : Prop :=
  ∀ (ι κ : Type) [Countable ι] [Countable κ] (a : ι → S),
    Compact (fun b : κ → S => fun e => seqHolds e ρ (Sum.elim a b))

structure World (R : Type) [CommRing R] (ι : Type) (ac : Bool) where
  A : Type
  [ring : CommRing A]
  model : Cert.Model ac A
  ρ : R →+* A
  a : ι → A

attribute [instance] World.ring

/-! ## Ultrafilter preliminaries -/

end OAI.NumberTheory.Transcendence.Effective.PP
end
end

noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.PP.RingUltra

open Filter Lower

local notation "U" => Ultrafilter.toFilter (hyperfilter ℕ)

lemma prefixes {I : Type} [Countable I] (s : I → Prop) :
    ∃ l : ℕ → List I, l 0 = [] ∧ (∀ n, ∀ i ∈ l n, s i) ∧
      ∀ i, s i → ∃ n, ∀ m ≥ n, i ∈ l m := by
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat I
  have fin (n) : {i | s i ∧ f i < n}.Finite :=
    ((Set.finite_Iio n).preimage hf.injOn).subset fun _ h => h.2
  refine ⟨fun n => (fin n).toFinset.toList, ?_, ?_, ?_⟩
  · simp
  · simp; exact fun _ _ h _ => h
  · intro i hi
    exact ⟨f i + 1, fun _ h => by simpa [hi]⟩

lemma avoids {I : Type} {Y : Type*} (ev : Y → I → Prop) (s : I → Prop)
    (h : ¬ ∃ l : List I, (∀ i ∈ l, s i) ∧ ∀ y, ∃ i ∈ l, ev y i)
    (l : List I) (hl : ∀ i ∈ l, s i) :
    ∃ y, ∀ i ∈ l, ¬ev y i := by
  by_contra! hn
  exact h ⟨l,hl,hn⟩

lemma compactFrom {I : Type} [Countable I] {Y : Type*}
    {sat : Y → Prop} {ev : Y → I → Prop}
    (lim : ∀ y : ℕ → Y, ∃ z, sat z ∧ ∀ i, ev z i ↔ ∀ᶠ n in U, ev (y n) i) :
    CompactFrom sat ev := by
  intro s hs
  by_contra hn
  obtain ⟨l,_,mem,cov⟩ := prefixes s
  choose y hy using fun n => avoids ev s hn (l n) (mem n)
  obtain ⟨z,hz,h⟩ := lim y
  obtain ⟨i,hi,e⟩ := hs z hz
  obtain ⟨n,hn⟩ := cov i hi
  obtain ⟨m,hm,g⟩ := (((eventually_ge_atTop n).filter_mono Nat.hyperfilter_le_atTop).and
    ((h i).mp e)).exists
  exact hy m i (hn m hm) g

lemma compact {I : Type} [Countable I] {Y : Type} {X : ℕ → Type}
    (lim : (∀ n, X n) → Y) (surj : Function.Surjective lim)
    (p : ∀ n, X n → I → Prop) {ev : Y → I → Prop}
    (h : ∀ x i, ev (lim x) i ↔ ∀ᶠ n in U, p n (x n) i) :
    Compact ev := by
  classical
  intro s hs
  by_contra hn
  obtain ⟨l,_,mem,cov⟩ := prefixes s
  have ex (k : ℕ) : ∃ x : ∀ n, X n, ∀ᶠ n in U, ∀ i ∈ l k, ¬p n (x n) i := by
    obtain ⟨y,hy⟩ := avoids ev s hn (l k) (mem k)
    obtain ⟨x,rfl⟩ := surj y
    refine ⟨x,(eventually_all_finite (l k).finite_toSet).mpr ?_⟩
    intro i hi
    rw [Ultrafilter.eventually_not, ← h]
    exact hy i hi
  choose x hx using ex
  let P (n k) := ∀ i ∈ l k, ¬p n (x k n) i
  let r (n) := Nat.findGreatest (P n) n
  obtain ⟨i,hi,e⟩ := hs (lim fun n => x (r n) n)
  rw [h] at e
  obtain ⟨k,hk⟩ := cov i hi
  obtain ⟨n,⟨g,hg⟩,hn⟩ := ((e.and (hx k)).and
    ((eventually_ge_atTop k).filter_mono Nat.hyperfilter_le_atTop)).exists
  have hr : k ≤ r n := Nat.le_findGreatest hn hg
  have : P n (r n) := Nat.findGreatest_spec hn hg
  exact this i (hk _ hr) g

section
variable {X : ℕ → Type} [∀ n, Nonempty (X n)] {Y : Type}
    {P : ∀ n, X n → Prop} {Q : Y → Prop}
    (lim : (∀ n, X n) → Y) (surj : Function.Surjective lim)
include surj

lemma ex (h : ∀ x, Q (lim x) ↔ ∀ᶠ n in U, P n (x n)) :
    (∃ y, Q y) ↔ ∀ᶠ n in U, ∃ x, P n x := by
  classical
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := surj y
    exact ((h x).mp hy).mono (fun _ h => ⟨_,h⟩)
  · intro g
    let x (n) := if h : ∃ x, P n x then h.choose else Classical.ofNonempty
    exact ⟨lim x,(h x).mpr (g.mono fun _ e => by dsimp only [x]; rw [dite_eq_left e]; exact e.choose_spec)⟩

lemma all (h : ∀ x, Q (lim x) ↔ ∀ᶠ n in U, P n (x n)) :
    (∀ y, Q y) ↔ ∀ᶠ n in U, ∀ x, P n x := by
  rw [← not_iff_not, ← Ultrafilter.eventually_not]
  simp only [not_forall]
  exact ex lim surj (fun x => by rw [Ultrafilter.eventually_not, h])

end

/-! ## Ring ultraproduct -/

variable (A : ℕ → Type) [∀ n, CommRing (A n)]

def ideal : Ideal (∀ n, A n) where
  carrier := {x | ∀ᶠ n in U, x n = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' := fun hx hy => (Eventually.and hx hy).mono fun _ h => by
    rw [Pi.add_apply, h.1, h.2, add_zero]
  smul_mem' := fun _ _ h => (Eventually.mono h) fun _ g => by
    rw [smul_eq_mul, Pi.mul_apply, g, mul_zero]

abbrev Ring := (∀ n, A n) ⧸ ideal A

variable {A} {R ι κ : Type} [CommRing R]

def lim : (∀ n, A n) →+* Ring A := Ideal.Quotient.mk _

lemma lim_zero (x : ∀ n, A n) : lim x = 0 ↔ ∀ᶠ n in U, x n = 0 :=
  Ideal.Quotient.eq_zero_iff_mem

def tuple (a : ∀ n, ι → A n) (i : ι) : Ring A := lim fun n => a n i

lemma tuple_surj : Function.Surjective (tuple (A := A) (ι := ι)) := by
  intro b
  choose x hx using fun i => Ideal.Quotient.mk_surjective (b i)
  exact ⟨fun n i => x i n, funext hx⟩

lemma elim (a : ∀ n, ι → A n) (b : ∀ n, κ → A n) :
    Sum.elim (tuple a) (tuple b) = tuple (fun n => Sum.elim (a n) (b n)) := by
  funext i
  cases i <;> rfl

lemma model {ac : Bool} (h : ∀ n, Cert.Model ac (A n)) : Cert.Model ac (Ring A) := by
  constructor
  · have : ∀ n, Nontrivial (A n) := fun n => (h n).1
    refine ⟨1,0,?_⟩
    rw [← map_one lim, Ne, lim_zero, ← Ultrafilter.eventually_not]
    exact Eventually.of_forall fun _ => one_ne_zero
  · intro r k z
    obtain ⟨x,rfl⟩ := tuple_surj z
    refine (ex lim Ideal.Quotient.mk_surjective (P := fun n y =>
      ∃ b, Cert.req ac r k (x n) y b = 0) ?_).mpr (Eventually.of_forall fun n => (h n).2 ..)
    intro y
    rw [Ultrafilter.eventually_exists_iff]
    apply exists_congr
    intro b
    let x' := fun i n => x n i
    change Cert.req _ _ _ (lim ∘ x') _ _ = 0 ↔ _
    rw [← Cert.req_map, lim_zero]
    apply eventually_congr
    refine Eventually.of_forall fun n => ?_
    change Pi.evalRingHom A n (Cert.req ..) = 0 ↔ _
    rw [Cert.req_map]
    rfl

variable (ρ : ∀ n, R →+* A n)

def base : R →+* Ring A := lim.comp (RingHom.pi ρ)

open MvPolynomial in
lemma los_poly (p : MvPolynomial ι R) (a : ∀ n, ι → A n) :
    eval₂ (base ρ) (tuple a) p = 0 ↔ ∀ᶠ n in U, eval₂ (ρ n) (a n) p = 0 := by
  let a' := fun i n => a n i
  change eval₂ (lim.comp _) (lim ∘ a') p = 0 ↔ _
  rw [← eval₂_comp_left, lim_zero]
  apply eventually_congr
  refine Eventually.of_forall fun n => ?_
  change Pi.evalRingHom A n (eval₂ ..) = 0 ↔ _
  rw [eval₂_comp_left]
  rfl

lemma los (e : Expr R ι) (a : ∀ n, ι → A n) :
    holds e (base ρ) (tuple a) ↔ ∀ᶠ n in U, holds e (ρ n) (a n) := by
  rw [holds]
  refine Iff.trans ?_ (Ultrafilter.eventually_exists_mem_iff
    (P := fun c n => clauseHolds c (ρ n) (a n)) e.finite_toSet).symm
  refine exists_congr fun c => and_congr Iff.rfl ?_
  unfold clauseHolds
  apply ex tuple tuple_surj
  intro w
  rw [elim]
  refine Iff.trans ?_ (eventually_all_finite c.2.finite_toSet).symm
  exact forall_congr' fun _ => forall_congr' fun _ => los_poly ..

lemma los_seq (e : SeqExpr R ι) (a : ∀ n, ι → A n) :
    seqHolds e (base ρ) (tuple a) ↔ ∀ᶠ n in U, seqHolds e (ρ n) (a n) := by
  unfold seqHolds
  refine Iff.trans ?_ (eventually_all_finite e.finite_toSet).symm
  refine forall_congr' fun _ => forall_congr' fun _ => ?_
  unfold sequentHolds
  apply all tuple tuple_surj
  intro b
  rw [elim, los, los, Ultrafilter.eventually_imp]

variable [Countable R]

attribute [local instance] Cert.polyCountable

lemma saturated : Saturated (base ρ) := by
  intro ι κ _ _ x
  obtain ⟨a,rfl⟩ := tuple_surj x
  exact compact tuple tuple_surj
    (fun n b e => seqHolds e (ρ n) (Sum.elim (a n) b))
    (fun b e => by rw [elim,los_seq])

end OAI.NumberTheory.Transcendence.Effective.PP.RingUltra

namespace OAI.NumberTheory.Transcendence.Effective.PP

open RingUltra Lower

attribute [local instance] Cert.polyCountable

public theorem compact_world (R : Type) [CommRing R] [Countable R]
    (ι : Type) [Countable ι] (ac : Bool) :
    CompactFrom (fun w : World R ι ac => Saturated w.ρ)
      (fun w e => seqHolds e w.ρ w.a) := by
  apply compactFrom
  intro w
  let ρ := fun n => (w n).ρ
  let a := fun n => (w n).a
  exact ⟨⟨_,model (fun n => (w n).model),base ρ,tuple a⟩,
    saturated _, fun e => los_seq ρ e a⟩

end OAI.NumberTheory.Transcendence.Effective.PP
