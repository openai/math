module

public import OAI.NumberTheory.RankCircuits.Tally.Val
public import OAI.NumberTheory.RankCircuits.Tally.X

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ

open Growth NSA Tally
open scoped Classical

set_option synthInstance.maxSize 4096

/-- Standard finite index deck. Bundled for coherent legality law. -/
structure Deck where
  El : Type
  [fin : Fintype El]

attribute [instance] Deck.fin
instance : CoeSort Deck Type := ⟨Deck.El⟩

namespace Deck

variable {I J : Deck}

instance : Law I (internalSpace Dyn.{0}) := Law.pull (std (α := I))

instance : AllLegal I where
  legal_all i := legal_all (std i)

@[legal] theorem legal_std : Legal (std (α := I)) := legal_fun fun _ _ h => h

theorem plot_cases {P : Probe} {A : P → Sort*} {S : Space}
    [∀ p, Law (A p) S] (x : P → I) (hx : Plot x) (y : ∀ p, A p)
    (on : ∀ i (r : P ⟶ᵢ P), (∀ p, x (r p) = i) → Plot (fun p => y (r p))) :
    Plot y := by
  suffices ∀ (s : Finset I) (r : P ⟶ᵢ P), (∀ p, x (r p) ∈ s) → Plot (fun p => y (r p)) by
    have t := this .univ (iid P) (by simp)
    rw [show ieval (iid P) = id from funext iid_apply] at t
    exact t
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ h => S.empty (fun ⟨p⟩ => Finset.notMem_empty _ (h p)) _
  | @insert i s _ ih =>
    intro r hin
    have h : Plot (fun p => std (x (r p)) = std i) := by legal
    obtain ⟨q,hq⟩ := (plot_prop _).mp h
    simp only [std_inj] at hq
    have cmp (r' : P ⟶ᵢ P) :
        ieval (icomp r r') = fun p => r (r' p) := funext (icomp_apply r r')
    apply plot_locality q
    · intro r' h
      have t := on i (icomp r r')
      rw [cmp] at t
      exact t fun p => (hq _).mpr (h p)
    · intro r' h
      have t := ih (icomp r r')
      rw [cmp] at t
      exact t fun p => (Finset.mem_insert.mp (hin _)).resolve_left fun e => h p ((hq _).mp e)

section
variable {A : I → Type*} {S : Space} [∀ i, Law (A i) S]

theorem legal_pi {f : ∀ i, A i} (h : ∀ i, Legal (f i)) : Legal f := by
  refine legal_fun fun P x hx => plot_cases x hx _ fun i r he => ?_
  show Plot (fun p => f (x (r p)))
  unfold Plot
  rw [show (fun p => Law.code (f (x (r p)))) = fun _ => Law.code (f i) from
    funext fun p => congrArg (fun j => Law.code (f j)) (he p)]
  exact h i P

instance [∀ i, AllLegal (A i)] : AllLegal (∀ i, A i) where
  legal_all _ := legal_pi (fun _ => legal_all _)

/-- Helper for `legal`. -/
abbrev lookup (f : ∀ i, A i) (i : I) := f i

@[legal] theorem legal_lookup : Legal (lookup (A := A)) := by unfold lookup; legal

end

@[legal] theorem legal_eq : Legal (@Eq I) := legal_all _

@[legal] theorem legal_sum_res {G : Scale} (s : Finset I) : Legal (s.sum (M := G.R)) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show Finset.sum (M := G.R) (∅ : Finset I) = fun _ => 0 from funext fun _ => by simp]
    legal
  | @insert a s e ih =>
    rw [show Finset.sum (M := G.R) (insert a s) = fun f => f a + s.sum f from
      funext fun _ => Finset.sum_insert e]
    have : Legal (s.sum (M := G.R)) := ih
    legal

end Deck

namespace DeckSums

variable {I K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (s : Finset I)

scoped instance {K : Type*} [Field K] : Display s.sum (s.card : K) := ⟨rfl⟩

scoped instance : Attains (K := K) s.sum false (fun p => ∀ i ∈ s, p i) where
  sure h i _ := h i
  bound {p f} h _ := by
    rcases s.eq_empty_or_nonempty with rfl | t
    · left; change ((∅ : Finset I).card : K) = 0 ∧ _; simp
    right
    obtain ⟨i,hi,e⟩ := s.exists_max_image f t
    refine ⟨?_,i,h i hi,?_⟩
    · exact Nat.cast_pos.mpr t.card_pos
    · change s.sum f ≤ s.card * f i
      focus_sum +ae
      simpa using e

theorem small_nat (k : K) (n : ℕ) : (n : K) ≼ₐ[k] 1 := by
  induction n with
  | zero => rw [Nat.cast_zero]; trop
  | succ n ih => rw [Nat.cast_succ]; trop

scoped instance (k : K) : Ascend s.sum (AlmostLE k) where
  Along p := ∀ i ∈ s, p i
  surely h i _ := h i
  lift _ {_ _} h g e :=
    Attains.ale _ false e h g (small_nat _ s.card) fun _ t => t

scoped instance (k : K) : Ascend s.sum (AlmostEq k) where
  Along p := ∀ i ∈ s, p i
  surely h i _ := h i
  lift _ {_ _} h g e :=
    AlmostLE.antisymm
      (Attains.ale _ false e h g (small_nat _ s.card) fun _ t => t.le)
      (Attains.ale _ false e g h (small_nat _ s.card) fun _ t => t.symm.le)

scoped instance {G : Scale} (k : ℝˢ) (m : G.R) : Val.SmallMass s.sum k m True where
  elim _ _ := small_nat k s.card

scoped instance {G : Scale} {D : Obj} [Testable D] (μ : HMeasure D) [G.ModMass μ] :
    Exchange s.sum (reval (G := G) μ) where
  Side f := ∀ i, Legal (fun j => f j i)
  swap h _ := by
    constructor
    · trivial
    · exact (Sums.sum (reval μ) s (fun i _ => Sums.self _ _ (h i))).eq.symm

end DeckSums

variable {I : Type*} {G : Scale}

theorem val_sum (s : Finset I) (f : I → G.R) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert _ _ h ih => rw [Finset.sum_insert h,Finset.sum_insert h, Scale.R.val_add, ih]

theorem mod_finset_sum (s : Finset I) {f : I → ℝˢ} (hf : ∀ i ∈ s, G.Mod (f i)) :
    G.Mod (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; trop
  | @insert _ _ h ih =>
    rw [Finset.sum_insert h]
    exact (hf _ (Finset.mem_insert_self ..)).add (ih fun i hi => hf _ (Finset.mem_insert_of_mem hi))

theorem res_sum (s : Finset I) {f : I → ℝˢ} (hf : ∀ i ∈ s, G.Mod (f i)) :
    G.res (∑ i ∈ s, f i) = ∑ i ∈ s, G.res (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    have h' : ∀ i ∈ s, G.Mod (f i) := fun i hi => hf _ (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert h, Finset.sum_insert h,
        Scale.res_add (hf _ (Finset.mem_insert_self ..)) (mod_finset_sum s h'), ih h']

end OAI.NumberTheory.RankCircuits.SQ
