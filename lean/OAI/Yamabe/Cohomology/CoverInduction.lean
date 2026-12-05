module

public import OAI.Yamabe.Cohomology.GradedSupport

namespace OAI

/-!
## Open cover induction
A Mayer–Vietoris induction principle for properties stable under directed unions.
-/

public section
open TopologicalSpace

namespace Yamabe.Cohomology.AlexanderSpanier

universe u

variable {X : Type u} [TopologicalSpace X]

/--
A property of open subsets that extends to the empty set and along binary unions
(given the property also on the intersection) and arbitrary directed unions.
-/
structure CoverInduction (P : Opens X → Prop) : Prop where
  empty : P ⊥
  union {U V : Opens X} :
    P U → P V → P (U ⊓ V) → P (U ⊔ V)
  directed {ι : Type u} [Nonempty ι] (f : ι → Opens X) :
    (∀ i, P (f i)) → Directed (· ≤ ·) f → P (⨆ i, f i)

namespace CoverInduction

variable {P : Opens X → Prop}

/-- Extend from an intersection-stable family of good opens to any union thereof. -/
theorem cover (h : CoverInduction P) (B : Set (Opens X))
    (hp : ∀ U ∈ B, P U)
    (hinter : ∀ U ∈ B, ∀ V ∈ B, U ⊓ V ∈ B)
    {U : Opens X} (hcover : ∀ x ∈ U, ∃ V ∈ B, x ∈ V ∧ V ≤ U) :
    P U := by
  classical
  have finite_good (s : Finset U) (f : U → Opens X)
      (hf : ∀ a ∈ s, f a ∈ B) : P (⨆ a ∈ s, f a) := by
    induction s using Finset.induction_on generalizing f with
    | empty => simpa using h.empty
    | @insert a s ha ih =>
      have hfa := hf a (Finset.mem_insert_self ..)
      have hfs x (hx : x ∈ s) := hf x (Finset.mem_insert_of_mem hx)
      simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
      refine h.union (hp _ hfa) (ih _ hfs) ?_
      simp only [inf_iSup_eq]
      exact ih (fun x => f a ⊓ f x) (fun x hx => hinter _ hfa _ (hfs x hx))
  choose f hf hx hsub using fun x : U => hcover x x.property
  let F (s : Finset U) := ⨆ x ∈ s, f x
  have eqn : (⨆ s, F s) = U := by
    apply le_antisymm
    · exact iSup_le (fun s => iSup_le fun x => iSup_le fun _ => hsub x)
    · intro x hxU
      let y : U := ⟨x, hxU⟩
      exact Opens.mem_iSup.mpr ⟨{y}, Opens.mem_iSup.mpr ⟨y, Opens.mem_iSup.mpr ⟨by simp, hx y⟩⟩⟩
  rw [← eqn]
  refine h.directed F (fun s => finite_good s f (fun x _ => hf x)) ?_
  refine directed_of_isDirected_le ?_
  exact fun _ _ hst => biSup_mono (fun _ h => hst h)

end CoverInduction

/-- Supremum preservation from bottom, binary sup and directed sup checks. -/
theorem preserves_sSup {L : Type*} [CompleteLattice L]
    (f : Opens X → L) (hm : Monotone f) (hbot : f ⊥ = ⊥)
    (hsup : ∀ U V, f (U ⊔ V) ≤ f U ⊔ f V)
    (hdir : ∀ {ι : Type u} [Nonempty ι] (U : ι → Opens X), Directed (· ≤ ·) U →
      f (⨆ i, U i) ≤ ⨆ i, f (U i))
    (s : Set (Opens X)) : f (sSup s) = ⨆ U ∈ s, f U := by
  refine le_antisymm ?_ (iSup_le fun _ => iSup_le fun h => hm (le_sSup h))
  let P (U) := f U ≤ ⨆ V ∈ s, f V
  have stable : CoverInduction P :=
    ⟨hbot.trans_le bot_le,
     fun hu hv _ => (hsup _ _).trans (sup_le hu hv),
     fun U h dir => (hdir U dir).trans (iSup_le h)⟩
  apply stable.cover {U | P U} (fun _ => id) (fun _ hu _ _ => (hm inf_le_left).trans hu)
  intro x hx
  obtain ⟨V, hv, hx⟩ := Opens.mem_sSup.mp hx
  exact ⟨V, le_iSup₂ (f := fun V (_ : V ∈ s) => f V) V hv, hx, le_sSup hv⟩

end Yamabe.Cohomology.AlexanderSpanier

/-!
## Cosheaf high vanishing

High-degree acyclicity for a cosheaf complex propagates from an
intersection-stable collection of opens by Mayer–Vietoris.
-/

open TopologicalSpace
namespace Yamabe.Cohomology.AlexanderSpanier.SupportCosheaf

variable {X : Type*} [TopologicalSpace X]
variable {E : RationalComplex}
variable (s : SupportCosheaf X E)

theorem sup_eq (U V : Opens X) :
    s.subspace (U ⊔ V) = s.subspace U ⊔ s.subspace V := by
  simpa only [sSup_pair, iSup_pair] using s.sSup {U,V}

theorem bot_eq : s.subspace ⊥ = ⊥ := by simpa using s.sSup ∅

/-- Exactness at degree n. -/
@[expose] def Exact (n : ℤ) (U : Opens X) : Prop :=
  ∀ ⦃x⦄, x ∈ s.subspace U → E.HasDegree n x → E.d x = 0 → ∃ t ∈ s.subspace U, E.d t = x

/-- Exactness in all degrees higher than d. -/
@[expose] def VanishesAbove (d : ℤ) (U : Opens X) : Prop :=
  ∀ n > d, s.Exact n U

section Split

variable {s}

theorem split_cycle (g : s.Graded) {n : ℤ} {U V : Opens X}
    (h : s.Exact (n+1) (U ⊓ V)) {x : E}
    (hx : x ∈ s.subspace (U ⊔ V)) (hp : E.HasDegree n x) (hd : E.d x = 0) :
    ∃ y ∈ s.subspace U, E.HasDegree n y ∧ E.d y = 0 ∧
    ∃ z ∈ s.subspace V, E.HasDegree n z ∧ E.d z = 0 ∧ y + z = x := by
  rw [sup_eq] at hx
  -- First a split without cocycle condition
  obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp hx
  have cancel : E.d y = -(E.d z) := by
    rw [eq_neg_iff_add_eq_zero, ← map_add, he, hd]
  have hm : E.d y ∈ s.subspace (U ⊓ V) := by
    rw [s.inf]
    refine ⟨g.d hy, ?_⟩
    rw [cancel]
    exact Submodule.neg_mem _ (g.d hz)
  -- Lift common seam discrepancy on overlap and correct
  obtain ⟨t, ht, htd⟩ := h (g.p (n+1) hm) (E.hasDegree_p ..) (by rw [E.d_project, E.d_comp_d, map_zero])
  rw [s.inf] at ht
  refine ⟨_, g.p n (Submodule.sub_mem _ hy ht.1), E.hasDegree_p .., ?_,
          _, g.p n (Submodule.add_mem _ hz ht.2), E.hasDegree_p .., ?_, ?_⟩
  · rw [E.d_project, map_sub, map_sub, htd, E.pp_eq, sub_self]
  · rw [E.d_project, map_add, map_add, htd, E.pp_eq, cancel, map_neg, add_neg_cancel]
  · rw [← map_add, add_comm z t, ← add_assoc, sub_add_cancel, he, hp.eq]

end Split

theorem mem_iSup {ι : Type*} [Nonempty ι] (U : ι → Opens X)
    (h : Directed (· ≤ ·) U) {x : E}
    (hx : x ∈ s.subspace (⨆ i, U i)) : ∃ i, x ∈ s.subspace (U i) := by
  rw [s.iSup] at hx
  refine (Submodule.mem_iSup_of_directed _ ?_).mp hx
  intro i j
  obtain ⟨k, hi, hj⟩ := h i j
  exact ⟨k, s.mono hi, s.mono hj⟩

/-- High-degree vanishing on an intersection-stable basis extends to all opens. -/
theorem high_mvStable (g : s.Graded) (d : ℤ) :
    CoverInduction (s.VanishesAbove d) where
  empty := by
    intro _ _ x hx _ _
    rw [bot_eq, Submodule.mem_bot] at hx
    subst x
    exact ⟨0, Submodule.zero_mem _, map_zero _⟩
  union := by
    intro U V hu hv hint n hn x hx hp hd
    have hn' : d < n + 1 := by omega
    obtain ⟨y, hy, hyp, hyd, z, hz, hzp, hzd, he⟩ :=
      split_cycle g (hint (n+1) hn') hx hp hd
    obtain ⟨p, hpm, hpd⟩ := hu n hn hy hyp hyd
    obtain ⟨q, hqm, hqd⟩ := hv n hn hz hzp hzd
    refine ⟨p + q, Submodule.add_mem _ (s.mono le_sup_left hpm) (s.mono le_sup_right hqm), ?_⟩
    rw [map_add, hpd, hqd, he]
  directed := by
    intro ι _ U hU dir n hn x hx hp hd
    obtain ⟨i, hi⟩ := s.mem_iSup U dir hx
    obtain ⟨p, hpm, hpd⟩ := hU i n hn hi hp hd
    exact ⟨p, s.mono (le_iSup U i) hpm, hpd⟩

/-- Subspace of cycles in degree n. -/
@[expose] def cycles (n : ℤ) (U : Opens X) : Submodule ℚ E where
  carrier := {x | x ∈ s.subspace U ∧ E.HasDegree n x ∧ E.d x = 0}
  zero_mem' := ⟨Submodule.zero_mem _, E.hasDegree_zero _, map_zero _⟩
  add_mem' hx hy := ⟨Submodule.add_mem _ hx.1 hy.1, hx.2.1.add hy.2.1, by
    rw [map_add, hx.2.2, hy.2.2, zero_add]⟩
  smul_mem' c _ hx := ⟨Submodule.smul_mem _ c hx.1, hx.2.1.smul c, by
    rw [map_smul, hx.2.2, smul_zero]⟩

theorem mem_cycles {n : ℤ} {U : Opens X} {x : E} :
    x ∈ s.cycles n U ↔ x ∈ s.subspace U ∧ E.HasDegree n x ∧ E.d x = 0 := Iff.rfl

/-- If the next degree is exact over every open set, cycles also form a cosheaf. -/
@[expose] def topCycles (g : s.Graded) (n : ℤ) (h : ∀ U, s.Exact (n+1) U) : SupportCosheaf X E where
  subspace := s.cycles n
  sSup := by
    apply preserves_sSup
    · intro U V huv x hx
      exact ⟨s.mono huv hx.1, hx.2⟩
    · apply le_bot_iff.mp
      intro x hx
      rw [← s.bot_eq]
      exact hx.1
    · intro U V x hx
      obtain ⟨y, hy, hyp, hyd, z, hz, hzp, hzd, he⟩ :=
        split_cycle g (h _) hx.1 hx.2.1 hx.2.2
      exact Submodule.mem_sup.mpr ⟨y, ⟨hy,hyp,hyd⟩, z, ⟨hz,hzp,hzd⟩, he⟩
    · intro ι _ U dir x hx
      obtain ⟨i, hi⟩ := s.mem_iSup U dir hx.1
      exact (le_iSup (fun i => s.cycles n (U i)) i) ⟨hi,hx.2⟩
  inf U V := by
    ext x
    rw [Submodule.mem_inf, s.mem_cycles, s.mem_cycles, s.mem_cycles, s.inf, Submodule.mem_inf]
    exact ⟨fun hx => ⟨⟨hx.1.1,hx.2⟩,⟨hx.1.2,hx.2⟩⟩, fun hx => ⟨⟨hx.1.1,hx.2.1⟩,hx.1.2⟩⟩

end Yamabe.Cohomology.AlexanderSpanier.SupportCosheaf

end

end OAI
