module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Inertia
public import OAI.NumberTheory.Transcendence.AffineSol

/-!
# The formal Puiseux fiber and its representatives
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux

open Series LaurentSeries Inertia

variable {A k : Type} [CommRing A] [Field k]

/-- The fiber of the affine over a Laurent series point, evaluated
in the Puiseux field. Use algebraically closed coefficients in
characteristic zero for a geometric fiber. -/
abbrev formalFiber (base : A →+* k⸨X⸩) (B : Type) [CommRing B] [Algebra A B] :=
  Sol ((send 1).comp base) B

variable {base : A →+* k⸨X⸩} {B : Type} [CommRing B] [Algebra A B]

/-- This series is a representative, at positive denominator e. -/
def Rep (p : formalFiber base B) (e : ℕ+) (f : B →+* k⸨X⸩) :=
  ∀ b, send e (f b) = p b

lemma Rep_branch {e} (f : B →+* k⸨X⸩) :
    (∃ p : formalFiber base B, Rep p e f) ↔
    ∀ a, f (algebraMap A B a) = expand e (base a) := by
  refine ⟨?_, fun h => ⟨⟨(send e).comp f, fun a => by
    rw [RingHom.comp_apply, h, send_base]; rfl⟩, fun _ => rfl⟩⟩
  rintro ⟨p,h⟩ a
  apply (send e).injective
  rw [h, p.commutes, send_base]; rfl

-- After private lifts and covers_ft in PeriodRelations.Cycle.FiniteDescent
lemma factor_of_range {S T U : Type} [CommRing S] [CommRing T] [CommRing U]
    (g : S →+* U) (f : T →+* U) (hf : Function.Injective f)
    (h : ∀ x, g x ∈ Set.range f) :
    ∃ j : S →+* T, ∀ x, f (j x) = g x := by
  let e := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  let m := g.codRestrict f.range h
  exact ⟨e.symm.toRingHom.comp m, fun x =>
    congrArg Subtype.val (e.apply_symm_apply (m x))⟩

lemma exists_rep [Algebra.FiniteType A B] (p : formalFiber base B) :
    ∃ e f, Rep p e f := by
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := A) (A := B)
  obtain ⟨e,he⟩ := Series.exists_denominator _ (s.finite_toSet.image p)
  refine ⟨e, factor_of_range p.toRingHom (send e) (send (k := k) e).injective ?_⟩
  intro x
  have hx : x ∈ Algebra.adjoin A (s : Set B) := hs.symm ▸ Algebra.mem_top
  refine Algebra.adjoin_induction (p := fun x _ => p x ∈ (send e).range)
    (fun x h => he ⟨x, h, rfl⟩) ?_ ?_ ?_ hx
  · intro a; rw [p.commutes]; exact ⟨_, send_base _ _⟩
  · intros; rw [map_add]; exact add_mem ‹_› ‹_›
  · intros; rw [map_mul]; exact mul_mem ‹_› ‹_›

variable (base B) in
/-- Inertia action on formal fibers. -/
def spin : Inertia k →* Equiv.Perm (formalFiber base B) :=
  letI : MulAction (Inertia k) (formalFiber base B) := {
    smul σ p := (p.map σ.toRingEquiv.toRingHom).ofEq (RingHom.ext fun _ => Inertia.send_one ..)
    one_smul _ := Sol.ext fun _ => rfl
    mul_smul _ _ _ := Sol.ext fun _ => rfl }
  MulAction.toPermHom _ _

lemma spin_apply (σ : Inertia k) (p : formalFiber base B) (b : B) :
    spin base B σ p b = σ (p b) := rfl

lemma spin_pow_fixed {σ : Inertia k} (hg : Generator σ) (e : ℕ+) (p : formalFiber base B) :
    spin base B (σ ^ (e : ℕ)) p = p ↔ ∃ f, Rep p e f := by
  refine ⟨?_, ?_⟩
  · intro h
    exact factor_of_range p.toRingHom (send e) (send (k := k) e).injective
      (fun b => (hg.pow_fixed_iff _ _).mp (DFunLike.congr_fun h b))
  · rintro ⟨_,h⟩
    exact Sol.ext fun b => (hg.pow_fixed_iff _ _).mpr ⟨_, h b⟩

lemma spin_pow_fixed_iff {σ : Inertia k} (hg : Generator σ) (e : ℕ+) (p : formalFiber base B) :
    spin base B (σ ^ (e : ℕ)) p = p ↔
      ∀ τ, spin base B (τ ^ (e : ℕ)) p = p :=
  ⟨fun h τ => Sol.ext fun b =>
    (hg.all_pow_fixed e (p b)).mp (DFunLike.congr_fun h b) τ, fun h => h _⟩

variable {K : Type} [Field K] {target : A →+* K⸨X⸩}

/-- Act on coefficients. -/
def forward (f : k →+* K) (h : ∀ a, mapHom f (base a) = target a)
    (p : formalFiber base B) : formalFiber target B :=
  (p.map (map f)).ofEq (RingHom.ext fun a => by
    simp only [RingHom.comp_apply, map_send, h])

lemma forward_apply (f : k →+* K) (h : ∀ a, mapHom f (base a) = target a)
    (p : formalFiber base B) (b : B) :
    forward f h p b = map f (p b) := rfl

lemma Rep.forward (f : k →+* K) (h : ∀ a, mapHom f (base a) = target a)
    {p : formalFiber base B} {e g} (hp : Rep p e g) :
    Rep (forward f h p) e ((mapHom f).comp g) := by
  intro b; rw [forward_apply, ← hp, map_send]; rfl

lemma forward_injective (f : k →+* K) (h : ∀ a, mapHom f (base a) = target a) :
    Function.Injective (forward (B := B) f h) :=
  fun _ _ h => Sol.ext fun b => (map f).injective (DFunLike.congr_fun h b)

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux
