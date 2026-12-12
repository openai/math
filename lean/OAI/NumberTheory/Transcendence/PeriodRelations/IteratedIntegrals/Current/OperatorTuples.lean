module

public import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Current.JetCriterion
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Model utilities

For the operator tuples in the finite-jets argument.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Current.Model
open Module Function

variable {L : Type} {D X Y Z : Model L}

@[simp] lemma word_nil (X : Model L) : X.word [] = 1 := rfl

@[simp] lemma word_cons (X : Model L) (l) (w) :
    X.word (l :: w) = X.act l * X.word w := by
  simp [word]

lemma word_append (X : Model L) (u w) :
    X.word (u ++ w) = X.word u * X.word w := by
  simp [word]

/-- Equivariance. -/
@[expose] def Hom (f : X.V →ₗ[ℂ] Y.V) : Prop :=
  ∀ l x, f (X.act l x) = Y.act l (f x)

variable {f : X.V →ₗ[ℂ] Y.V} {g : Y.V →ₗ[ℂ] Z.V}

lemma Hom.comp (hg : Hom g) (hf : Hom f) : Hom (g ∘ₗ f) := by
  intro l x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hf, hg]

lemma Hom.word (hf : Hom f) (w) (x) :
    f (X.word w x) = Y.word w (f x) := by
  induction w with
  | nil => rfl
  | cons l w h => rw [word_cons, word_cons, End.mul_apply, End.mul_apply, hf, h]

@[expose] def Iso (X Y : Model L) : Prop :=
  ∃ e : X.V ≃ₗ[ℂ] Y.V, Hom e.toLinearMap

@[refl] lemma Iso.refl (X : Model L) : X.Iso X :=
  ⟨.refl ℂ X.V, fun _ _ => rfl⟩

@[symm] lemma Iso.symm : X.Iso Y → Y.Iso X := by
  rintro ⟨e, h⟩
  refine ⟨e.symm, ?_⟩
  intro l y
  apply e.injective
  change e (e.symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  exact ((h _ _).trans (by simp)).symm

lemma Iso.trans : X.Iso Y → Y.Iso Z → X.Iso Z := by
  rintro ⟨e, he⟩ ⟨e', he'⟩
  exact ⟨e.trans e', he'.comp he⟩

lemma Hom.iso (h : Hom f) (hf : Bijective f) : X.Iso Y :=
  ⟨.ofBijective f hf, h⟩

lemma Iso.trace (h : X.Iso Y) (w) : X.trace w = Y.trace w := by
  obtain ⟨e, h⟩ := h
  unfold Model.trace
  rw [← LinearMap.trace_conj' _ e]
  congr 1
  ext y
  change e (X.word w (e.symm y)) = _
  exact (h.word _ _).trans (by simp)

lemma Stable.top (X : Model L) : X.Stable ⊤ := fun _ _ _ => trivial

lemma Stable.bot (X : Model L) : X.Stable ⊥ := by
  intro l x hx
  rw [show x = 0 from hx, map_zero]
  exact zero_mem _

lemma Stable.comap (hf : Hom f) {N} (h : Y.Stable N) :
    X.Stable (N.comap f) := by
  intro l x hx
  rw [Submodule.mem_comap, hf]
  exact h _ _ hx

lemma Hom.ker (hf : Hom f) : X.Stable (LinearMap.ker f) :=
  (Stable.bot Y).comap hf

lemma Hom.range (hf : Hom f) : Y.Stable (LinearMap.range f) := by
  rintro l _ ⟨x, rfl⟩
  exact ⟨_, hf l x⟩

variable {N : Submodule ℂ X.V}

abbrev Stable.sub (h : X.Stable N) : Model L where
  V := N
  act l := (X.act l).restrict (fun _ => h l _)

abbrev Stable.quot (h : X.Stable N) : Model L where
  V := X.V ⧸ N
  act l := N.mapQ _ (X.act l) (fun x => h l x)

lemma Stable.incl (h : X.Stable N) :
    Hom (X := h.sub) N.subtype :=
  fun _ _ => rfl

lemma Stable.proj (h : X.Stable N) :
    Hom (Y := h.quot) N.mkQ :=
  fun _ _ => rfl

lemma occurs_iff :
    D.Occurs X ↔ ∃ (N : Submodule ℂ X.V) (h : X.Stable N)
      (f : h.sub.V →ₗ[ℂ] D.V), Surjective f ∧ Hom f :=
  Iff.rfl

lemma occurs_of_kernel {a : X.V →ₗ[ℂ] D.V}
    (hf : Hom f) (ha : Hom a) (surj : Surjective a)
    (hk : LinearMap.ker f ≤ LinearMap.ker a) :
    D.Occurs Y := by
  let b := ((LinearMap.ker f).liftQ a hk) ∘ₗ f.quotKerEquivRange.symm.toLinearMap
  have hb (x) : b (f.rangeRestrict x) = a x := by
    change b (f.quotKerEquivRange (Submodule.Quotient.mk x)) = _
    simp [b]
  refine ⟨_, hf.range, b, ?_, ?_⟩
  · intro d
    obtain ⟨x, rfl⟩ := surj d
    exact ⟨_, hb x⟩
  intro l y
  obtain ⟨x, rfl⟩ := LinearMap.surjective_rangeRestrict f y
  rw [hb, ← ha, ← hb]
  exact congrArg b (Subtype.ext (hf _ _).symm)

lemma Hom.id (X : Model L) : Hom (LinearMap.id : X.V →ₗ[ℂ] X.V) :=
  fun _ _ => rfl

lemma Hom.occurs_of_surjective (hf : Hom f) (hs : Surjective f) :
    Y.Occurs X :=
  occurs_of_kernel (Hom.id X) hf hs (by simp)

@[refl] lemma Occurs.refl (X : Model L) : X.Occurs X :=
  (Hom.id X).occurs_of_surjective fun x => ⟨x, rfl⟩

lemma Occurs.of_injective (h : D.Occurs X)
    (hf : Hom f) (hi : Injective f) : D.Occurs Y := by
  obtain ⟨N, hN, a, hs, ha⟩ := occurs_iff.mp h
  exact occurs_of_kernel (hf.comp hN.incl) ha hs
    (by
      apply le_trans (b := ⊥) _ bot_le
      exact le_of_eq (LinearMap.ker_eq_bot.mpr fun _ _ h => Subtype.ext (hi h)))

lemma Hom.occurs_of_injective (hf : Hom f) (hi : Injective f) : X.Occurs Y :=
  (Occurs.refl X).of_injective hf hi

lemma Occurs.of_surjective (h : D.Occurs Y)
    (hf : Hom f) (hs : Surjective f) : D.Occurs X := by
  obtain ⟨N, hN, a, hsa, ha⟩ := h
  refine ⟨_, hN.comap hf, a ∘ₗ f.restrict (fun _ h => h), hsa.comp ?_, ?_⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨⟨x, hy⟩, rfl⟩
  · intro l x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← ha]
    exact congrArg a (Subtype.ext (hf _ _))

lemma Occurs.trans (h : D.Occurs X) (k : X.Occurs Y) : D.Occurs Y := by
  obtain ⟨N, hN, a, hs, ha⟩ := occurs_iff.mp k
  exact (h.of_surjective ha hs).of_injective hN.incl Subtype.val_injective

lemma Iso.occurs (h : X.Iso Y) : X.Occurs Y := by
  obtain ⟨e, he⟩ := h
  exact he.occurs_of_injective e.injective

/-- Allowing simple modules of trivial action and the zero module here. -/
@[expose] def Irr (X : Model L) : Prop :=
  ∀ N, X.Stable N → N = ⊥ ∨ N = ⊤

lemma Simple.irreducible (h : X.Simple) : X.Irr := h.irr

lemma Simple.nontrivial (h : X.Simple) : Nontrivial X.V := by
  cases subsingleton_or_nontrivial X.V with
  | inr h => exact h
  | inl _ =>
    obtain ⟨_, ne⟩ := h.active
    exact (ne (LinearMap.ext fun _ => Subsingleton.elim _ _)).elim

lemma Hom.surjective (hf : Hom f) (h : Y.Irr) (ne : f ≠ 0) : Surjective f :=
  LinearMap.range_eq_top.mp ((h _ hf.range).resolve_left
    (fun he => ne (LinearMap.range_eq_bot.mp he)))

lemma Hom.injective (hf : Hom f) (h : X.Irr) (ne : f ≠ 0) : Injective f :=
  LinearMap.ker_eq_bot.mp ((h _ hf.ker).resolve_right
    (fun he => ne (LinearMap.ker_eq_top.mp he)))

lemma Occurs.exact (h : D.Occurs Y) (hd : D.Irr)
    (hf : Hom f) (hg : Hom g)
    (hk : LinearMap.ker g ≤ LinearMap.range f) :
    D.Occurs X ∨ D.Occurs Z := by
  obtain ⟨N, hN, a, hs, ha⟩ := occurs_iff.mp h
  by_cases hk' : LinearMap.ker (g ∘ₗ N.subtype) ≤ LinearMap.ker a
  · right
    exact occurs_of_kernel (hg.comp hN.incl) ha hs hk'
  · left
    have h' := hN.comap hf
    let b : h'.sub.V →ₗ[ℂ] hN.sub.V := f.restrict (fun _ h => h)
    have hb : Hom b := fun _ _ => Subtype.ext (hf _ _)
    refine occurs_iff.mpr ⟨_, h', _, (ha.comp hb).surjective hd ?_, ha.comp hb⟩
    intro he
    apply hk'
    rintro ⟨y, hy⟩ hy'
    obtain ⟨x, rfl⟩ := hk (show y ∈ LinearMap.ker g from hy')
    exact LinearMap.congr_fun he ⟨x, hy⟩

lemma Occurs.sub_or_quot (h : D.Occurs X) (hd : D.Irr) (hn : X.Stable N) :
    D.Occurs hn.sub ∨ D.Occurs hn.quot :=
  h.exact hd hn.incl hn.proj (by rw [Submodule.ker_mkQ, Submodule.range_subtype])

lemma Stable.occurs_sub (hn : X.Stable N) : hn.sub.Occurs X :=
  hn.incl.occurs_of_injective Subtype.val_injective

lemma Stable.occurs_quot (hn : X.Stable N) : hn.quot.Occurs X :=
  hn.proj.occurs_of_surjective N.mkQ_surjective

lemma Occurs.iso_of_irr (h : D.Occurs X) (hx : X.Irr) [Nontrivial D.V] :
    D.Iso X := by
  obtain ⟨N, hN, a, hs, ha⟩ := occurs_iff.mp h
  obtain ⟨d, nd⟩ := exists_ne (0 : D.V)
  obtain ⟨x, rfl⟩ := hs d
  have ht : N = ⊤ := (hx _ hN).resolve_left fun he => by
    subst N
    exact nd (by rw [show x = 0 from Subtype.ext x.property, map_zero])
  subst N
  let f : X.V →ₗ[ℂ] D.V := a ∘ₗ LinearMap.codRestrict ⊤ LinearMap.id (fun _ => trivial)
  have hf : Hom f := fun l x => ha l ⟨x, trivial⟩
  refine (hf.iso ⟨hf.injective hx (fun he => nd (LinearMap.congr_fun he x.val)), ?_⟩).symm
  intro y
  obtain ⟨x, rfl⟩ := hs y
  exact ⟨x.val, rfl⟩

/-- Finitely many active simples up to isomorphism. -/
lemma finite_simple (X : Model L) [FiniteDimensional ℂ X.V] :
    ∃ s : Set (Model L), s.Finite ∧
      (∀ E ∈ s, E.Simple ∧ E.Occurs X) ∧
      ∀ D : Model L, D.Simple → D.Occurs X → ∃ E ∈ s, D.Iso E := by
  induction nh : finrank ℂ X.V using Nat.strong_induction_on generalizing X with
  | h n ih =>
    by_cases irr : X.Irr
    · by_cases hx : ∃ D : Model L, D.Simple ∧ D.Occurs X
      · obtain ⟨E, he, ho⟩ := hx
        have := he.nontrivial
        refine ⟨{E}, Set.finite_singleton _, by simpa using And.intro he ho, ?_⟩
        intro D hd od
        have := hd.nontrivial
        exact ⟨E, rfl, (od.iso_of_irr irr).trans (ho.iso_of_irr irr).symm⟩
      · exact ⟨∅, Set.finite_empty, by simp, fun D hd od => (hx ⟨D, hd, od⟩).elim⟩
    unfold Irr at irr
    push Not at irr
    obtain ⟨N, h, hb, ht⟩ := irr
    have := Submodule.nontrivial_iff_ne_bot.mpr hb
    have lt : finrank ℂ (X.V ⧸ N) < n := by
      rw [← nh, ← N.finrank_quotient_add_finrank]
      exact lt_add_of_pos_right _ Module.finrank_pos
    obtain ⟨s, fs, hs, us⟩ := ih _ (nh ▸ Submodule.finrank_lt ht) h.sub rfl
    obtain ⟨t, ft, ht', ut⟩ := ih _ lt h.quot rfl
    refine ⟨s ∪ t, fs.union ft, ?_, ?_⟩
    · rintro E (he|he)
      · exact ⟨(hs E he).1, (hs E he).2.trans h.occurs_sub⟩
      · exact ⟨(ht' E he).1, (ht' E he).2.trans h.occurs_quot⟩
    · intro D hd od
      rcases od.sub_or_quot hd.irreducible h with ho | ho
      · obtain ⟨E, he, e⟩ := us D hd ho
        exact ⟨E, .inl he, e⟩
      · obtain ⟨E, he, e⟩ := ut D hd ho
        exact ⟨E, .inr he, e⟩

/-- Any constituent's actions can also be computed as a matrix block. -/
lemma Occurs.block (h : D.Occurs X) :
    ∃ i : D.V →ₗ[ℂ] X.V, ∃ p : X.V →ₗ[ℂ] D.V,
    ∀ w, p ∘ₗ X.word w ∘ₗ i = D.word w := by
  obtain ⟨N, hN, f, hf, eqf⟩ := occurs_iff.mp h
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective f (LinearMap.range_eq_top.mpr hf)
  obtain ⟨p, hp⟩ := f.exists_extend
  refine ⟨N.subtype ∘ₗ g, p, ?_⟩
  intro w
  ext x
  change p (X.word w (N.subtype (g x))) = _
  rw [← hN.incl.word]
  rw [← LinearMap.comp_apply, hp, eqf.word]
  exact congrArg _ (LinearMap.congr_fun hg x)

lemma Occurs.act_eq_zero (h : D.Occurs X) {l} (hl : X.act l = 0) :
    D.act l = 0 := by
  obtain ⟨i, p, hb⟩ := h.block
  simpa [hl] using (hb [l]).symm

section Pull
variable {G : Type}

abbrev pull (M : Model G) (a : L → G) : Model L where
  V := M.V
  act l := M.act (a l)

lemma Iso.pull {A B : Model G} (h : A.Iso B) (a : L → G) :
    (A.pull a).Iso (B.pull a) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun _ _ => he _ _⟩

lemma Stable.span_apply (hN : X.Stable N)
    {A : End ℂ X.V} (ha : A ∈ Submodule.span ℂ (Set.range X.act))
    {x} (hx : x ∈ N) : A x ∈ N := by
  induction ha using Submodule.span_induction with
  | mem _ h => obtain ⟨l, rfl⟩ := h; exact hN l x hx
  | zero => exact zero_mem _
  | add _ _ _ _ h k => exact add_mem h k
  | smul _ _ _ h => exact N.smul_mem _ h

lemma lift_simple (M : Model G) (a : L → G)
    (ha : ∀ g, M.act g ∈ Submodule.span ℂ (Set.range (M.pull a).act))
    (hd : D.Simple) (ho : D.Occurs (M.pull a)) :
    ∃ E : Model G, E.Simple ∧ E.Occurs M ∧ D.Iso (E.pull a) := by
  obtain ⟨N, hN, f, hf, eqf⟩ := occurs_iff.mp ho
  obtain ⟨r, hr⟩ := LinearMap.exists_rightInverse_of_surjective f (LinearMap.range_eq_top.mpr hf)
  obtain ⟨p, hp⟩ := f.exists_extend
  let b := N.subtype ∘ₗ r
  have hp' (l) (x : N) :
      p (M.act (a l) (N.subtype x)) = D.act l (f x) :=
    (LinearMap.congr_fun hp _).trans (eqf l x)
  let E : Model G := {
    V := D.V
    act g := p ∘ₗ M.act g ∘ₗ b }
  have hact (l) (d : D.V) : E.act (a l) d = D.act l d :=
    (hp' l (r d)).trans (congrArg _ (LinearMap.congr_fun hr d))
  refine ⟨E, ⟨hd.finite, ?_, ?_⟩, ?_, ⟨.refl _ _, fun l d => (hact l d).symm⟩⟩
  · obtain ⟨l, hl⟩ := hd.active
    exact ⟨a l, fun he => hl (LinearMap.ext fun d =>
      (hact l d).symm.trans (LinearMap.congr_fun he d))⟩
  · intro S h
    refine hd.irr S ?_
    intro l d h'
    rw [← hact]
    exact h _ _ h'
  · have hn : M.Stable N := fun g _ => hN.span_apply (ha g)
    refine ⟨N, hn, f, hf, ?_⟩
    intro g x
    refine (LinearMap.congr_fun hp _).symm.trans ?_
    change p (M.act g x) = p (M.act g (b (f x)))
    generalize ht : M.act g = t
    have ht' := ht ▸ ha g
    clear ht
    induction ht' using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨l, rfl⟩ := h
      exact (hp' l x).trans (hact l (f x)).symm
    | zero => rfl
    | add _ _ _ _ h k =>
      rw [LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, h, k]
    | smul _ _ _ h =>
      rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul, h]

end Pull

/-- All words (including 1) span on any irreducible finite-dimensional model,
by Jacobson density. -/
lemma Irr.word_span (h : X.Irr) [FiniteDimensional ℂ X.V] :
    Submodule.span ℂ (Set.range X.word) = ⊤ := by
  nontriviality X.V
  let R : Subalgebra ℂ (End ℂ X.V) := {
    __ := Submodule.span ℂ (Set.range X.word)
    mul_mem' := by
      intro a b ha hb
      change a * b ∈ Submodule.span ℂ (Set.range X.word)
      induction ha, hb using Submodule.span_induction₂ with
      | mem_mem _ _ ha hb =>
        obtain ⟨u, rfl⟩ := ha
        obtain ⟨v, rfl⟩ := hb
        exact Submodule.subset_span ⟨_, word_append _ u v⟩
      | zero_left => rw [zero_mul]; exact zero_mem _
      | zero_right => rw [mul_zero]; exact zero_mem _
      | add_left _ _ _ _ _ _ i j => rw [add_mul]; exact add_mem i j
      | add_right _ _ _ _ _ _ i j => rw [mul_add]; exact add_mem i j
      | smul_left c _ _ _ _ i => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c i
      | smul_right c _ _ _ _ i => rw [mul_smul_comm]; exact Submodule.smul_mem _ c i
    algebraMap_mem' c := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], rfl⟩) }
  have : IsSimpleModule R X.V := by
    rw [isSimpleModule_iff]
    refine ⟨fun N => ?_⟩
    have s : X.Stable (N.restrictScalars ℂ) := by
      intro l x hx
      have m : X.act l ∈ R := Submodule.subset_span ⟨[l], by simp⟩
      exact N.smul_mem ⟨_, m⟩ hx
    simpa using h _ s
  apply top_unique
  intro f _
  have : Module.Finite (End R X.V) X.V :=
    Module.Finite.of_restrictScalars_finite ℂ _ _
  let g : End (End R X.V) X.V := {
    __ := f.toAddMonoidHom
    toFun := f
    map_smul' := by
      intro a x
      let b := a.restrictScalars ℂ
      obtain ⟨c, hc⟩ := End.exists_eigenvalue b
      have s : X.Stable (End.eigenspace b c) := by
        intro l y hy
        rw [End.mem_eigenspace_iff] at hy ⊢
        have m : X.act l ∈ R := Submodule.subset_span ⟨[l], by simp⟩
        refine (a.map_smul (⟨_, m⟩ : R) y).trans ?_
        change X.act l (b y) = _
        rw [hy, map_smul]
      have he := (h _ s).resolve_left hc
      have ha y : b y = c • y := End.mem_eigenspace_iff.mp (by rw [he]; trivial)
      change f (b x) = b (f x)
      rw [ha, ha, map_smul] }
  obtain ⟨r, hr⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective g
  have : r.val = f := LinearMap.ext fun x => LinearMap.congr_fun hr x
  exact this ▸ r.property

lemma Simple.word_span (h : X.Simple) :
    Submodule.span ℂ (Set.range X.word) = ⊤ := by
  have := h.finite
  exact h.irreducible.word_span

lemma Simple.trace_nonzero (h : X.Simple) :
    ∃ w : List L, w ≠ [] ∧ X.trace w ≠ 0 := by
  have := h.finite
  by_contra! hz
  obtain ⟨l, hl⟩ := h.active
  have vanish (t) : LinearMap.trace ℂ X.V (X.act l * t) = 0 := by
    have ht : t ∈ Submodule.span ℂ (Set.range X.word) := by rw [h.word_span]; trivial
    induction ht using Submodule.span_induction with
    | mem _ ht =>
      obtain ⟨w, rfl⟩ := ht
      rw [← word_cons]
      exact hz _ (by simp)
    | zero => rw [mul_zero, map_zero]
    | add _ _ _ _ i j => rw [mul_add, map_add, i, j, add_zero]
    | smul _ _ _ i => rw [mul_smul_comm, map_smul, i, smul_zero]
  apply hl
  ext x
  apply (Module.evalEquiv ℂ X.V).injective
  ext f
  change f (X.act l x) = f 0
  have he : X.act l * f.smulRight x = f.smulRight (X.act l x) := by
    ext
    simp
  rw [map_zero, ← LinearMap.trace_smulRight, ← he]
  exact vanish _

end OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Current.Model
