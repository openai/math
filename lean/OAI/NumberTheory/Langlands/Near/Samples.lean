module

public import OAI.NumberTheory.Langlands.Near.Deck

/-!
# Samples

Formally we don't require that H be profinite
for the definition (but we soon assume compactness).

Also provide basic construction by extending scalars using traces.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

variable {X K : Type} [NormedField K]

/-- Scalar functions over a base set. In our main example, analytic
functions on a disc. -/
abbrev Scalars (X K : Type) [NormedField K] := Subalgebra K (Row X K)

/-- A system of samples with deck group H, modeling a pro-cover. -/
structure Samples (R : Scalars X K) (H : Type) [Group H] [TopologicalSpace H] where
  A : Subalgebra K (Column X H K)
  /-- Deck-stable. -/
  move (h : H) {f} : f ∈ A → deck h f ∈ A
  /-- Each function factors through some finite level. -/
  smooth {f} : f ∈ A → ∃ U, Level U f
  /-- Separates points in fibers. -/
  sep (x : X) {h k : H} : h ≠ k → ∃ f ∈ A, f (x,h) ≠ f (x,k)
  /-- Invariant samples are scalars. -/
  scalar {f} : base f ∈ A → f ∈ R
  /-- Scalars are samples. -/
  lift {f} : f ∈ R → base f ∈ A

lemma div_nat_mem {M : Type} [CommRing M] [Algebra K M] [CharZero K] (A : Subalgebra K M)
    {n : ℕ} (hn : n ≠ 0) {x : M} (h : n • x ∈ A) : x ∈ A := by
  have : (n : K) • x ∈ A := by simpa [Algebra.smul_def] using h
  have hn' : (n : K) ≠ 0 := by exact_mod_cast hn
  exact (inv_smul_smul₀ hn' x) ▸ A.smul_mem this (n : K)⁻¹

variable {R : Scalars X K} {H : Type} [Group H] [TopologicalSpace H]

namespace Samples

variable (S : Samples R H)

lemma trace [Fintype H] {f} (hf : f ∈ S.A) : sumAt id f ∈ R := by
  apply S.scalar
  rw [base_sum]
  exact S.A.sum_mem fun h _ => S.move h hf

lemma trace_rep [IsTopologicalGroup H] [CompactSpace H] {U : Levels H}
    {f} (hf : f ∈ S.A) (hu : Level U f) : sumAt (rep U) f ∈ R := by
  apply S.scalar
  rw [hu.base_rep]
  exact S.A.sum_mem fun _ _ => S.move _ hf

/-! ### Generation from a subring -/

section

variable (R) (T : Subring (Column X H K))

/-- Adjoin scalars to T: elements are finite sums. -/
inductive Mix : Column X H K → Prop
  | atom {a f} : a ∈ R → f ∈ T → Mix (base a * f)
  | add {f g} : Mix f → Mix g → Mix (f + g)

namespace Mix

omit [Group H] [TopologicalSpace H]

lemma base_mix {a} (ha : a ∈ R) : Mix R T (base a) := by
  simpa using atom ha T.one_mem

lemma of_raw {f} (hf : f ∈ T) : Mix R T f := by
  simpa using atom R.one_mem hf

variable {R T}

lemma mul {f g} (h : Mix R T f) (k : Mix R T g) : Mix R T (f*g) := by
  induction h with
  | atom ha hf =>
    induction k with
    | atom hb hg =>
      rw [mul_mul_mul_comm, ← map_mul]
      exact atom (R.mul_mem ha hb) (T.mul_mem hf hg)
    | add _ _ i j => rw [mul_add]; exact add i j
  | add _ _ i j => rw [add_mul]; exact add i j

end Mix

def mixAlg : Subalgebra K (Column X H K) where
  carrier := {f | Mix R T f}
  add_mem' := Mix.add
  mul_mem' := Mix.mul
  algebraMap_mem' k := Mix.base_mix R T (R.algebraMap_mem k)

/-- Generate samples from a subring T. The key check is that any scalar in the
generated algebra already belongs to R. This follows by taking trace at a common
level for all summands. -/
def generate [IsTopologicalGroup H] [CompactSpace H] [CharZero K]
    (move : ∀ (h : H) {f}, f ∈ T → deck h f ∈ T)
    (smooth : ∀ {f}, f ∈ T → ∃ U, Level U f)
    (sep : ∀ (x : X) {h k : H}, h ≠ k → ∃ f ∈ T, f (x,h) ≠ f (x,k))
    (scalar : ∀ {f}, base f ∈ T → f ∈ R) :
    Samples R H where
  A := mixAlg R T
  move h {f} hf := by
    change Mix R T _ at hf ⊢
    induction hf with
    | atom ha hf => rw [map_mul, deck_base]; exact .atom ha (move h hf)
    | add _ _ i j => rw [map_add]; exact .add i j
  smooth {f} hf := by
    change Mix R T f at hf
    induction hf with
    | atom ha hf =>
      obtain ⟨U,h⟩ := smooth hf
      exact ⟨U, (level_base _ _).mul h⟩
    | add _ _ i j =>
      obtain ⟨U,h⟩ := i
      obtain ⟨V,k⟩ := j
      exact ⟨U ⊓ V, (h.mono inf_le_left).add (k.mono inf_le_right)⟩
  sep x {h k} hne := by
    obtain ⟨f,hf,e⟩ := sep x hne
    exact ⟨f,Mix.of_raw _ _ hf,e⟩
  lift := Mix.base_mix _ _
  scalar {f} hf := by
    have step {g} (hg : Mix R T g) :
        ∃ U, ∀ W, W ≤ U → sumAt (rep W) g ∈ R := by
      induction hg with
      | atom ha hg =>
        obtain ⟨U,h⟩ := smooth hg
        refine ⟨U, fun W w => ?_⟩
        rw [sumAt_mul]
        apply R.mul_mem ha
        apply scalar
        rw [(h.mono w).base_rep]
        exact T.sum_mem fun _ _ => move _ hg
      | add _ _ i j =>
        obtain ⟨U,h⟩ := i
        obtain ⟨V,k⟩ := j
        refine ⟨U ⊓ V, fun W w => ?_⟩
        rw [map_add]
        exact R.add_mem (h W (le_inf_iff.mp w).1) (k W (le_inf_iff.mp w).2)
    obtain ⟨U,h⟩ := step hf
    specialize h U le_rfl
    rw [sumAt_base] at h
    exact div_nat_mem R Fintype.card_ne_zero h

end

/-! ### Base change -/

section

variable {Y : Type} (q : Y → X) {R' : Scalars Y K}
    (hq : ∀ ⦃a⦄, a ∈ R → Row.pull q a ∈ R')
    [IsTopologicalGroup H] [CompactSpace H] [CharZero K]

/-- Pullback of samples along any map preserving scalars. -/
def pull (hq : ∀ ⦃a⦄, a ∈ R → Row.pull q a ∈ R') : Samples R' H :=
  generate _ (S.A.map (changeBase q)).toSubring
    (by
      rintro h _ ⟨f,hf,rfl⟩
      exact ⟨_, S.move h hf, rfl⟩)
    (by
      rintro _ ⟨f,hf,rfl⟩
      obtain ⟨U,h⟩ := S.smooth hf
      exact ⟨U,h.change q⟩)
    (by
      intro y h k ne
      obtain ⟨f,hf,e⟩ := S.sep (q y) ne
      exact ⟨_,⟨_,hf,rfl⟩,e⟩)
    (by
      rintro a ⟨f,hf,e⟩
      obtain ⟨U,h⟩ := S.smooth hf
      change changeBase q f = base a at e
      have t := hq (S.trace_rep hf h)
      rw [← sumAt_change, e, sumAt_base] at t
      exact div_nat_mem R' Fintype.card_ne_zero t)

lemma mem_pull {f} (hf : f ∈ S.A) : changeBase q f ∈ (S.pull q hq).A :=
  Mix.of_raw _ _ ⟨_,hf,rfl⟩

lemma pull_induction {P : Column Y H K → Prop} {f} (hf : f ∈ (S.pull q hq).A)
    (pull : ∀ g, g ∈ S.A → P (changeBase q g))
    (base_case : ∀ a, a ∈ R' → P (base a))
    (mul : ∀ g h, P g → P h → P (g*h))
    (add : ∀ g h, P g → P h → P (g+h)) :
    P f := by
  change Mix R' (S.A.map (changeBase q)).toSubring f at hf
  induction hf with
  | atom ha hf =>
    obtain ⟨f,hf,rfl⟩ := hf
    exact mul _ _ (base_case _ ha) (pull _ hf)
  | add _ _ i j => exact add _ _ i j

end

/-! ### Separation and finite quotients -/

variable [IsTopologicalGroup H]

/-- Compactness utility to impose simultaneous vanishing on a fiber. -/
lemma cut (P : Column X H K → Prop) (x : X) {D : Set H} (hD : IsCompact D)
    (one : P 1)
    (mul : ∀ f g, P f → P g → P (f*g))
    (step : ∀ h ∈ D, ∃ f ∈ S.A, P f ∧ f (x,h) = 0) :
    ∃ f ∈ S.A, P f ∧ ∀ h ∈ D, f (x,h) = 0 := by
  apply hD.induction_on (p := fun D => ∃ f ∈ S.A, P f ∧ ∀ h ∈ D, f (x,h) = 0)
  · exact ⟨1, S.A.one_mem, one, by simp⟩
  · rintro _ _ sub ⟨f,hf,p,z⟩
    exact ⟨f,hf,p,fun _ h => z _ (sub h)⟩
  · rintro _ _ ⟨f,hf,p,z⟩ ⟨g,hg,q,w⟩
    refine ⟨_, S.A.mul_mem hf hg, mul _ _ p q, ?_⟩
    rintro h (l|r)
    · simp [z _ l]
    · simp [w _ r]
  · intro h hh
    obtain ⟨f,hf,p,z⟩ := step h hh
    obtain ⟨_,u⟩ := S.smooth hf
    exact ⟨_, mem_nhdsWithin_of_mem_nhds ((u.open_fiber x {0}).mem_nhds z), f,hf,p, fun _ a => a⟩

lemma isolate (x : X) {D : Set H} (hD : IsCompact D) (h : H) (ho : h ∉ D) :
    ∃ f ∈ S.A, f (x,h) = 1 ∧ ∀ k ∈ D, f (x,k) = 0 := by
  apply S.cut (fun f => f (x,h) = 1) x hD rfl (fun _ _ e e' => by simp [e,e'])
  intro k hk
  obtain ⟨f,hf,e⟩ := S.sep x (show h ≠ k from fun e => ho (e ▸ hk))
  refine ⟨_, S.A.smul_mem (S.A.sub_mem hf (S.A.algebraMap_mem (f (x,k))))
    (f (x,h) - f (x,k))⁻¹, ?_, ?_⟩
  · simp [sub_ne_zero.mpr e]
  · simp

lemma indicator [Finite H] (x : X) (h : H) :
    ∃ f ∈ S.A, f (x,h) = 1 ∧ ∀ k ≠ h, f (x,k) = 0 :=
  S.isolate x (D := {k | k ≠ h}) (Set.toFinite _).isCompact h (fun e => e rfl)

variable [CompactSpace H]
variable {L : Type} [Group L] [TopologicalSpace L] [DiscreteTopology L]

open Function

/-- Can separate downstairs: impose vanishing on an entire coset,
then use product over the kernel (at finite level) on 1 minus the function. -/
lemma sep_quotient (r : H →* L) (rc : Continuous r) (rs : Surjective r)
    (x : X) {a b : L} (hne : a ≠ b) :
    ∃ g, infl r g ∈ S.A ∧ g (x,a) ≠ g (x,b) := by
  classical
  obtain ⟨h,rfl⟩ := rs a
  obtain ⟨k,rfl⟩ := rs b
  let D := {t | r t = r k}
  have hc : IsCompact D := (isClosed_eq rc continuous_const).isCompact
  obtain ⟨f,hf,e,z⟩ := S.isolate x hc h hne
  obtain ⟨U,u⟩ := S.smooth hf

  let V := r.ker.map (code U)
  let a (c : V) := 1 - deck (rep U c) f
  let F := ∏ c : V, a c
  have hF : F ∈ S.A := S.A.prod_mem fun _ _ => S.A.sub_mem S.A.one_mem (S.move _ hf)
  have inv (l : H) (hl : r l = 1) : deck l F = F := by
    let v : V := ⟨code U l, Subgroup.mem_map.mpr ⟨l, hl, rfl⟩⟩
    dsimp only [F]
    rw [map_prod]
    refine Eq.trans ?_ (Equiv.prod_comp (Equiv.mulLeft v) a)
    refine Finset.prod_congr rfl fun c _ => ?_
    change deck l (1 - _) = 1 - deck (rep U (v*c : V)) f
    rw [map_sub,map_one,← deck_mul]
    exact congrArg (1 - ·) (u.shift (by simp [v]))

  obtain ⟨g,hg⟩ := down_infl rs inv
  refine ⟨g, hg.symm ▸ hF, ?_⟩
  change infl r g (x,h) ≠ infl r g (x,k)
  rw [hg]
  have e₀ : F (x,h) = 0 := by
    simp only [F, Row.prod_apply, a]
    apply Finset.prod_eq_zero (Finset.mem_univ 1)
    rw [u.shift (k := 1) (by simp)]
    simp [e]
  have e₁ : F (x,k) = 1 := by
    simp only [F, Row.prod_apply, a]
    refine Finset.prod_eq_one fun c _ => ?_
    obtain ⟨l,hl,el⟩ := Subgroup.mem_map.mp c.property
    change r l = 1 at hl
    rw [u.shift (k := l) (by simp [el])]
    simp [z (k*l) (show r (k*l) = r k by simp [hl])]
  rw [e₀,e₁]
  exact zero_ne_one

/-- Pass to a finite quotient of the deck group. -/
def quotient (r : H →* L) (rc : Continuous r) (rs : Surjective r) :
    Samples R L where
  A := S.A.comap (infl r)
  move h {f} hf := by
    obtain ⟨h,rfl⟩ := rs h
    change infl r _ ∈ S.A
    rw [← deck_infl]
    exact S.move h hf
  smooth {f} _ := by
    let U : Levels L := ⟨⟨⊥, isOpen_discrete _⟩, Subgroup.normal_bot⟩
    refine ⟨U, fun h (hh : h ∈ (⊥ : Subgroup L)) => ?_⟩
    rw [Subgroup.mem_bot.mp hh, deck_one]
  sep _ := S.sep_quotient r rc rs _
  scalar hf := S.scalar hf
  lift hf := S.lift hf

def atLevel (U : Levels H) : Samples R (Cell U) :=
  S.quotient (code U) (continuous_code U) (code_surj U)

lemma atLevel_iff (U : Levels H) {f} :
    f ∈ (S.atLevel U).A ↔ infl (code U) f ∈ S.A := Iff.rfl

end Samples
