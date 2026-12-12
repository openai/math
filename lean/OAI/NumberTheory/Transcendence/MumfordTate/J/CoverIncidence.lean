module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.CoverGenerate
public import OAI.NumberTheory.Transcendence.MumfordTate.J.CoverBasic
public import OAI.NumberTheory.Transcendence.Groups.Group.Incidence
import OAI.NumberTheory.Transcendence.Shared.SmoothNormal
import OAI.NumberTheory.Transcendence.Groups.Group.Image
import OAI.NumberTheory.Transcendence.Groups.Group.Descent
import OAI.NumberTheory.Transcendence.Groups.Group.Word
import OAI.NumberTheory.Transcendence.Groups.Tangent.Rank
import OAI.NumberTheory.Transcendence.Groups.Tangent.Scalar

/-!
# Convolution and incidence for maximal covers

The universal property gives lift saturation, even relative to a map seeing
the generating cocharacters only up to conjugation. We get an irreducible
self-incidence for some convolution power. This gives the `incidence`
part of `MaximalCoverTheory`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Groups Set Matrix

section pi

variable {ι X : Type} [Preaffine X]

lemma zIrreducible_power (ι : Type) [Fintype ι]
    (hx : ZIrreducible (univ : Set X)) : ZIrreducible (univ : Set (ι → X)) := by
  classical
  obtain ⟨x, _⟩ := hx.nonempty
  let partialProd (s : Finset ι) := {a : ι → X | ∀ i, i ∉ s → a i = x}
  suffices ∀ s, ZIrreducible (partialProd s) by
    simpa [partialProd] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have : partialProd ∅ = {fun _ => x} := by ext; simp [partialProd, funext_iff]
    rw [this]
    exact zIrreducible_singleton
  | @insert i s _ ih =>
    let f (p : X × (ι → X)) (j : ι) := if i = j then p.1 else p.2 j
    have rf : Regular f := by
      rw [regular_pi_iff]
      intro j
      by_cases h : i = j
      · simpa only [f, ite_eq_left h] using regular_fst
      · simp only [f, ite_eq_right h]
        exact (regular_apply j).comp regular_snd
    have eq : partialProd (insert i s) = f '' (univ ×ˢ partialProd s) := by
      refine Subset.antisymm ?_ ?_
      · intro a ha
        refine ⟨(a i, fun j => if i = j then x else a j), ⟨trivial, fun j hj => ?_⟩, ?_⟩
        · by_cases e : i = j
          · simp [e]
          · simp only [ite_eq_right e]; exact ha j (by simp [Ne.symm e, hj])
        · funext j
          by_cases e : i = j <;> simp [f, e]
      · rintro _ ⟨⟨b, a⟩, ⟨_, ha⟩, rfl⟩ j hj
        simp only [Finset.mem_insert, not_or] at hj
        simpa [f, Ne.symm hj.1] using ha j hj.2
    rw [eq]
    exact (hx.prod ih).image rf

variable [Group X] [RegularMul X] [Affine X]

lemma zdim_univ_power [Fintype ι] :
    zdim (univ : Set (ι → X)) = Fintype.card ι * zdim (univ : Set X) := by
  rw [← finrank_tangent_group (1 : ι → X), (ZTangent.piEquiv (1 : ι → X)).finrank_eq,
    Module.finrank_pi_fintype]
  simp [finrank_tangent_group]

lemma normal_group : IsIntegrallyClosed (coords X) := by
  have := smooth_group X
  exact Shared.isIntegrallyClosed_of_smooth ℂ _

end pi

/-! ## Products indexed by Fin -/

section seq

variable {N M : ℕ} {X Y Z : Type} [Monoid Y] [Monoid Z]

def seqProd (v : Fin N → Y) : Y := (List.ofFn v).prod

lemma seqProd_zero (v : Fin 0 → Y) : seqProd v = 1 := by simp [seqProd]

lemma seqProd_succ (v : Fin (N + 1) → Y) :
    seqProd v = v 0 * seqProd (fun i => v i.succ) := by rw [seqProd, List.ofFn_succ]; rfl

lemma map_seqProd (f : Y →* Z) (v : Fin N → Y) :
    f (seqProd v) = seqProd (fun i => f (v i)) := by rw [seqProd, seqProd, map_list_prod, List.map_ofFn]; rfl

lemma seqProd_add (v : Fin (N + M) → Y) :
    seqProd v = seqProd (fun i => v (Fin.castAdd M i)) *
      seqProd (fun i => v (Fin.natAdd N i)) := by rw [seqProd, List.ofFn_add, List.prod_append]; rfl

open scoped Pointwise

lemma seqProd_one : seqProd (fun _ : Fin N => (1 : Y)) = 1 := by
  induction N with
  | zero => exact seqProd_zero _
  | succ N ih => rw [seqProd_succ, ih, mul_one]

lemma seqProd_single (v : Fin N → Y) (i : Fin N) (h : ∀ j, j ≠ i → v j = 1) :
    seqProd v = v i := by
  induction N with
  | zero => exact i.elim0
  | succ N ih =>
    rw [seqProd_succ]
    cases i using Fin.cases with
    | zero =>
      have : (fun j : Fin N => v j.succ) = fun _ => 1 := funext fun j => h _ j.succ_ne_zero
      rw [this, seqProd_one, mul_one]
    | succ i =>
      rw [h 0 i.succ_ne_zero.symm, one_mul]
      exact ih _ i (fun j hj => h _ (by simpa))

lemma range_seqProd (f : Fin N → X → Y) :
    range (fun x : Fin N → X => seqProd (fun i => f i (x i))) =
      seqProd (fun i => range (f i)) := by
  induction N with
  | zero =>
    simp only [seqProd_zero]
    exact range_const
  | succ N ih =>
    rw [seqProd_succ, ← ih]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      simp only [seqProd_succ]
      exact Set.mul_mem_mul (mem_range_self _) ⟨(fun i => x i.succ), rfl⟩
    · rintro _ ⟨_, ⟨u, rfl⟩, _, ⟨x, rfl⟩, rfl⟩
      exact ⟨Fin.cons u x, by simp [seqProd_succ]⟩

lemma seqProd_const (y : Y) : seqProd (fun _ : Fin N => y) = y ^ N := by
  induction N with
  | zero => rw [seqProd_zero, pow_zero]
  | succ N ih => rw [seqProd_succ, ih, pow_succ']

lemma range_wordPow (f : X → Y) : range (wordPow f N) = (range f) ^ N :=
  (range_seqProd (fun _ : Fin N => f)).trans (seqProd_const _)

lemma map_wordPow (g : Y →* Z) (f : X → Y) (x : Fin N → X) :
    g (wordPow f N x) = wordPow (g ∘ f) N x := map_seqProd _ _

lemma wordPow_append (f : X → Y) (x : Fin N → X) (y : Fin M → X) :
    wordPow f (N + M) (Fin.append x y) = wordPow f N x * wordPow f M y := by
  change seqProd (fun i => f (Fin.append x y i)) = _
  rw [seqProd_add]
  simp only [Fin.append_left, Fin.append_right]
  rfl

variable [Preaffine X] [Preaffine Y] [RegularMul Y]

lemma regular_seqProd {f : Fin N → X → Y} (h : ∀ i, Regular (f i)) :
    Regular fun x => seqProd (fun i => f i x) := by
  induction N with
  | zero => simp only [seqProd_zero]; exact regular_const
  | succ N ih =>
    simp only [seqProd_succ]
    exact (h _).mul (ih (f := fun i => f i.succ) (fun _ => h _))

lemma regular_wordPow {f : X → Y} (h : Regular f) (N) : Regular (wordPow f N) :=
  regular_seqProd (f := fun i (x : Fin N → X) => f (x i)) fun i => h.comp (regular_apply i)

lemma regular_append : Regular (fun p : (Fin N → X) × (Fin M → X) => Fin.append p.1 p.2) := by
  rw [regular_pi_iff]
  intro i
  cases i using Fin.addCases with
  | left i =>
    simp only [Fin.append_left]
    exact (regular_apply i).comp regular_fst
  | right i =>
    simp only [Fin.append_right]
    exact (regular_apply i).comp regular_snd

end seq

/-! ## Incidence after convolution -/

variable {X Y : Type} [Preaffine X] [Group Y] [Preaffine Y] {f : X → Y} {o : X}

lemma liftSaturated_wordPow (ho : f o = 1) (hf : LiftSaturated f) {n} (hn : 0 < n) :
    LiftSaturated (wordPow f n) := by
  rintro Z _ _ _ _ _ hz p hp ps hk ⟨l, hl, he⟩
  apply hf hz p hp ps hk
  let i : Fin n := ⟨0, hn⟩
  let j (x : X) (t : Fin n) := if t = i then x else o
  have hr : Regular j := by
    rw [regular_pi_iff]; intro t
    by_cases h : t = i
    · simp only [j, ite_eq_left h]; exact regular_id
    · simp only [j, ite_eq_right h]; exact regular_const
  refine ⟨_, hl.comp hr, fun x => (he (j x)).trans ?_⟩
  refine (seqProd_single (fun t => f (j x t)) i (by intro t h; simp [j, h, ho])).trans ?_
  simp [j]

lemma exists_fiberSquare_wordPow [Affine X] [Group X] [RegularMul X]
    [RegularMul Y] [RegularInv Y] [Affine Y]
    (hx : ZIrreducible (univ : Set X)) (hf : Regular f)
    (ho : f o = 1) (hl : LiftSaturated f)
    (hs : ∃ n > 0, Function.Surjective (wordPow f n)) :
    ∃ n > 0, Function.Surjective (wordPow f n) ∧
      ∃ u, ZOpen u ∧ u.Nonempty ∧ ZIrreducible (fiberSquare (wordPow f n) u) := by
  let s := {n : ℕ | 0 < n ∧ Function.Surjective (wordPow f n)}
  let rank (n) := envelopeRank (regular_wordPow hf n).pull
  obtain ⟨_, ⟨n, ⟨hn, hs⟩, rfl⟩, hmin⟩ :=
    wellFounded_lt.has_min (rank '' s) (Set.Nonempty.image rank hs)
  refine ⟨n, hn, hs, ?_⟩
  have one : wordPow f n (fun _ => o) = 1 := (seqProd_const (f o)).trans (by rw [ho, one_pow])
  have h2 : n + n ∈ s := by
    refine ⟨by omega, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨Fin.append x (fun _ => o), by rw [wordPow_append, one, mul_one]⟩
  have (m : ℕ) : IsIntegrallyClosed (coords (Fin m → X)) := normal_group
  exact LiftSaturated.exists_irreducible_fiberSquare (liftSaturated_wordPow ho hl hn)
    (zIrreducible_power _ hx) (regular_wordPow hf n) one hs
    (zIrreducible_power _ hx) (regular_wordPow hf (n + n)) regular_append
    (wordPow_append _) (not_lt.mp (hmin _ ⟨_, h2, rfl⟩))

lemma finite_ker_comp {A B C : Type} [Group A] [Group B] [Group C]
    {q : B →* C} {p : A →* B} (hs : Function.Surjective p)
    (hq : (q.ker : Set B).Finite) (hp : (p.ker : Set A).Finite) :
    ((q.comp p).ker : Set A).Finite := by
  choose l hl using hs
  open scoped Pointwise in
    refine ((hq.image l).mul hp).subset fun x hx =>
      ⟨_, ⟨p x, hx, rfl⟩, (l (p x))⁻¹ * x, by simp [hl], mul_inv_cancel_left ..⟩

lemma extend_lift {A : Type} [Group A] {B : Subgroup A}
    [RegularMul Y] [RegularInv Y] [ZSeparated Y]
    (q : Y →* B) (hs : Function.Surjective q) (hk : (q.ker : Set Y).Finite)
    (a : ℂˣ →* A) {g} (hg : g ∈ B) (f : ℂˣ → Y)
    (hf : Regular f) (he : ∀ t, (q (f t)).val = g * a t * g⁻¹) :
    ∃ b : ℂˣ →* Y, Regular b ∧ ∀ t, (q (b t)).val = a t := by
  obtain ⟨u, hu⟩ := hs ⟨g, hg⟩
  let b (t) := u⁻¹ * (f 1)⁻¹ * f t * u
  have rb : Regular b := (regular_const.mul hf).mul regular_const
  have b1 : b 1 = 1 := by simp [b, mul_assoc]
  have eq (t) : (q (b t)).val = a t := by simp [b, hu, he, mul_assoc]
  have mul (s) : (fun t => b (s * t)) = fun t => b s * b t :=
    eq_of_same_lift q hk zIrreducible_univ_units.zConnected
      (rb.comp (regular_const.mul regular_id')) (regular_const.mul rb)
      (fun t => Subtype.ext (by simp [eq])) 1 (by simp [b1])
  exact ⟨{ toFun := b
           map_one' := b1
           map_mul' := fun s t => congrFun (mul s) t }, rb, eq⟩

variable {n : Type} [DecidableEq n] [Fintype n]
  {G : Model n} {μ : Cochar n qbar} {c : Cover G}

lemma Cover.IsMaximal.saturated (hc : c.IsMaximal μ) (f : X → c.H.group ℂ)
    (hlift : ∀ σ, ∃ g ∈ G.pts ℂ, ∃ r, Regular r ∧
      ∀ t, c.q (f (r t)).val = g * μ.gal σ t * g⁻¹) :
    LiftSaturated f := by
  rintro Z _ _ _ _ _ hz p hp ps pk ⟨l, hl, he⟩
  let h := hc.iso
  let q := h.hom.comp p
  have hq : Regular q := h.regular.comp hp
  have qs := h.surjective_hom.comp ps
  have qk := finite_ker_comp ps h.finite_ker pk
  have lift (σ) : ∃ b : ℂˣ →* Z, Regular b ∧ ∀ t, (q (b t)).val = μ.gal σ t := by
    obtain ⟨g, hg, r, hr, e⟩ := hlift σ
    apply extend_lift q qs qk _ (G.pts_subset hg) _ (hl.comp hr)
    intro t
    change c.q (p (l (r t))).val = _
    rw [he, e]
  obtain ⟨j, hj, je⟩ := (hc.universal hz q hq qs qk lift).exists
  have eq : j ∘ p = id :=
    eq_of_same_lift q qk hz (hj.comp hp) regular_id
      (fun z => Subtype.ext (je (p z))) 1 (by simp)
  exact Function.LeftInverse.injective (show Function.LeftInverse j p from congrFun eq)

lemma Cover.IsMaximal.incidence_source [Affine X] [Group X] [RegularMul X]
    (hc : c.IsMaximal μ) (hx : ZIrreducible (univ : Set X))
    (f : X → GL (Fin c.m) ℂ)
    (hf : Regular f) (ho : f o = 1)
    (hg : zSubgroupClosure (range f) = c.H.group ℂ)
    (hlift : ∀ σ, ∃ g ∈ G.pts ℂ, ∃ r, Regular r ∧
      ∀ t, c.q (f (r t)) = g * μ.gal σ t * g⁻¹) :
    ∃ N > 0, range (wordPow f N) = c.H.pts ℂ ∧
      ∃ u, ZOpen u ∧ u.Nonempty ∧ ZIrreducible (fiberSquare (wordPow f N) u) := by
  let H := c.H.group ℂ
  have : Affine H := hc.iso.source.closed.affine
  have hm (x) : f x ∈ c.H.group ℂ :=
    hg ▸ subset_zSubgroupClosure _ (mem_range_self x)
  let g (x : X) : H := ⟨f x, hm x⟩
  have he (N x) : (wordPow g N x).val = wordPow f N x := map_wordPow H.subtype g x
  have hs : ∃ n > 0, Function.Surjective (wordPow g n) := by
    let r := 2 * zdim (zSubgroupClosure (range f) : Set (GL (Fin c.m) ℂ))
    refine ⟨r + 1, Nat.succ_pos _, fun y => ?_⟩
    have hi : ZIrreducible (range f) := by simpa using hx.image hf
    have : y.val ∈ range (wordPow f (r+1)) := by
      rw [range_wordPow, hf.zConstructible_range.pow_eq_zSubgroupClosure hi ⟨_, ho⟩ (Nat.le_succ r), hg]
      exact y.property
    obtain ⟨x, hx⟩ := this
    exact ⟨x, Subtype.ext ((he ..).trans hx)⟩
  obtain ⟨N, hN, surj, u, hu, hne, hi⟩ := exists_fiberSquare_wordPow (f := g) hx (hf.codRestrict hm)
    (Subtype.ext ho) (hc.saturated g hlift) hs
  refine ⟨N, hN, ?_, u, hu, hne, ?_⟩
  · rw [← hc.iso.source.coe]
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      rw [← he]
      exact (wordPow g N x).property
    · intro hy
      obtain ⟨x, hx⟩ := surj ⟨y, hy⟩
      exact ⟨x, (he ..).symm.trans (congrArg Subtype.val hx)⟩
  · have : fiberSquare (wordPow f N) u = fiberSquare (wordPow g N) u := by
      ext
      simp only [fiberSquare, mem_inter_iff, mem_ofPred_eq]
      rw [← he, ← he, Subtype.val_inj]
    rw [this]
    exact hi

theorem incidence_maximal (hc : c.IsMaximal μ)
    {j b : Type} [Fintype j] [Fintype b]
    (f : (j → b → ℂˣ) → GL (Fin c.m) ℂ)
    (hf : Regular f) (h1 : f 1 = 1)
    (hg : zSubgroupClosure (Set.range f) = c.H.group ℂ)
    (hlift : ∀ σ, ∃ g ∈ G.pts ℂ, ∃ p, Regular p ∧ p 1 = 1 ∧
      ∀ t, c.q (f (p t)) = g * μ.gal σ t * g⁻¹) :
  ∃ N > 0, ∃ U, ZOpen U ∧ U.Nonempty ∧
    Set.range (wordPow f N) = c.H.pts ℂ ∧
    ZIrreducible (selfIncidence (wordPow f N) U) ∧
    zdim (selfIncidence (wordPow f N) U) + zdim (c.H.pts ℂ) =
      2 * N * Fintype.card j * Fintype.card b := by
  have hx := zIrreducible_power j (zIrreducible_power b zIrreducible_univ_units)
  obtain ⟨N, hN, hs, u, hu, he, hi⟩ := hc.incidence_source hx f hf h1 hg fun σ => by
    obtain ⟨g, hg', p, hp, _, e⟩ := hlift σ
    exact ⟨g, hg', p, hp, e⟩
  refine ⟨N, hN, u, hu, he, hs, ?_⟩
  have : selfIncidence (wordPow f N) u = fiberSquare (wordPow f N) u := by
    ext; simp [selfIncidence, fiberSquare]; tauto
  rw [this]
  refine ⟨hi, ?_⟩
  rw [← hs, (regular_wordPow hf N).zdim_fiberSquare (zIrreducible_power (Fin N) hx) hu hi]
  simp [zdim_univ_power, zdim_univ_units, mul_assoc]

/-! ## Geometric covers -/

/-- An affine connected cover lifting all conjugates. -/
structure GeoCover (G : Model n) (μ : Cochar n qbar) where
  X : Type
  [group : Group X]
  [preaffine : Preaffine X]
  [mul_reg : RegularMul X]
  [inv_reg : RegularInv X]
  [affine : Affine X]
  connected : ZConnected (univ : Set X)
  q : X →* G.group ℂ
  regular : Regular q
  surj : Function.Surjective q
  finite : (q.ker : Set X).Finite
  lift (σ) : ∃ f : ℂˣ →* X, Regular f ∧ ∀ t, (q (f t)).val = μ.gal σ t

namespace GeoCover

attribute [instance] group preaffine mul_reg inv_reg affine

def Universal (A : GeoCover G μ) : Prop :=
  ∀ B : GeoCover G μ, ∃ f : A.X →* B.X, Regular f ∧ ∀ x, B.q (f x) = A.q x

def degree (A : GeoCover G μ) : ℕ := Nat.card A.q.ker

variable {A B : GeoCover G μ}

lemma Universal.unique (h : A.Universal) (B : GeoCover G μ) :
    ∃! f : A.X →* B.X, Regular f ∧ ∀ x, B.q (f x) = A.q x := by
  refine existsUnique_of_exists_of_unique (h B) ?_
  rintro a b ⟨ra, ea⟩ ⟨rb, eb⟩
  exact DFunLike.coe_injective (eq_of_same_lift _ B.finite A.connected ra rb
    (fun x => (ea x).trans (eb x).symm) 1 (by simp))

lemma universal_of
    (h : ∀ (T : GeoCover G μ) (p : T.X →* A.X), Regular p → Function.Surjective p →
      (∀ t, A.q (p t) = T.q t) → Function.Injective p) : A.Universal := by
  intro B
  let fst := MonoidHom.fst A.X B.X
  let snd := MonoidHom.snd A.X B.X
  let H := (A.q.comp fst).eqLocus (B.q.comp snd)
  have hc : ZClosed (H : Set (A.X × B.X)) :=
    (A.regular.comp regular_fst).zClosed_eq (B.regular.comp regular_snd)
  let K := zIdentityComponent H
  have : Affine K := hc.zIdentityComponent.affine
  let p := fst.comp K.subtype
  let r := snd.comp K.subtype
  have rp : Regular p := regular_subtype_val.fst
  have rr : Regular r := regular_subtype_val.snd
  have eq (u : K) : A.q (p u) = B.q (r u) := zIdentityComponent_le H u.property
  have hs : H.map fst = ⊤ := by
    refine top_unique fun x _ => ?_
    obtain ⟨y, hy⟩ := B.surj (A.q x)
    exact ⟨(x, y), hy.symm, rfl⟩
  have ps : Function.Surjective p := by
    have this : K.map fst = ⊤ := by
      have h : ZConnected ((⊤ : Subgroup A.X) : Set A.X) := A.connected
      rw [show K = zIdentityComponent H from rfl, (show Regular fst from regular_fst).map_zIdentityComponent hc,
        hs, h.zIdentityComponent_eq]
    intro x
    obtain ⟨u, hu, hx⟩ : x ∈ K.map fst := this.symm ▸ Subgroup.mem_top _
    exact ⟨⟨u, hu⟩, hx⟩
  let q := A.q.comp p
  have fk : (q.ker : Set K).Finite := by
    refine (A.finite.prod B.finite).of_injOn ?_ Subtype.val_injective.injOn
    intro u hu
    exact ⟨hu, (eq u).symm.trans hu⟩
  have lifts (σ) : ∃ f : ℂˣ →* K, Regular f ∧ ∀ t, (q (f t)).val = μ.gal σ t := by
    obtain ⟨a, ra, ea⟩ := A.lift σ
    obtain ⟨b, rb, eb⟩ := B.lift σ
    let d := a.prod b
    have rd : Regular d := ra.prodMk rb
    have hc := zIrreducible_univ_units.zConnected.image rd
    have hm : d '' univ ⊆ H := by
      rintro _ ⟨t, _, rfl⟩
      exact Subtype.ext ((ea t).trans (eb t).symm)
    have hk := hc.subset_zIdentityComponent hm ⟨1, trivial, map_one d⟩
    exact ⟨d.codRestrict K (fun t => hk ⟨t, trivial, rfl⟩), rd.codRestrict _, ea⟩
  let T : GeoCover G μ :=
    ⟨K, (zConnected_zIdentityComponent H).univ_subgroup, q,
      A.regular.comp rp, A.surj.comp ps, fk, lifts⟩
  have pi := h T p rp ps (fun _ => rfl)
  obtain ⟨f, rf, ef⟩ := rp.exists_factor ps rr
    (by rw [p.ker_eq_bot pi]; exact bot_le)
  refine ⟨f, rf, fun x => ?_⟩
  obtain ⟨u, rfl⟩ := ps x
  rw [eq, ← ef]; rfl

lemma universal_of_degree (h : ∀ B : GeoCover G μ, B.degree ≤ A.degree) :
    A.Universal := by
  apply universal_of
  intro T p _ ps e
  let r (x : T.q.ker) : A.q.ker := ⟨p x.val, (e x.val).trans x.property⟩
  have rs : Function.Surjective r := by
    rintro ⟨x, hx⟩
    obtain ⟨u, rfl⟩ := ps x
    exact ⟨⟨u, (e u).symm.trans hx⟩, rfl⟩
  have : _root_.Finite T.q.ker := T.finite.to_subtype
  have ri := (rs.bijective_of_nat_card_le (h T)).injective
  rw [injective_iff_map_eq_one]
  intro t ht
  have hk : t ∈ T.q.ker := (e t).symm.trans (ht.symm ▸ map_one A.q)
  have : (⟨t, hk⟩ : T.q.ker) = 1 := ri (Subtype.ext (ht.trans (map_one p).symm))
  exact congrArg Subtype.val this

/-- Maps known to lift to all covers (e.g. words in the conjugates). -/
def LiftsAll (G : Model n) (μ : Cochar n qbar)
    {D : Type} [Preaffine D] (v : D → GL n ℂ) : Prop :=
  ∀ T : GeoCover G μ, ∃ l : D → T.X, Regular l ∧ ∀ x, (T.q (l x)).val = v x

variable {D : Type} [Preaffine D]

lemma universal_of_sat (d : D) (hd : ZConnected (univ : Set D)) (l : D → A.X)
    (hl : Regular l) (ha : LiftsAll G μ (fun x => (A.q (l x)).val))
    (hsat : LiftSaturated l) :
    A.Universal := by
  apply universal_of
  intro T p hp ps e
  have pk : (p.ker : Set T.X).Finite :=
    T.finite.subset fun x hx =>
      (e x).symm.trans ((congrArg A.q hx).trans (map_one _))
  apply hsat T.connected p hp ps pk
  obtain ⟨r, hr, er⟩ := ha T
  have ee (x) : A.q (p (r x)) = A.q (l x) := (e _).trans (Subtype.ext (er x))
  obtain ⟨u, hu⟩ := ps ((p (r d))⁻¹ * l d)
  have reg : Regular (fun x => r x * u) := hr.mul regular_const
  have eq : (fun x => p (r x * u)) = l :=
    eq_of_same_lift _ A.finite hd (hp.comp reg) hl (by intro x; simp [hu, ee]) d (by simp [hu])
  exact ⟨_, reg, congrFun eq⟩

lemma exists_universal_of_liftsAll [Affine D] {v : D → GL n ℂ}
    (ha : LiftsAll G μ v) (hs : range v = G.group ℂ)
    (hne : Nonempty (GeoCover G μ)) : ∃ A : GeoCover G μ, A.Universal := by
  let f (d : D) : G.group ℂ := ⟨v d, hs.subset (mem_range_self d)⟩
  have fs : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := hs.symm.subset y.property
    exact ⟨x, Subtype.ext hx⟩
  let degrees := range (degree (G := G) (μ := μ))
  have hb : BddAbove degrees := by
    refine ⟨Nat.card (zComponents (fiberSquare f univ)), ?_⟩
    rintro _ ⟨T, rfl⟩
    obtain ⟨l, hl, e⟩ := ha T
    exact card_ker_le_fiberSquare fs T.connected _ T.finite hl
      (fun d => Subtype.ext (e d)) zConstructible_univ zClosure_univ
  obtain ⟨A, hA⟩ := Nat.sSup_mem (s := degrees) (range_nonempty _) hb
  exact ⟨A, universal_of_degree (fun B => (le_csSup hb (mem_range_self B)).trans hA.ge)⟩

lemma LiftsAll.wordPow {v : D → GL n ℂ} (ha : LiftsAll G μ v) (N) :
    LiftsAll G μ (wordPow v N) := by
  intro T
  obtain ⟨l, hl, e⟩ := ha T
  let q := (G.group ℂ).subtype.comp T.q
  have : q ∘ l = v := funext e
  subst v
  exact ⟨_, regular_wordPow hl N, map_wordPow q l⟩

lemma LiftsAll.seqProd {N} {v : Fin N → D → GL n ℂ} (ha : ∀ i, LiftsAll G μ (v i)) :
    LiftsAll G μ (fun d : Fin N → D => seqProd (fun i => v i (d i))) := by
  intro T
  choose l hl e using fun i => ha i T
  let q := (G.group ℂ).subtype.comp T.q
  refine ⟨_, regular_seqProd (fun i => (hl i).comp (regular_apply i)), fun d => ?_⟩
  exact (map_seqProd q (fun i => l i (d i))).trans (congrArg _ (funext fun i => e i _))

lemma liftsAll_conjugate (u : ℂˣ →* GL n ℂ)
    (σ) (a : GL n ℂ) (ha : a ∈ G.group ℂ)
    (e : ∀ t, u t = a * μ.gal σ t * a⁻¹) :
    LiftsAll G μ u := by
  intro T
  obtain ⟨f, hf, he⟩ := lift_conjugate T.q T.surj ha e (T.lift σ)
  exact ⟨f, hf, he⟩

lemma liftsAll_label (i : WordLabel G) : LiftsAll G μ (i.hom μ) :=
  liftsAll_conjugate _ _ _
    (G.pts_subset (G.map_mem _ i.2.property))
    (DFunLike.congr_fun (i.hom_eq μ))

end GeoCover

variable {N : ℕ}

/-- A word in cocharacters over the algebraic numbers. -/
def algWord (v : Fin N → Cochar n qbar) (x : Fin N → ℂˣ) : GL n ℂ :=
  seqProd fun i => ((v i).base ℂ).hom (x i)

lemma algWord_one (v : Fin N → Cochar n qbar) : algWord v 1 = 1 := by
  simp [algWord, seqProd_one]

lemma regular_algWord (v : Fin N → Cochar n qbar) : Regular (algWord v) :=
  regular_seqProd (f := fun i (x : Fin N → ℂˣ) => ((v i).base ℂ).hom (x i))
    fun i => Cochar.regular ((v i).base ℂ) |>.comp (regular_apply i)

lemma algWord_single (v : Fin N → Cochar n qbar) (i : Fin N) (t : ℂˣ) :
    algWord v (fun j => if j = i then t else 1) = ((v i).base ℂ).hom t := by
  rw [algWord, seqProd_single _ i (by intro j h; simp [h])]
  simp

open scoped Pointwise in
lemma Generating.exists_algWord (h : Generating G μ) (l : List (WordLabel G)) :
    ∃ N, ∃ v : Fin N → WordLabel G,
      range (algWord (fun i => (v i).cochar μ)) = G.pts ℂ ∧ ∀ a ∈ l, a ∈ range v := by
  let s (i : WordLabel G) := range (i.hom μ)
  have hr (i : WordLabel G) : Regular (i.hom μ) := Cochar.regular _
  have h1 (i) : 1 ∈ s i := ⟨1, map_one _⟩
  have hi (i) : ZIrreducible (s i) := by
    simpa [s] using zIrreducible_univ_units.image (hr i)
  have hg : zSubgroupClosure (⋃ i, s i) = G.group ℂ :=
    (h.generate_alg.trans (closure_cochar_eq _ hr)).symm
  obtain ⟨k, hk, _⟩ := exists_list_prod_eq_zSubgroupClosure h1 hi
    (fun i => (hr i).zConstructible_range)
  let r := k ++ l
  have eq : (r.map s).prod = zSubgroupClosure (⋃ i, s i) := by
    refine Subset.antisymm (list_prod_subset_zSubgroupClosure s r) ?_
    rw [show r = k ++ l from rfl, List.map_append, List.prod_append, hk]
    exact fun x hx => ⟨x, hx, 1, one_mem_list_prod h1 l, mul_one _⟩
  refine ⟨_, r.get, ?_, fun a ha => List.mem_iff_get.mp (List.mem_append_right _ ha)⟩
  refine (range_seqProd (fun i => (r.get i).hom μ)).trans ?_
  change (List.ofFn (s ∘ r.get)).prod = _
  rw [← List.map_ofFn, List.ofFn_get, eq, hg, h.isGroup.coe]

lemma Generating.exists_universal (h : Generating G μ) :
    ∃ A : GeoCover G μ, A.Universal := by
  obtain ⟨N, v, eq, _⟩ := h.exists_algWord []
  rw [← h.isGroup.coe] at eq
  refine GeoCover.exists_universal_of_liftsAll ?_ eq ?_
  · exact GeoCover.LiftsAll.seqProd (v := fun i => (v i).hom μ)
      (fun i => GeoCover.liftsAll_label (v i))
  · have : Affine (G.group ℂ) := h.isGroup.closed.affine
    refine ⟨⟨G.group ℂ, h.toGood.zConnected_group.univ_subgroup, MonoidHom.id _, regular_id,
      fun x => ⟨x, rfl⟩, ?_, fun σ => ?_⟩⟩
    · exact (finite_singleton 1).subset fun _ hx => hx
    · exact ⟨(μ.gal σ).codRestrict _ (fun t => G.pts_subset (h.gal_mem σ t)),
        (Cochar.regular_gal μ σ).codRestrict _, fun _ => rfl⟩

end OAI.NumberTheory.Transcendence.MumfordTate.J
