module

public import OAI.NumberTheory.Transcendence.Geo.SA.EffArithmetic
public import OAI.NumberTheory.Transcendence.Eff.Nonuniform
public import OAI.NumberTheory.Transcendence.Eff.Nested
public import OAI.NumberTheory.Transcendence.Eff.MoreTools
import OAI.NumberTheory.Transcendence.Geo.SA.Quantifier

/-! # Effective semialgebraic spaces

* `saData X`: present a semialgebraic object by identification with a
  semialgebraic set. `spaceData X`: similarly as a space (homeomorphism).
  See `EffDefs` and binder macros in `EffMapDefs`.
* Effective constructions on such presentations, e.g., products,
  semialgebraic subsets.
* Crucially, on presented spaces the solvability of the `esa` task
  **is exactly** semialgebraicity over real algebraic numbers
  (`can_esa_iff`). The tactic `esa_sa` deduces this qualitative
  semialgebraicity via algorithms.
* For automation `esa_eff` see `EffBasic`.

At this level we use just the `ESABase` node for the primitive closure
operations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective
open Geo Topology

variable {X Y : Type} [SACoord X] [codeX : SACode X] [SACoord Y] [SACode Y]

namespace SAChart

omit [SACode X] in
lemma object (c : SAChart X) : SAObject ∅ X :=
  ⟨c.n, c.carrier, c.equiv, c.sa_mem, c.sa, c.sa_symm⟩

omit [SACode X] in
lemma space [TopologicalSpace X] (c : SAChart X)
    (h : Continuous c.equiv ∧ Continuous c.equiv.symm) : SASpace ∅ X :=
  ⟨c.n, c.carrier, ⟨c.equiv, h.1, h.2⟩, c.sa_mem, c.sa, c.sa_symm⟩

omit [SACode X] in
lemma embedding [TopologicalSpace X] (c : SAChart X)
    (h : Continuous c.equiv ∧ Continuous c.equiv.symm) :
    IsEmbedding (fun x => (c.equiv x).val) :=
  IsEmbedding.subtypeVal.comp
    (show X ≃ₜ c.carrier from ⟨c.equiv,h.1,h.2⟩).isEmbedding

attribute [sadef comp] sa_mem sa sa_symm

@[effect] theorem can_mk :
    Can (ECODE X, ALL [SACoord X], INPUT n,
      ALL (s : Set (Fin n → ℝ)) (e : X ≃ s) (hs : SA ∅ (fun x => x ∈ s))
        (he : SA ∅ e) (he' : SA ∅ e.symm),
      esa (fun x => x ∈ s) ⟶ₑ esa e ⟶ₑ esa e.symm ⟶ₑ
        getE (mk n s e hs he he')) := by
  eff_intro' X n s e hs he he'
  eff_rep
  dsimp
  eff

@[effect] theorem fields :
    Can (ECODE X, ALL [SACoord X], INPUT c : SAChart X,
      getE c.n ∧ₑ esa (fun x => x ∈ c.carrier) ∧ₑ esa c.equiv ∧ₑ esa c.equiv.symm) := by
  eff_intro' X c
  eff_change getE c
  eff

@[effect] theorem equiv_app [ESABase] :
    Can (ECODE D X, ALL [SACoord X], INPUT c : SAChart X,
      SAINPUT f : D → X, esa (fun d => c.equiv (f d))) := by
  eff_intro' D X c f
  eff_change esa (c.equiv ∘ f)
  esa_eff

end SAChart

lemma Can.saObject (h : Can (saData X)) : SAObject ∅ X :=
  (can_eSome_iff.mp h).elim fun c _ => c.object

lemma Can.saSpace [TopologicalSpace X] (h : Can (spaceData X)) : SASpace ∅ X :=
  (can_eFind_iff.mp h).elim fun c hc => c.space hc.1

@[effect 750] theorem spaceData.saData :
    Can (ESPACE X, saData X) := by
  eff_intro' X +h
  eff_obtain c _ := h
  eff_use c
  eff

lemma DNF.sa {V : Type} (d : DNF V) {k : Set ℝ} :
    SA k d.eval := by
  classical
  have h : SA k (fun x => ∃ l ∈ d.toFinset, ∀ i ∈ l.toFinset,
      i.2 = true ↔ 0 < MvPolynomial.eval₂ (Int.castRingHom ℝ) x i.1) :=
    SA.exists_mem_finset fun _ _ => SA.forall_mem_finset fun _ _ =>
      SA.iff SA.prop_const (SA.lt SA.zero (SA.mv_eval₂ _ SA.self fun _ => SA.intCast _))
  simp only [List.mem_toFinset] at h
  exact h

variable [ESABase]

@[effect 800] theorem saData.eq :
    Can (ESA X, saEq X) := by
  eff_intro' X +h
  eff_obtain c := h
  eff_apply saEq.of_injective _ _ c.equiv c.equiv.injective
  · esa_eff
  · esa_eff

@[effect 800] theorem saData.quant :
    Can (ESA X, saQuant X) := by
  eff_intro' X +h
  eff_obtain c := h
  eff_apply saQuant.of_surjective _ _ c.equiv.symm c.equiv.symm.surjective
  · esa_eff
  · esa_eff

/-! ## Correspondence for predicates -/

open SACode SACoord

lemma sa_pred_of_eval {p : X → Prop}
    (h : SA ∅ (eval : X → _)) (hp : Can (esa p)) :
    SA ∅ p := by
  have : Can (eraw p) := by eff_apply ESABase.raw; eff
  obtain ⟨d,hd,_⟩ := can_eFind_iff.mp this
  exact (d.sa.comp h).congr' hd

lemma can_pred_of_raw {p : X → Prop}
    (h : ∀ a : X → ℝ, isCoord a → Can (esa a)) (hp : SA.Raw ∅ p) :
    Can (esa p) := by
  induction hp generalizing codeX with
  | atom hr ha hb hc =>
    have := h _ ha
    have := h _ hb
    have := h _ hc
    cases hr with
    | param _ hx => exact hx.elim
    | _ => esa_eff
  | and _ _ i j =>
    have := i h
    have := j h
    esa_eff
  | not _ i =>
    have := i h
    esa_eff
  | @ex X _ p _ i =>
    have : Can (esa p) := i (by
      rintro _ (⟨a,ha,rfl⟩|⟨b,hb,rfl⟩)
      · have := h _ ha
        esa_eff
      · obtain rfl : b = id := hb
        esa_eff)
    esa_eff

lemma pred_cart_sub {n : ℕ} {s : Set (Fin n → ℝ)} {p : s → Prop} :
    Can (esa p) ↔ SA ∅ p := by
  constructor
  · apply sa_pred_of_eval
    exact SA.pi (fun q => SA.self.val.app q.1)
  · intro hp
    refine can_pred_of_raw ?_ hp.raw
    rintro _ ⟨_,⟨i,c,hc,rfl⟩,rfl⟩
    obtain rfl : c = id := hc
    have : Eff i := Can.of_finData (by eff) i
    esa_eff

lemma can_pred_iff (h : Can (saData X)) {p : X → Prop} :
    Can (esa p) ↔ SA ∅ p := by
  obtain ⟨c,hc⟩ := can_eSome_iff.mp h
  have eq : (fun x => p (c.equiv.symm (c.equiv x))) = p := by simp
  constructor
  · intro hp
    have : SA ∅ (fun y => p (c.equiv.symm y)) :=
      pred_cart_sub.mp (by esa_eff)
    rw [← eq]
    exact this.comp c.sa
  · intro hp
    have : Can (esa (fun y => p (c.equiv.symm y))) :=
      pred_cart_sub.mpr (hp.comp c.sa_symm)
    rw [← eq]
    esa_eff

/-! ## Building spaces

The main criterion:
* qualitatively an SAObject
* effective quantification
* effective semialgebraic embedding into an existing presented space
  (or real coordinates)

gives a presentation, by computing the range and chart maps.
-/

namespace spaceData

theorem of_tuple :
    Can (ALL (X : Type) [TopologicalSpace X] [SACoord X] [SACode X]
        [SAObject ∅ X], saQuant X ⟶ₑ
      INPUT n : ℕ, SAINPUT f : X → Fin n → ℝ,
        ALL (_ : SA ∅ f) (_ : IsEmbedding f), spaceData X) := by
  eff_intro' X n f hf he
  let e := he.toHomeomorph.toEquiv
  have := SAObject.subtype hf.range
  have hs : SA ∅ e := SA.subtype_iff.mpr hf
  eff_have : esa e
  · eff_change esa f
    eff
  eff_use ⟨n, Set.range f, e, hf.range, hs, hs.equiv_symm⟩
  · eff_have := esa.equiv_symm X (Set.range f) e
    · eff
    · eff
    · eff
    esa_eff
  · exact ⟨he.toHomeomorph.continuous,he.toHomeomorph.symm.continuous⟩

theorem of_embedding :
    Can (ALL (X : Type) [TopologicalSpace X] [SACoord X] [SACode X]
        [SAObject ∅ X], saQuant X ⟶ₑ
      ESPACE Y, SAINPUT f : X → Y,
        ALL (_ : SA ∅ f) (_ : IsEmbedding f), spaceData X) := by
  eff_intro' X Y +hy f hf he
  eff_obtain c hc := hy
  eff_apply of_tuple X c.n (fun x => (c.equiv (f x)).val)
    ((c.sa.comp hf).val) ((c.embedding hc).comp he)
  · eff
  · eff
  · esa_eff

/-- Cartesian spaces with arbitrary finite effective index. -/
@[effect 1080] theorem cartesian :
    Can (ALL (ι : Type) [ERep ι], finData ι ⟶ₑ spaceData (ι → ℝ)) := by
  eff_intro' ι
  eff_obtain n e := can_equiv_fin ι
  · eff
  have := Finite.of_surjective _ e.surjective
  eff_apply of_tuple (ι → ℝ) n (fun x i => x (e i)) (by sadef)
    (Homeomorph.piCongrLeft e).symm.isEmbedding
  · eff
  · eff
  · esa_eff

@[effect] theorem real : Can (spaceData ℝ) := by
  eff_apply of_embedding ℝ (Unit → ℝ) (fun x _ => x) (by sadef)
    (Homeomorph.funUnique Unit ℝ).symm.isEmbedding
  · eff
  · eff
  · esa_eff

@[effect] theorem unit : Can (spaceData Unit) := by
  eff_apply of_embedding Unit ℝ (fun _ => 0) (by sadef)
    (.of_leftInverse (f := fun _ => ()) (fun _ => rfl) continuous_const continuous_const)
  · eff
  · eff
  · esa_eff

@[effect] theorem subtype :
    Can (ESPACE X, SAINPUT p : X → Prop, spaceData (Subtype p)) := by
  eff_intro' X +hx p +hp
  have := hx.can.saSpace
  have := SAObject.subtype ((can_pred_iff (by eff_nested; eff)).mp hp.can)
  eff_apply of_embedding (Subtype p) X Subtype.val (by sadef) IsEmbedding.subtypeVal
  · eff
  · eff
  · esa_eff

theorem of_homeomorph :
    Can (ALL (X : Type) [TopologicalSpace X] [SACoord X] [SACode X],
      ESPACE Y, ALL (e : X ≃ₜ Y) (_ : SA ∅ e) (_ : SA ∅ e.symm),
        esa e ⟶ₑ esa e.symm ⟶ₑ spaceData X) := by
  eff_intro' X Y +hy e he he'
  have := hy.can.saSpace
  have := SAObject.of_equiv e.toEquiv he he'
  eff_apply of_embedding X Y e he e.isEmbedding
  · eff_apply saQuant.of_surjective Y X e.symm e.symm.surjective
    · eff
    · eff
  · eff
  · eff

@[effect] theorem prod :
    Can (ESPACE X Y, spaceData (X × Y)) := by
  eff_intro' X +hx Y +hy
  eff_obtain c hc := hx
  eff_obtain d hd := hy
  have := c.object
  have := d.object
  have he := Homeomorph.sumArrowHomeomorphProdArrow.symm.isEmbedding.comp
    ((c.embedding hc).prodMap (d.embedding hd))
  eff_apply of_embedding (X × Y) ((Fin c.n ⊕ Fin d.n) → ℝ)
    (fun z => Sum.elim (c.equiv z.1).val (d.equiv z.2).val) _ he
  · apply SA.pi
    rintro (i|i) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> sadef
  · eff
  · eff
  · esa_eff

@[effect] theorem complex : Can (spaceData ℂ) := by
  eff_apply of_embedding ℂ (ℝ × ℝ) (fun z => (z.re,z.im)) (by sadef)
    Complex.equivRealProdCLM.toHomeomorph.isEmbedding
  · eff
  · eff
  · esa_eff

@[effect] theorem pi :
    Can (ALL (ι : Type) [ERep ι] (X : ι → Type) [∀ i, TopologicalSpace (X i)]
      [∀ i, SACoord (X i)] [∀ i, SACode (X i)],
      finData ι ⟶ₑ (INPUT i, spaceData (X i)) ⟶ₑ spaceData (∀ i, X i)) := by
  eff_intro' ι X +hi +alg
  eff_obtain c hc := can_choose_find ι (fun i => SAChart (X i))
    (fun _ c => Continuous c.equiv ∧ Continuous c.equiv.symm)
  · eff
  · eff_apply alg
  have := finite_of_listAll hi.can.right
  have (i : ι) := (c i).object
  let n (i : ι) := (c i).n
  have e :
      IsEmbedding (fun x : ∀ i, Fin (n i) → ℝ => fun j : Σ i, Fin (n i) => x j.1 j.2) :=
    .of_leftInverse (f := fun x i j => x ⟨i,j⟩) (fun _ => rfl)
      (by fun_prop) (by fun_prop)
  eff_apply of_embedding (∀ i, X i) ((Σ i, Fin (c i).n) → ℝ)
    (fun x j => ((c j.1).equiv (x j.1)).val j.2) (by sadef)
    (e.comp (.piMap fun i => (c i).embedding (hc i)))
  · eff
  · eff
  · esa_eff

end spaceData

namespace saData

omit [ESABase] in
/-- Promote to a space by the topology induced from a chart. -/
theorem topology :
    Can (ESA X, SOME [TopologicalSpace X], spaceData X) := by
  eff_intro' X +h
  eff_obtain c := h
  let t := TopologicalSpace.induced c.equiv inferInstance
  eff_use t
  eff_use c
  · eff
  · let e := c.equiv.toHomeomorphOfIsInducing ⟨rfl⟩
    exact ⟨e.continuous,e.symm.continuous⟩

theorem of_injective :
    Can (ALL (X : Type) [SACoord X] [SACode X]
        [SAObject ∅ X], saQuant X ⟶ₑ
      ESA Y, SAINPUT f : X → Y,
        ALL (_ : SA ∅ f) (_ : Function.Injective f), saData X) := by
  eff_intro' X Y f hf hi
  eff_obtain _ := topology Y
  · eff
  let _ := TopologicalSpace.induced f inferInstance
  eff_apply spaceData.saData
  eff_apply spaceData.of_embedding X Y f hf ⟨⟨rfl⟩,hi⟩
  · eff
  · eff
  · eff

theorem of_equiv :
    Can (ALL (X : Type) [SACoord X] [SACode X],
      ESA Y, ALL (e : X ≃ Y) (_ : SA ∅ e) (_ : SA ∅ e.symm),
        esa e ⟶ₑ esa e.symm ⟶ₑ saData X) := by
  eff_intro' X Y +hy e he he'
  have := hy.can.saObject
  have := SAObject.of_equiv e he he'
  eff_apply of_injective X Y e he e.injective
  · eff_apply saQuant.of_surjective Y X e.symm e.symm.surjective
    · eff
    · eff
  · eff
  · eff

@[effect] theorem subtype :
    Can (ESA X, SAINPUT p : X → Prop, saData (Subtype p)) := by
  eff_intro' X p
  eff_obtain _ := topology X
  · eff
  eff

@[effect] theorem prod :
    Can (ESA X Y, saData (X × Y)) := by
  eff_intro' X Y
  eff_obtain _ := topology X
  · eff
  eff_obtain _ := topology Y
  · eff
  eff

@[effect] theorem pi :
    Can (ALL (ι : Type) [ERep ι] (X : ι → Type)
      [∀ i, SACoord (X i)] [∀ i, SACode (X i)],
      finData ι ⟶ₑ (INPUT i, saData (X i)) ⟶ₑ saData (∀ i, X i)) := by
  eff_intro' ι X
  eff_obtain ts := can_choose ι (fun i => TopologicalSpace (X i))
    (fun i => fun [_] => spaceData (X i))
  · eff
  · eff_intro' i
    eff_apply topology (X i)
    eff
  eff

@[effect] theorem prop : Can (saData Prop) := by
  classical
  eff_apply of_injective Prop ℝ (fun p => if p then (1:ℝ) else 0)
    (SA.of_coord rfl) _
  · intro p q h
    by_cases hp : p <;> by_cases hq : q <;> simp_all
  · eff
  · eff
  · esa_eff

end saData

/-! ## Full correspondence -/

lemma can_esa_iff (hx : Can (saData X)) (hy : Can (saData Y)) {f : X → Y} :
    Can (esa f) ↔ SA ∅ f := by
  have := hy.saObject
  rw [SA.graph_iff, ← can_pred_iff (by eff)]
  constructor
  · intro h
    esa_eff
  · intro h
    eff_apply esa.of_graph
    · eff
    · eff

lemma can_esaC_iff (h : Can (saData X)) {x : X} :
    Can (esaC x) ↔ SA.Const ∅ x :=
  can_esa_iff (by eff) h

lemma eff_samap (hx : Can (saData X)) (hy : Can (saData Y)) (f : SAMap X Y) :
    Eff f :=
  (can_esa_iff hx hy).mpr f.sa

lemma eff_sapoint (h : Can (saData X)) (x : SAPoint X) : Eff x :=
  (can_esaC_iff h).mpr x.sa

lemma Can.sa (hx : Can (saData X)) (hy : Can (saData Y))
    {f : X → Y} (hf : Can (esa f)) : SA ∅ f :=
  (can_esa_iff hx hy).mp hf

namespace Tactic

variable {k : Set ℝ}

lemma sa_general (hx : Can (saData X)) (hy : Can (saData Y))
    {f : X → Y} (hf : Can (esa f)) : SA k f :=
  (Can.sa hx hy hf).of_empty

omit [ESABase] in
lemma object_general (h : Can (saData X)) : SAObject k X :=
  h.saObject.mono (Set.empty_subset _)

omit [ESABase] in
lemma space_general [TopologicalSpace X] (h : Can (spaceData X)) : SASpace k X :=
  h.saSpace.mono (Set.empty_subset _)

/-- Prove qualitative semialgebraicity on presented spaces using `esa_eff`.
Also works with algorithm hypotheses local to an `eff` proof.
Accepts the same options as `esa_eff`. -/
macro &"esa_sa" opts:effOpts : tactic =>
  `(tactic|
    (first
      | apply sa_general
      | apply object_general
      | apply space_general)
    <;> (eff_nested; esa_eff $opts:effOpts))

end Tactic

example :
    Can (ESPACE X, SAINPUT f : X → ℝ,
      FIND g : SAMap {x // 0 < f x} ℝ, ∀ x, g x = (f x)⁻¹) := by
  eff_intro' X f
  have : SASpace ∅ {x // 0 < f x} := by esa_sa
  eff_use ⟨fun x => (f x)⁻¹, by esa_sa⟩
  · esa_eff
  · exact fun _ => rfl

lemma Can.eff_chart (h : Can (saData X)) (c : SAChart X) : Eff c := by
  have h₁ := (can_pred_iff (by eff)).mpr c.sa_mem
  have h₂ := (can_esa_iff h (by eff)).mpr c.sa
  have h₃ := (can_esa_iff (by eff) h).mpr c.sa_symm
  eff_rep
  eff

lemma can_spaceData_iff [TopologicalSpace X] :
    Can (spaceData X) ↔ Can (saData X) ∧ SASpace ∅ X := by
  refine ⟨fun h => ⟨by eff, h.saSpace⟩, ?_⟩
  rintro ⟨h,⟨n,s,e,hs,he,he'⟩⟩
  exact can_eFind_iff.mpr
    ⟨⟨n,s,e.toEquiv,hs,he,he'⟩,⟨e.continuous,e.symm.continuous⟩, h.eff_chart _⟩

/-! ## First-order topological predicates -/

namespace esa
open Filter

@[effect] theorem mem_nhds :
    Can (ECODE D, ESPACE X, SAINPUT f : D → X, ALL s : D → Set X,
      esa (fun z : D × X => z.2 ∈ s z.1) ⟶ₑ esa (fun d => s d ∈ 𝓝 (f d))) := by
  eff_intro' D X +hx f s
  eff_obtain c hc := hx
  esa_via fun d => ∃ ε > 0, ∀ x,
    dist (c.equiv x).val (c.equiv (f d)).val < ε → x ∈ s d
  · esa_eff
  · ext d
    rw [(c.embedding hc).nhds_eq_comap,
      (Metric.nhds_basis_ball.comap _).mem_iff]
    rfl

omit [ESABase] in
@[effect] theorem eventually :
    Can (ECODE D, ALL (X : Type) (p : D → X → Prop) (l : D → Filter X),
      esa (fun d => {x | p d x} ∈ l d) ⟶ₑ esa (fun d => ∀ᶠ x in l d, p d x)) := by
  unfold Filter.Eventually
  eff

@[effect] theorem frequently :
    Can (ECODE D, ALL (X : Type) (p : D → X → Prop) (l : D → Filter X),
      esa (fun d => ∀ᶠ x in l d, ¬ p d x) ⟶ₑ esa (fun d => ∃ᶠ x in l d, p d x)) := by
  unfold Filter.Frequently
  esa_eff

@[effect] theorem mem_nhdsWithin :
    Can (ECODE D, ESPACE X, SAINPUT f : D → X, ALL s t : D → Set X,
      esa (fun z : D × X => z.2 ∈ s z.1) ⟶ₑ esa (fun z : D × X => z.2 ∈ t z.1) ⟶ₑ
      esa (fun d => t d ∈ 𝓝[s d] (f d))) := by
  simp only [mem_nhdsWithin_iff_eventually]
  esa_eff

@[effect] theorem mem_closure :
    Can (ECODE D, ESPACE X, SAINPUT f : D → X, ALL s : D → Set X,
      esa (fun z : D × X => z.2 ∈ s z.1) ⟶ₑ esa (fun d => f d ∈ closure (s d))) := by
  simp only [mem_closure_iff_frequently]
  esa_eff

@[effect] theorem mem_interior :
    Can (ECODE D, ESPACE X, SAINPUT f : D → X, ALL s : D → Set X,
      esa (fun z : D × X => z.2 ∈ s z.1) ⟶ₑ esa (fun d => f d ∈ interior (s d))) := by
  simp only [mem_interior_iff_mem_nhds]
  esa_eff

@[effect] theorem mem_frontier :
    Can (ECODE D, ESPACE X, SAINPUT f : D → X, ALL s : D → Set X,
      esa (fun z : D × X => z.2 ∈ s z.1) ⟶ₑ esa (fun d => f d ∈ frontier (s d))) := by
  unfold frontier
  esa_eff

@[effect] theorem isOpen :
    Can (ECODE D, ESPACE X, ALL s : D → Set X,
      esa (fun z : D × X => z.2 ∈ s z.1) ⟶ₑ esa (fun d => IsOpen (s d))) := by
  simp only [isOpen_iff_mem_nhds]
  esa_eff

@[effect] theorem isClosed :
    Can (ECODE D, ESPACE X, ALL s : D → Set X,
      esa (fun z : D × X => z.2 ∈ s z.1) ⟶ₑ esa (fun d => IsClosed (s d))) := by
  simp only [← isOpen_compl_iff]
  esa_eff

@[effect] theorem isClopen :
    Can (ECODE D, ESPACE X, ALL s : D → Set X,
      esa (fun z : D × X => z.2 ∈ s z.1) ⟶ₑ esa (fun d => IsClopen (s d))) := by
  unfold IsClopen
  esa_eff

@[effect] theorem isBounded :
    Can (ECODE D X, ALL [PseudoMetricSpace X],
      saDist X ⟶ₑ saQuant X ⟶ₑ ALL s : D → Set X,
      esa (fun z : D × X => z.2 ∈ s z.1) ⟶ₑ esa (fun d => Bornology.IsBounded (s d))) := by
  simp only [Metric.isBounded_iff]
  esa_eff

@[effect] theorem isCompact :
    Can (ECODE D, ESPACE X, ALL s : D → Set X,
      esa (fun z : D × X => z.2 ∈ s z.1) ⟶ₑ esa (fun d => IsCompact (s d))) := by
  eff_intro' D X +hx s
  eff_obtain c hc := hx
  simp only [(c.embedding hc).isCompact_iff, Metric.isCompact_iff_isClosed_bounded]
  esa_eff

@[effect] theorem dense :
    Can (ECODE D, ESPACE X, ALL s : D → Set X,
      esa (fun z : D × X => z.2 ∈ s z.1) ⟶ₑ esa (fun d => Dense (s d))) := by
  unfold Dense
  esa_eff

@[effect] theorem tendsto_within :
    Can (ECODE D, ESPACE X Y, ALL (f : D → X → Y) (s : D → Set X),
      esa (fun z : D × X => f z.1 z.2) ⟶ₑ esa (fun z : D × X => z.2 ∈ s z.1) ⟶ₑ
      SAINPUT x : D → X, SAINPUT y : D → Y,
      esa (fun d => Tendsto (f d) (𝓝[s d] (x d)) (𝓝 (y d)))) := by
  eff_intro' D X Y +hy f s x y
  eff_obtain c hc := hy
  simp only [(c.embedding hc).tendsto_nhds_iff, Metric.tendsto_nhds, Function.comp_apply]
  esa_eff

@[effect] theorem tendsto :
    Can (ECODE D, ESPACE X Y, ALL f : D → X → Y,
      esa (fun z : D × X => f z.1 z.2) ⟶ₑ
      SAINPUT x : D → X, SAINPUT y : D → Y,
      esa (fun d => Tendsto (f d) (𝓝 (x d)) (𝓝 (y d)))) := by
  eff_intro' D X Y f x y
  esa_via fun d => Tendsto (f d) (𝓝[Set.univ] (x d)) (𝓝 (y d))
  · esa_eff
  · simp

@[effect] theorem continuousWithinAt :
    Can (ECODE D, ESPACE X Y, ALL (f : D → X → Y) (s : D → Set X),
      esa (fun z : D × X => f z.1 z.2) ⟶ₑ esa (fun z : D × X => z.2 ∈ s z.1) ⟶ₑ
      SAINPUT x : D → X, esa (fun d => ContinuousWithinAt (f d) (s d) (x d))) := by
  unfold ContinuousWithinAt
  esa_eff

@[effect] theorem continuousOn :
    Can (ECODE D, ESPACE X Y, ALL (f : D → X → Y) (s : D → Set X),
      esa (fun z : D × X => f z.1 z.2) ⟶ₑ esa (fun z : D × X => z.2 ∈ s z.1) ⟶ₑ
      esa (fun d => ContinuousOn (f d) (s d))) := by
  unfold ContinuousOn
  esa_eff

@[effect] theorem continuousAt :
    Can (ECODE D, ESPACE X Y, ALL f : D → X → Y,
      esa (fun z : D × X => f z.1 z.2) ⟶ₑ
      SAINPUT x : D → X, esa (fun d => ContinuousAt (f d) (x d))) := by
  unfold ContinuousAt
  esa_eff

@[effect] theorem continuous :
    Can (ECODE D, ESPACE X Y, ALL f : D → X → Y,
      esa (fun z : D × X => f z.1 z.2) ⟶ₑ esa (fun d => Continuous (f d))) := by
  simp only [continuous_iff_continuousAt]
  esa_eff

@[effect] theorem decide_continuous :
    Can (ESPACE X Y, SAINPUT f : X → Y, getE (Continuous f)) := by
  eff_intro' X Y f
  eff_apply decide
  esa_eff

@[effect] theorem decide_isOpen :
    Can (ESPACE X, ALL s : Set X, esa (fun x => x ∈ s) ⟶ₑ getE (IsOpen s)) := by
  eff_intro' X s
  eff_apply decide
  esa_eff

@[effect] theorem decide_isClosed :
    Can (ESPACE X, ALL s : Set X, esa (fun x => x ∈ s) ⟶ₑ getE (IsClosed s)) := by
  eff_intro' X s
  eff_apply decide
  esa_eff

@[effect] theorem decide_isCompact :
    Can (ESPACE X, ALL s : Set X, esa (fun x => x ∈ s) ⟶ₑ getE (IsCompact s)) := by
  eff_intro' X s
  eff_apply decide
  esa_eff

end esa

end OAI.NumberTheory.Transcendence.Effective
