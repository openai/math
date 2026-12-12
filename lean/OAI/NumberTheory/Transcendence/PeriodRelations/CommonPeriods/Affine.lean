module

public import OAI.NumberTheory.Transcendence.PeriodRelations.ConstructibleMaps.Ultrapower
public import OAI.NumberTheory.Transcendence.Groups.RSys.Joint
public import OAI.NumberTheory.Transcendence.Groups.Group.Equations

/-! # Stable affine operations and Constructible fibers

* Matrix-entry coordinates on GL and rational regular functions read in these coordinates.
  Stability of tensor evaluation.
* If a family of sets is stable then its fibers are Zariski constructible,
  defined over the parameter field. Includes subsets of GL and products.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CommonPeriods

open ConstructibleMaps Groups Matrix
open MvPolynomial (aeval)

variable {n : Type} [Rel n] [Discrete n] [DecidableEq n] [Fintype n]
variable {K : IntermediateField ℚ ℂ}

instance stable_glEntries {m : Type*} [Rel m] [Discrete m] [DecidableEq m] [Fintype m] :
    Stable (glEntries (R := ℂ) (n := m)) := by
  constructor
  intro L g hg
  apply sync_pi
  rintro ⟨_|_, i, j⟩
  · change Sync L (fun k => (g k).val i j); ac_sync
  · change Sync L (fun k => (g k)⁻¹.val i j); ac_sync

omit [ConstructibleMaps.Rel n] [Discrete n] in
lemma polys_of_regular (f : GL n ℂ → ℂ) (hr : Regular f) (hf : EquivariantOver ℚ f) :
    ∃ p : MvPolynomial (Bool × n × n) ℚ, ∀ g, aeval (glEntries g) p = f g := by
  have : RationalOn ℚ ((Set.univ : Set (GL n ℂ)).domRestrict f) :=
    fun σ h x _ _ => hf σ h x
  obtain ⟨p,hp⟩ := (regular_rationalOn_GL_iff definedOver_univ).mp
    ⟨hr.comp regular_subtype_val, this⟩
  exact ⟨p, fun g => hp ⟨g, trivial⟩⟩

omit [ConstructibleMaps.Rel n] [Discrete n] in
lemma tensor_poly (e : TensorExpr) (i : Bool × e.idx n × e.idx n) :
    ∃ p : MvPolynomial (Bool × n × n) ℚ, ∀ g : GL n ℂ,
      aeval (glEntries g) p = glEntries (e.eval g) i :=
  polys_of_regular _ ((regular_glEntries.comp e.regular_eval).apply i)
    (fun σ h g => congrFun ((equivariantOver_glEntries.comp
      (e.equivariant_eval ℚ)) σ h g) i)

lemma stable_tensor_eval (n : Type) [Rel n] [Discrete n] [DecidableEq n] [Fintype n]
    (e : TensorExpr) [Rel (e.idx n)] [Discrete (e.idx n)] :
    Stable (e.eval : GL n ℂ → GL (e.idx n) ℂ) := by
  constructor
  intro L g hg
  have h : Sync L (fun k => glEntries (e.eval (g k))) := by
    refine sync_pi fun i => ?_
    obtain ⟨p,hp⟩ := tensor_poly e i
    exact Sync.congr' (x := fun k => aeval (glEntries (g k)) p) (by ac_sync)
      (fun k => hp (g k))
  exact sync_graph (r := fun k y => glEntries y = glEntries (e.eval (g k)))
    (fun _ hy => (hy.map glEntries).eq h)
    (fun _ _ => zInducing_glEntries.injective.eq_iff)

/-! ## Zariski constructibility of stable sets -/

variable {ι κ : Type} {X Y : Type}

lemma zConstructible_of_tests [Preaffine X] [Finite ι] {S : Set X} (f : X → ι → Prop)
    (h : ∀ i, ZConstructible {x | f x i})
    (hs : ∀ x y, f x = f y → x ∈ S → y ∈ S) : ZConstructible S := by
  have : S = ⋃ a : f '' S, ⋂ i, {x | a.val i ↔ f x i} := by
    ext x
    rw [Set.mem_iUnion]
    refine ⟨fun hx => ⟨⟨_, x, hx, rfl⟩, Set.mem_iInter.mpr (fun _ => .rfl)⟩, ?_⟩
    rintro ⟨⟨_, y, hy, rfl⟩, h'⟩
    exact hs y x (funext fun i => propext (Set.mem_iInter.mp h' i)) hy
  rw [this]
  refine zConstructible_iUnion fun a => zConstructible_iInter fun i => ?_
  by_cases hi : a.val i
  · simpa only [hi, true_iff] using h i
  · simp only [hi, false_iff]
    exact (h i).compl

variable [Rel ι] [Discrete ι] [Finite ι]

lemma stable_set_locus (S : Set (ι → ℂ)) (h : Stable S) :
    ZConstructible S ∧ ∀ (σ : GalC), Set.MapsTo (twist σ) S S := by
  change Stable (fun x => x ∈ S) at h
  refine ⟨?_, fun σ x hx => ?_⟩
  · obtain ⟨t,ht⟩ := h.finite_tests
    refine zConstructible_of_tests (fun x (p : t) => aeval x p.val = 0) (fun p => ?_) ?_
    · exact ((regular_id.mv_aeval p.val).zClosed_eq regular_const).zConstructible
    · intro x y he
      exact (ht x y (fun p hp => (congrFun he ⟨p,hp⟩).to_iff)).mp
  · let τ : ℂ ≃ₐ[ℚ] ℂ := { σ with commutes' := fun q => by simp }
    exact (h.invariant τ x).mpr hx

/-- Coordinates supporting a comparison of stability, constructibility and rationality. -/
structure Coordinates [Rel X] [Preaffine X] [HasSigma X] (f : X → ι → ℂ) : Prop where
  stable : Stable f
  regular : Regular f
  inj : Function.Injective f
  twist_eq : ∀ (σ : GalC) x, twist σ (f x) = f (twist σ x)

omit [Discrete ι] [Finite ι] in
lemma coordinates_id : Coordinates (id : (ι → ℂ) → ι → ℂ) :=
  ⟨stable _, regular_id, Function.injective_id, fun _ _ => rfl⟩

lemma coordinates_gl : Coordinates (glEntries (n := n)) :=
  ⟨stable _, regular_glEntries, zInducing_glEntries.injective, twist_glEntries⟩

variable [Rel κ] [Discrete κ] [Finite κ]
variable [Rel X] [Preaffine X] [HasSigma X] [Rel Y] [Preaffine Y] [HasSigma Y]
variable {f : X → ι → ℂ} {g : Y → κ → ℂ}

omit [Discrete ι] [Finite ι] [Discrete κ] [Finite κ] in
lemma Coordinates.prod (h : Coordinates f) (h' : Coordinates g) :
    Coordinates (fun x : X × Y => Sum.elim (f x.1) (g x.2)) where
  stable := by
    have := h.stable
    have := h'.stable
    ac_sync
  regular := by
    refine regular_pi_iff.mpr ?_
    rintro (i|i)
    · exact (h.regular.comp regular_fst).apply i
    · exact (h'.regular.comp regular_snd).apply i
  inj _ _ e := Prod.ext (h.inj (funext fun i => congrFun e (.inl i)))
    (h'.inj (funext fun i => congrFun e (.inr i)))
  twist_eq σ x := by
    apply funext
    rintro (i|i)
    · exact congrFun (h.twist_eq σ x.1) i
    · exact congrFun (h'.twist_eq σ x.2) i

variable [Full X] [ZFiniteType X]

lemma Coordinates.locus (h : Coordinates f) {S : Set X} (hs : Stable S) :
    ZConstructible S ∧ ∀ (σ : GalC), Set.MapsTo (twist σ) S S := by
  have := h.stable
  obtain ⟨hc, hd⟩ := stable_set_locus (f '' S) (by ac_sync)
  rw [← Set.preimage_image_eq S h.inj]
  refine ⟨hc.preimage h.regular, fun σ x hx => ?_⟩
  rw [Set.mem_preimage, ← h.twist_eq]
  exact hd σ hx

lemma Coordinates.fibers (h : Coordinates f)
    {S : (κ → ℂ) → Set X} (hs : Stable S) (p : κ → ℂ) (hp : ∀ i, p i ∈ K) :
    ZConstructible (S p) ∧ DefinedOver K (S p) := by
  obtain ⟨hc, hd⟩ := (coordinates_id.prod h).locus
    (S := {q | q.2 ∈ S q.1}) (by ac_sync)
  refine ⟨hc.preimage (f := fun x => (p,x)) (regular_const.prodMk regular_id),
    fun σ hσ x hx => ?_⟩
  have e : twist σ p = p := funext fun i => hσ ⟨_,hp i⟩
  rw [← e]
  exact hd σ (x := (p,x)) hx

end OAI.NumberTheory.Transcendence.PeriodRelations.CommonPeriods
