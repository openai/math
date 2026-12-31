module

public import OAI.NumberTheory.Langlands.LAG.Zariski
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Affine sets, noetherianity and Nullstellensatz
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LAG

open Function Set

variable {k : Type} [Field k] {X Y : Type*} [Coord k X] [Coord k Y]
  {s t : Set X}

/-- Extensionality criterion to identify an algebra hom with a point. -/
lemma point_eq_of_generators (a : Set (X → k)) (ha : Algebra.adjoin k a = coord k X)
    (x : X) (f : coord k X →ₐ[k] k)
    (h : ∀ (p : X → k) (_ : p ∈ a) (hp : p ∈ coord k X), p x = f ⟨p, hp⟩) :
    point k x = f := by
  let S := (point k x).equalizer f
  have hS : coord k X ≤ S.map (coord k X).val :=
    ha.ge.trans <| Algebra.adjoin_le fun p hp =>
      ⟨⟨p, ha.le (Algebra.subset_adjoin hp)⟩, h p hp _, rfl⟩
  apply DFunLike.ext
  rintro ⟨p, hp⟩
  obtain ⟨⟨q, hq⟩, heq, rfl⟩ := hS hp
  exact heq

instance : Affine k k where
  fg := Subalgebra.fg_def.mpr ⟨_, finite_singleton _, rfl⟩
  point_surjective f := ⟨f ⟨id, id_mem_coord⟩,
    point_eq_of_generators {id} rfl _ _ (by rintro _ rfl _; rfl)⟩

lemma ZClosed.affine [Affine k X] (hs : ZClosed k s) : Affine k s where
  fg := Affine.fg.map _
  point_surjective f := by
    let hf := regular_subtype_val (k := k) (p := (· ∈ s))
    obtain ⟨x, hx⟩ := Affine.point_surjective (f.comp hf.pull)
    have mem : x ∈ s := by
      apply hs
      intro p hp hp0
      change point k x ⟨p, hp⟩ = 0
      have he : hf.pull ⟨p, hp⟩ = 0 :=
        Subtype.ext <| funext fun y => hp0 _ y.property
      rw [hx, AlgHom.comp_apply, he, map_zero]
    refine ⟨⟨x, mem⟩, DFunLike.ext _ _ fun p => ?_⟩
    obtain ⟨q, rfl⟩ := subtype_val_pull_surjective p
    exact DFunLike.congr_fun hx q

variable (k) in
/-- Vanishing ideal. -/
def vanIdeal (s : Set X) : Ideal (coord k X) :=
  ⨅ x ∈ s, RingHom.ker (point k x)

variable {I : Ideal (coord k X)} {p : coord k X}

lemma mem_vanIdeal :
    p ∈ vanIdeal k s ↔ ∀ x ∈ s, point k x p = 0 := by
  simp only [vanIdeal, Ideal.mem_iInf, RingHom.mem_ker]

variable (k) in
lemma vanIdeal_anti : Antitone (vanIdeal k (X := X)) :=
  fun _ _ h _ hp => mem_vanIdeal.mpr fun _ hx => mem_vanIdeal.mp hp _ (h hx)

@[simp]
lemma vanIdeal_univ : vanIdeal k (univ : Set X) = ⊥ :=
  le_bot_iff.mp fun _ hp => Ideal.mem_bot.mpr
    (Subtype.ext (funext fun x => mem_vanIdeal.mp hp x (mem_univ _)))

lemma vanIdeal_le_iff :
    vanIdeal k t ≤ vanIdeal k s ↔ s ⊆ zClosure k t :=
  ⟨fun h x hx p hp ht =>
      mem_vanIdeal.mp (h ((mem_vanIdeal (p := ⟨p, hp⟩)).mpr ht)) x hx,
   fun h p hp => mem_vanIdeal.mpr fun _ hx => h hx p.property (mem_vanIdeal.mp hp)⟩

lemma vanIdeal_lt (hs : ZClosed k s) (hst : s ⊂ t) :
    vanIdeal k t < vanIdeal k s :=
  lt_of_le_not_ge (vanIdeal_anti k hst.1) fun h => hst.2 ((vanIdeal_le_iff.mp h).trans hs)

/-- Zero locus of an ideal. -/
def zLocus (I : Ideal (coord k X)) : Set X :=
  {x | ∀ p ∈ I, point k x p = 0}

lemma subset_zLocus_iff : s ⊆ zLocus I ↔ I ≤ vanIdeal k s :=
  ⟨fun h _ hp => mem_vanIdeal.mpr fun _ hx => h hx _ hp,
   fun h _ hx _ hp => mem_vanIdeal.mp (h hp) _ hx⟩

lemma zClosed_zLocus : ZClosed k (zLocus I) :=
  fun _ hx p hp => hx p.property (fun _ hy => hy _ hp)

lemma ZIrred.prime (h : ZIrred k s) : (vanIdeal k s).IsPrime := by
  obtain ⟨x, hx⟩ := h.nonempty
  refine ⟨fun h => ?_, fun {p q} hpq => ?_⟩
  · exact one_ne_zero ((mem_vanIdeal (k := k) (p := 1)).mp (by rw [h]; trivial) x hx)
  · have closed (p : coord k X) : ZClosed k {x | point k x p = 0} :=
      zClosed_eq (regular_iff_mem.mpr p.property) regular_const
    rw [mem_vanIdeal, mem_vanIdeal]
    have sub : s ⊆ {x | point k x p = 0} ∪ {x | point k x q = 0} := by
      intro x hx
      have hh := mem_vanIdeal.mp hpq x hx
      rw [map_mul, mul_eq_zero] at hh
      exact hh
    exact (h.subset_or (closed p) (closed q) sub).imp (fun h _ hx => h hx) (fun h _ hx => h hx)

variable [Affine k X]

-- Not instances to avoid typeclass search on arbitrary subalgebras.
variable (k X) in
lemma finiteType_coord : Algebra.FiniteType k (coord k X) :=
  ⟨(coord k X).fg_top.mpr Affine.fg⟩

variable (k X) in
lemma isNoetherianRing_coord : IsNoetherianRing (coord k X) :=
  isNoetherianRing_of_fg Affine.fg
variable (k) in
/-- Noetherian induction on closed sets. -/
lemma zClosed_induction {P : Set X → Prop}
    (step : ∀ s, ZClosed k s → (∀ t, ZClosed k t → t ⊂ s → P t) → P s)
    (hs : ZClosed k s) : P s := by
  let := isNoetherianRing_coord k X
  induction s using (wellFounded_gt.onFun (f := vanIdeal k (X := X))).induction with
  | h s ih => exact step s hs fun t ht h => ih t (vanIdeal_lt ht h) ht

section Nullstellensatz

variable [IsAlgClosed k]

private lemma lift_of_maximal {A : Type*} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    {I : Ideal A} (h : I.IsMaximal) : ∃ f : A →ₐ[k] k, I = RingHom.ker f := by
  let := Ideal.Quotient.field I
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ I)
  let f : (A ⧸ I) →ₐ[k] k := IsAlgClosed.lift
  refine ⟨f.comp (Ideal.Quotient.mkₐ k I), ?_⟩
  ext p
  rw [RingHom.mem_ker, AlgHom.comp_apply, map_eq_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.symm

lemma exists_point_of_isMaximal (h : I.IsMaximal) :
    ∃ x : X, I = RingHom.ker (point k x) := by
  have := finiteType_coord k X
  obtain ⟨f, hf⟩ := lift_of_maximal (k := k) h
  obtain ⟨x, rfl⟩ := Affine.point_surjective f
  exact ⟨x, hf⟩

/-- Nullstellensatz for our point-set affines. -/
lemma vanIdeal_zLocus : vanIdeal k (zLocus I) = I.radical := by
  apply le_antisymm
  · have := finiteType_coord k X
    have : IsJacobsonRing (coord k X) := isJacobsonRing_of_finiteType (A := k)
    rw [I.radical_eq_jacobson]
    apply le_sInf
    rintro J ⟨hIJ, hJ⟩
    obtain ⟨x, rfl⟩ := exists_point_of_isMaximal hJ
    exact fun p hp => mem_vanIdeal.mp hp x (fun q hq => hIJ hq)
  · rintro p ⟨n, h⟩
    refine mem_vanIdeal.mpr fun x hx => ?_
    have hv := hx _ h
    rw [map_pow] at hv
    exact of_not_not fun hn => pow_ne_zero _ hn hv

end Nullstellensatz

end OAI.NumberTheory.Langlands.LAG
