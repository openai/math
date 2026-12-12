module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.PlusSymSpec
import OAI.NumberTheory.Transcendence.Arith.Local.Frob
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

/-!
# Patching with symmetric auxiliary extensions

From a weak solution over a finite extension, we will need a strong solution
(image surjectivity), keeping local properties at *all* places. The heart of
the construction is here.

Think of abstract P as a graph/fiber product of compatible Galois elements and
allowed adeles, with Galois projection a and target projection b. S stands for
the graph of a weak solution (we'll arrange it normal in P). We will find
another subgroup B, producing the strong solution.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Plus.Patching

open Arith Arith.Local

@[expose] public def inertia (p : Nat.Primes) : Set GQ :=
  {x | ∃ ι : qbar →+* Qpbar p, ∃ g ∈ Arith.Local.inertia p, resQ ι g = x}

variable {P T : Type} [Group P] [Group T]
variable (a : P →* GQ) (b : P →* T) (S : Subgroup P) [S.Normal]

public structure Data : Prop where
  surj : Function.Surjective b
  a_open : IsOpen (SetLike.coe (S.map a))
  b_index : (S.map b).FiniteIndex
  ker_comm : ∀ x ∈ a.ker, ∀ y ∈ a.ker, Commute x y
  torsion : ∀ x ∈ a.ker, IsOfFinOrder x
  comm : ∃ d : ℕ, ∀ p q : Nat.Primes, d < p.val → d < q.val → p ≠ q →
    ∀ x ∈ S, ∀ y ∈ S, a x ∈ inertia p → a y ∈ inertia q → Commute (b x) (b y)

local notation "π" => QuotientGroup.mk' S

structure Good (B : Subgroup P) : Prop where
  big : IsOpen (SetLike.coe ((B ⊓ S).map a))
  full : ∀ t, ∃ x ∈ B, b x = t
  finite : (SetLike.coe (B.map π)).Finite

variable {a b S}

open Subgroup

-- P/S is virtually torsion abelian, hence locally finite by Schreier.
lemma finiteFG (h : Data a b S) {H : Subgroup (P ⧸ S)} (fg : H.FG) :
    (SetLike.coe H).Finite := by
  have : (S.map a).FiniteIndex :=
    finiteIndex_iff_finite_quotient.mpr (quotient_finite_of_isOpen _ h.a_open)
  let Z := a.ker.map π
  have : Z.FiniteIndex := by
    rw [finiteIndex_iff, ← index_comap_of_surjective _ (QuotientGroup.mk'_surjective S)]
    unfold Z
    rw [comap_map_eq, QuotientGroup.ker_mk', sup_comm, ← comap_map_eq, index_comap]
    exact FiniteIndex.index_ne_zero

  have := (Group.fg_iff_subgroup_fg H).mpr fg
  rw [Set.finite_coe_iff.symm]
  change Finite H
  rw [finite_iff_finite_and_finiteIndex (Z.subgroupOf H)]
  refine ⟨?_, inferInstance⟩
  let cg : CommGroup (Z.subgroupOf H) := by
    refine { mul_comm := fun x y => Subtype.ext (Subtype.ext ?_) }
    obtain ⟨x', hx', hx⟩ := x.prop
    obtain ⟨y', hy', hy⟩ := y.prop
    simpa [hx, hy] using ((h.ker_comm x' hx' y' hy').map π).eq
  have fg' : Group.FG (Z.subgroupOf H) := by infer_instance
  refine @CommGroup.finite_of_fg_isMulTorsion _ cg fg' ?_
  intro x
  rw [← (Z.subgroupOf H).subtype_injective.isOfFinOrder_iff, ← H.subtype_injective.isOfFinOrder_iff]
  obtain ⟨x', hx', hx⟩ := x.prop
  exact hx ▸ (π).isOfFinOrder (h.torsion x' hx')

lemma start (h : Data a b S) : ∃ B : Subgroup P, Good a b S B := by
  have := h.b_index
  choose f hf using (QuotientGroup.mk_surjective (s := S.map b)).comp h.surj
  let H := Subgroup.closure (Set.range (π ∘ f))
  let B := H.comap π
  have le : S ≤ B := by
    intro x hx
    change (x : P ⧸ S) ∈ H
    rw [(QuotientGroup.eq_one_iff _).mpr hx]
    exact H.one_mem
  refine ⟨B, ?_, ?_, (finiteFG h (H := H) ?_).subset (map_comap_le _ _)⟩
  · rw [inf_eq_right.mpr le]; exact h.a_open
  · intro t
    let x := f (QuotientGroup.mk t)
    obtain ⟨y, hy, e⟩ : (b x)⁻¹ * t ∈ S.map b := QuotientGroup.eq.mp (hf _)
    exact ⟨x * y, B.mul_mem (subset_closure (Set.mem_range_self _)) (le hy),
      by rw [map_mul, e, mul_inv_cancel_left]⟩
  · exact H.fg_iff.mpr ⟨_, rfl, Set.finite_range _⟩

open Equiv
open scoped commutatorElement

-- Independence: commutators of inertias fill the alternating group
-- while trivial in T.
lemma alternating {n : ℕ} (hn : 5 ≤ n)
    {σ : GQ →* Perm (Fin n)} (surj : Function.Surjective σ)
    {p q : Nat.Primes} (hp : InertiaSwap σ p) (hq : InertiaSwap σ q)
    {U : Subgroup P} (up : inertia p ⊆ U.map a) (uq : inertia q ⊆ U.map a)
    (comm : ∀ x ∈ U, ∀ y ∈ U, a x ∈ inertia p → a y ∈ inertia q → Commute (b x) (b y)) :
    alternatingGroup (Fin n) ≤ (U ⊓ b.ker).map (σ.comp a) := by
  let J (p : Nat.Primes) := Subgroup.closure {x | x ∈ U ∧ a x ∈ inertia p}
  have le (p) : J p ≤ U := U.closure_le.mpr fun _ h => h.1
  have full (p) (up : inertia p ⊆ U.map a) (hp : InertiaSwap σ p) : (J p).map (σ.comp a) = ⊤ := by
    rw [eq_top_iff, ← Perm.closure_isSwap, closure_le]
    intro x hx
    obtain ⟨ι, g, hg, h⟩ := hp
    obtain ⟨τ, e⟩ := isConj_iff.mp (Perm.isConj_of_cycleType_eq
      ((Perm.isSwap_iff_cycleType.mp h).trans (Perm.isSwap_iff_cycleType.mp hx).symm))
    obtain ⟨z, rfl⟩ := surj τ
    have hz : z * resQ ι g * z⁻¹ ∈ inertia p :=
      ⟨_, g, hg, (resQ_pre ι z⁻¹ g).trans (by rw [inv_inv])⟩
    obtain ⟨y, hy, ey⟩ := up hz

    exact ⟨y, subset_closure ⟨hy, ey.symm ▸ hz⟩,
      by rw [MonoidHom.comp_apply, ey, map_mul, map_mul, map_inv, e]⟩
  suffices ⁅J p, J q⁆ ≤ U ⊓ b.ker by
    have h := map_mono (f := σ.comp a) this
    rw [map_commutator, full p up hp, full q uq hq] at h
    rw [← alternatingGroup.commutator_perm_eq (by simpa)]
    exact h
  refine le_inf ((commutator_le_sup _ _).trans (sup_le (le p) (le q))) ?_
  unfold J
  rw [← MonoidHom.comap_bot, ← map_le_iff_le_comap, map_commutator, le_bot_iff,
    commutator_eq_bot_iff_le_centralizer, MonoidHom.map_closure, MonoidHom.map_closure,
    centralizer_closure, closure_le]
  rintro _ ⟨x, ⟨hx, ix⟩, rfl⟩ _ ⟨y, ⟨hy, iy⟩, rfl⟩
  exact (comm x hx y hy ix iy).symm.eq

lemma match_alt {A : Type} [Finite A] {n : ℕ} (hn : Nat.card A + 2 ≤ n) (i j : A ↪ Fin n) :
    ∃ g ∈ alternatingGroup (Fin n), ∀ x, g (i x) = j x := by
  have := alternatingGroup.isMultiplyPretransitive (Fin n)
  have : MulAction.IsMultiplyPretransitive (alternatingGroup (Fin n)) (Fin n) (Nat.card A) :=
    MulAction.isMultiplyPretransitive_of_le (by rw [Nat.card_fin]; omega) (Nat.sub_le _ 2)
  let e := (Finite.equivFin A).symm.toEmbedding
  obtain ⟨g, h⟩ := this.exists_smul_eq (e.trans i) (e.trans j)
  refine ⟨g.1, g.2, fun x => ?_⟩
  obtain ⟨x, rfl⟩ := (Finite.equivFin A).symm.surjective x
  exact DFunLike.congr_fun h x

-- Trim B: match auxiliary permutations with π-action on the first few symbols,
-- using independence and high transitivity to maintain surjectivity to T.
lemma trim {B : Subgroup P} (h : Good a b S B) {n : ℕ}
    (hn : Nat.card (B.map π) + 2 ≤ n) (σ : GQ →* Perm (Fin n))
    (ho : IsOpen (SetLike.coe σ.ker))
    (alt : alternatingGroup (Fin n) ≤ ((B ⊓ S) ⊓ b.ker).map (σ.comp a)) :
    ∃ C ≤ B, Good a b S C ∧ ∀ x ∈ C, a x ∈ σ.ker → x ∈ S := by
  let A := B.map π
  have : Finite A := h.finite
  let f : B →* A := (π).subgroupMap B
  have k (x : B) : f x = 1 ↔ (x : P) ∈ S :=
    Subtype.ext_iff.trans (QuotientGroup.eq_one_iff _)
  let i := (Finite.equivFin A).toEmbedding.trans (Fin.castLEEmb (Nat.le_of_add_right_le hn))
  let φ := (σ.comp a).comp B.subtype
  let D : Subgroup B := {
    carrier := {x | ∀ z, φ x (i z) = i (f x * z)}
    one_mem' := fun z => by rw [map_one, map_one, one_mul]; rfl
    mul_mem' := fun {x y} hx hy z => by
      rw [map_mul, Perm.mul_apply, hy z, hx, map_mul f, mul_assoc]
    inv_mem' := fun {x} hx z => by
      apply (φ x).injective
      rw [hx, map_inv f, mul_inv_cancel_left, map_inv]
      exact Equiv.apply_symm_apply _ _ }
  let C := D.map B.subtype
  have le : C ≤ B := map_subtype_le D
  refine ⟨C, le, ⟨?_, ?_, h.finite.subset (map_mono le)⟩, ?_⟩

  · refine isOpen_of_mem_nhds _ (Filter.mem_of_superset ((h.big.inter ho).mem_nhds
      ⟨one_mem _, one_mem _⟩) ?_)
    rintro _ ⟨⟨x, ⟨hx, sx⟩, rfl⟩, ex⟩
    let y : B := ⟨x, hx⟩
    refine ⟨x, ⟨⟨y, fun z => ?_, rfl⟩, sx⟩, rfl⟩
    rw [show φ y = 1 from ex, (k y).mpr sx, one_mul]; rfl
  · intro t
    obtain ⟨x, hx, rfl⟩ := h.full t
    let u : B := ⟨x, hx⟩
    obtain ⟨g, hg, hg'⟩ := match_alt hn (i.trans (φ u).toEmbedding)
      ((Equiv.mulLeft (f u)).toEmbedding.trans i)
    obtain ⟨y, ⟨⟨hy, sy⟩, ey⟩, e⟩ := alt hg
    let v : B := ⟨y, hy⟩
    refine ⟨y * x, ⟨v * u, fun z => ?_, rfl⟩, by rw [map_mul, show b y = 1 from ey, one_mul]⟩
    rw [map_mul, map_mul f, (k v).mpr sy, one_mul, show φ v = g from e]
    exact hg' z
  · rintro _ ⟨x, hx, rfl⟩ sx
    apply (k x).mp
    apply i.injective
    simpa only [show φ x = 1 from sx, mul_one, Perm.one_apply] using (hx 1).symm

lemma bound (U : Subgroup GQ) (ho : IsOpen (SetLike.coe U)) :
    ∃ d : ℕ, ∀ p : Nat.Primes, d < p.val → inertia p ⊆ U := by
  have h := (Filter.mem_cofinite.mp (eventually_resQ_mem (ho.mem_nhds U.one_mem)))
  obtain ⟨d, hd⟩ := (h.image Subtype.val).bddAbove
  refine ⟨d, fun p hp => ?_⟩
  rintro _ ⟨ι, x, hx, rfl⟩
  by_contra hn
  exact hp.not_ge (hd ⟨p, fun e => hn (e ι x hx), rfl⟩)

-- Trim using an auxiliary extension unramified at primes ≤ e
-- and totally real.
lemma step (aux : AuxSym) (h : Data a b S) {B : Subgroup P} (hB : Good a b S B)
    (e : ℕ) :
    ∃ C ≤ B, Good a b S C ∧
      ∃ U : Subgroup GQ, IsOpen (SetLike.coe U) ∧
        (∀ g, archConj g ∈ U) ∧ (∀ p : Nat.Primes, p.val ≤ e → inertia p ⊆ U) ∧
        ∀ x ∈ C, a x ∈ U → x ∈ S := by
  obtain ⟨c, hc⟩ := bound _ hB.big
  obtain ⟨d, hd⟩ := h.comm
  obtain ⟨n, hn, σ, surj, ho, arch, small, p, q, hp, hq, ne, sw, sw'⟩ :=
    aux (max (max c d) (max e (max 5 (Nat.card (B.map π) + 2))))
  obtain ⟨C, le, hC, spec⟩ := trim hB (by omega) σ ho (alternating (by omega)
    surj sw sw' (hc p (by omega)) (hc q (by omega))
    (fun x hx y hy => hd p q (by omega) (by omega) ne x hx.2 y hy.2))

  refine ⟨C, le, hC, σ.ker, ho, ?_, ?_, spec⟩
  · intro g
    simp [MonoidHom.mem_ker, archConj, arch]
  · rintro ℓ hℓ _ ⟨ι, x, hx, rfl⟩
    exact small ℓ (by omega) ι x hx

@[expose] public def LocalElement (x : GQ) : Prop :=
  x = 1 ∨ (∃ g, x = archConj g) ∨ ∃ p, x ∈ inertia p

/-- Patch: choose a subgroup surjecting onto the target, with
the elements above inertia (or complex conjugation) constrained to lie in S. -/
public theorem patch (aux : AuxSym) (h : Data a b S) :
    ∃ B : Subgroup P, IsOpen (SetLike.coe ((B ⊓ S).map a)) ∧
      (∀ t, ∃ x ∈ B, b x = t) ∧
      ∀ x ∈ B, LocalElement (a x) → x ∈ S := by
  -- Trim twice to get disjoint ramification sets.
  obtain ⟨_, hb⟩ := start h
  obtain ⟨_, -, hc, U, op, -, -, good⟩ := step aux h hb 0
  obtain ⟨d, large⟩ := bound U op
  obtain ⟨B, le, hB, V, -, arch, small, good'⟩ := step aux h hc d
  refine ⟨B, hB.big, hB.full, ?_⟩
  rintro x hx (ex | ⟨g, ex⟩ | ⟨p, hp⟩)
  · exact good' x hx (ex.symm ▸ V.one_mem)
  · exact good' x hx (ex.symm ▸ arch g)
  · rcases le_or_gt p.val d with e | e
    · exact good' x hx (small p e hp)
    · exact good x (le hx) (large p e hp)

/-- If the weak solution is a graph, produce a new graph surjecting onto the target;
the two graphs agree on an open subgroup containing the elements of inertia
of the new Galois group, as well as any complex conjugations. -/
public theorem graph (aux : AuxSym) (h : Data a b S)
    (uniq : ∀ x ∈ S, a x = 1 → x = 1) :
    ∃ (L M : IntermediateField ℚ ℂ) (_ : NumberField L) (_ : NumberField M)
      (_ : L ≤ M) (f : GK L →* P),
      (∀ x, a (f x) = x) ∧
      Function.Surjective (b ∘ f) ∧
      (∀ x : GK L, (x : GQ) ∈ GK M → f x ∈ S) ∧
      (∀ x ∈ GK L, LocalElement x → x ∈ GK M) := by
  obtain ⟨B, op, full, good⟩ := patch aux h
  have inj : Function.Injective (a.subgroupMap B) := by
    refine (injective_iff_map_eq_one _).mpr fun x hx => ?_
    have e : a x = 1 := congrArg Subtype.val hx
    exact Subtype.ext (uniq x (good x x.prop (.inl e)) e)
  let e := MulEquiv.ofBijective (a.subgroupMap B) ⟨inj, a.subgroupMap_surjective B⟩
  obtain ⟨M, _, hM⟩ := exists_GK_eq _ op
  obtain ⟨L, _, hL⟩ := exists_GK_eq _ (isOpen_mono (map_mono inf_le_left) op)
  refine ⟨L, M, inferInstance, inferInstance, (GK_le_iff _ _).mp ?_, ?_⟩
  · rw [hM, hL]; exact map_mono inf_le_left
  rw [hM, hL]

  refine ⟨B.subtype.comp e.symm.toMonoidHom, fun x => congrArg Subtype.val (e.apply_symm_apply x),
    ?_, ?_, ?_⟩
  · refine Function.Surjective.comp (g := b ∘ B.subtype) ?_ e.symm.surjective
    intro t
    obtain ⟨x, hx, rfl⟩ := full t
    exact ⟨⟨x, hx⟩, rfl⟩
  · rintro x ⟨y, ⟨hy, sy⟩, ey⟩
    change (e.symm x).val ∈ S
    rw [show x = e ⟨y, hy⟩ from Subtype.ext ey.symm, e.symm_apply_apply]
    exact sy
  · rintro _ ⟨x, hx, rfl⟩ h
    exact ⟨x, ⟨hx, good x hx h⟩, rfl⟩

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Plus.Patching
