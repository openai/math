module

public import OAI.NumberTheory.Transcendence.Deep.Et.Finite
public import OAI.NumberTheory.Transcendence.Deep.Et.Continuity
public import OAI.NumberTheory.Transcendence.Deep.Artin.EBOps
public import OAI.NumberTheory.Transcendence.Geo.Spread.Unif
import OAI.NumberTheory.Transcendence.Geo.Limit.Examples
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.FieldTheory.IsAlgClosed.Classification

/-!
# Étale finiteness (characteristic zero) via Lefschetz principle

By Artin comparison we have finiteness and extension invariance for
algebraically closed subfields of ℂ. By étale continuity we get
invariance for extensions out of countable fields. Spread-out finally
gives both conclusions for arbitrary fields.
-/

noncomputable section
open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.EtFinite

open Spread

section Towers
open Cardinal
variable (K L : Type) [Field K] [Field L] [Algebra K L]

lemma exists_complex [CharZero K] [Countable K] : Nonempty ((Sp K).pt ℂ) := by
  suffices Nonempty (K →ₐ[ℚ] ℂ) from this.map fun f => Sp.pt f.toRingHom
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℚ ℂ
  have h : ℵ₀ < #ℂ := mk_complex.symm ▸ aleph0_lt_continuum
  apply Fields.algHom_trdeg
  rw [lift_id, lift_id, ← hs.cardinalMk_eq_trdeg, ← ht.cardinalMk_eq_trdeg,
    ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht mk_le_aleph0 h]
  exact mk_le_aleph0.trans h.le

abbrev fg (i : Finset L) := IntermediateField.adjoin K (i : Set L)

@[implicit_reducible] def sub (i : Finset L) : IntermediateField K L :=
  (algebraicClosure (fg K L i) L).restrictScalars K

lemma mono_sub : Monotone (sub K L) := by
  intro i j e
  have h : fg K L i ≤ fg K L j := IntermediateField.adjoin.mono _ _ _ e
  let := (IntermediateField.inclusion h).toAlgebra
  have : IsScalarTower (fg K L i) (fg K L j) L := .of_algebraMap_eq (fun _ => rfl)
  exact fun _ hx =>
    algebraicClosure.le_restrictScalars (fg K L i) (fg K L j) L hx

instance [IsAlgClosed L] (i : Finset L) : IsAlgClosed (sub K L i) :=
  IsAlgClosure.isAlgClosed (K := algebraicClosure (fg K L i) L) (fg K L i)

instance [Countable K] (i : Finset L) : Countable (sub K L i) := by
  have h : #(fg K L i) ≤ ℵ₀ := (IntermediateField.cardinalMk_adjoin_le ..).trans
    (sup_le (sup_le mk_le_aleph0 mk_le_aleph0) le_rfl)
  refine mk_le_aleph0_iff.mp
    ((Algebra.IsAlgebraic.cardinalMk_le_max (fg K L i)
      (algebraicClosure (fg K L i) L)).trans (max_le h le_rfl))

abbrev rt := RingTower.intermediateFields _ (mono_sub K L)
abbrev tower := (rt K L).spec

instance : (rt K L).Good := by
  refine RingTower.good_intermediateFields _ _ (fun x => ⟨{x}, ?_⟩)
  let F := fg K L {x}
  have h : x ∈ F := IntermediateField.subset_adjoin K _ (by simp)
  exact (algebraicClosure F L).algebraMap_mem (⟨x, h⟩ : F)

end Towers

variable {K L : Type} [Field K] [Field L] {X Y : Scheme.{0}} {n : ℕ} [NeZero n]

section Archimedean

variable [ArtinComparison] [ZigComparison] [IsAlgClosed K]

lemma finite_arch [Cell.HBFinite] (s : (Sp K).pt ℂ)
    (f : X ⟶ Sp K) [IsSFT f] (i : ℤ) :
    Finite (Et.cohom (ZMod n) X i) := by
  let A := SFT.mk X f
  have : Finite ((Cell.single A).HB s (ZMod n) i) := Module.finite_of_finite (ZMod n)
  exact Finite.of_injective _
    ((Cell.singleB s (ZMod n) i A).symm.injective.comp (Arch.bijective_EB A s n i).injective)

lemma invariance_arch [IsAlgClosed L] (t : (Sp L).pt ℂ)
    {f : X ⟶ Sp K} [IsSFT f] {g : Y ⟶ Sp L} {u : Sp L ⟶ Sp K} {p : Y ⟶ X}
    (sq : IsPullback p g f u) : (Et.pull (ZMod n) p).Qiso := by
  have : IsSFT g := MorphismProperty.of_isPullback sq inferInstance
  let A := SFT.mk X f
  let B := SFT.mk Y g
  let s := u.pt t
  let b : SFT.Cart u B A := ⟨p, sq⟩
  let c : C(B.pt t, A.pt s) := b.an rfl
  intro i
  apply ((Arch.bijective_EB B t n i).of_comp_iff' _).mp
  have h : (Arch.EB B.π t (ZMod n) i) ∘ (Et.pull (ZMod n) p).H i =
      (Betti.pull (ZMod n) c).H i ∘ Arch.EB A.π s (ZMod n) i :=
    funext (Arch.EB_square B A p c (fun _ => rfl))
  rw [h]
  exact (Betti.pull_qiso_of_homeo c (b.isHomeomorph_an rfl) i).comp (Arch.bijective_EB A s n i)

end Archimedean

section Extension
variable [EtCoherence] [SiteTower.Continuity.{1,1,0,0,0}]

omit [NeZero n] in
lemma pass {I : Type} [Preorder I] [OrderTop I] [Stages I]
    (Z : Tower I) [Z.Good] (p : ∀ i, Z.obj i ⟶ X)
    (compat : ∀ ⦃i j⦄ (e : i ≤ j), Z.map e ≫ p i = p j)
    (h : ∀ i : Stage I, (Et.pull (ZMod n) (p i)).Qiso) :
    (Et.pull (ZMod n) (p ⊤)).Qiso := by
  intro k
  have w {i j} (e : i ≤ j) (x) :
      (Et.pull (ZMod n) (Z.map e)).H k ((Et.pull (ZMod n) (p i)).H k x)
        = (Et.pull (ZMod n) (p j)).H k x := by
    rw [← compat e, Et.pull_comp, Cx.Hom.comp_H]; rfl
  have c := Et.isHColim Z (ZMod n) k
  constructor
  · intro x y e
    obtain ⟨i⟩ := (inferInstance : Nonempty (Stage I))
    rw [← w (i := i) le_top, ← w (i := i) le_top y] at e
    obtain ⟨j, d, eq⟩ := c.eq (i := i) e
    exact (h j k).1 (by simpa only [w] using eq)
  · intro z
    obtain ⟨i, x, rfl⟩ := c.surj z
    obtain ⟨x, rfl⟩ := (h i k).2 x
    exact ⟨x, (w le_top x).symm⟩

omit [NeZero n] in
lemma pass_bc {I : Type} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    {B : Scheme.{0}} (f : X ⟶ B) [IsSFT f]
    (S : Tower (WithTop I)) [S.Good] (u : ∀ i, S.obj i ⟶ B)
    (compat : ∀ ⦃i j⦄ (e : i ≤ j), S.map e ≫ u i = u j)
    (h : ∀ i : I, (Et.pull (ZMod n) (pullback.fst f (u i))).Qiso)
    {p : Y ⟶ X} {g : Y ⟶ S.obj ⊤} (sq : IsPullback p g f (u ⊤)) :
    (Et.pull (ZMod n) p).Qiso := by
  let D (i : WithTop I) : Σ' (W : Scheme.{0}) (a : W ⟶ X) (b : W ⟶ S.obj i),
      IsPullback a b f (u i) :=
    WithTop.recTopCoe ⟨_, p, g, sq⟩ (fun _ => ⟨_, _, _, .of_hasPullback ..⟩) i
  have nat : S.Natural (Tower.const _ B) u :=
    fun _ _ e => (compat e).trans (Category.comp_id _).symm
  let Z := Tower.ofPullback (Tower.cartesian_const f).natural nat (fun i => (D i).2.2.2)
  have sft (i) : IsSFT (D i).2.2.1 :=
    MorphismProperty.of_isPullback (D i).2.2.2 inferInstance
  have : Z.Good := ((Tower.cartesian_const f).ofPullback nat
      (fun i => (D i).2.2.2)).good_of_qcqs
    (fun _ => inferInstance) (fun _ => inferInstance)
  refine pass Z (fun i => (D i).2.1)
    (fun _ _ e => (Tower.pbMap_fst (Tower.cartesian_const f).natural nat
      (fun i => (D i).2.2.2) e).trans (Category.comp_id _)) ?_
  rintro ⟨i, hi⟩
  lift i to I using hi
  exact h i

variable [ArtinComparison] [ZigComparison]

lemma invariance_small [IsAlgClosed K] [Countable K] [CharZero K] [IsAlgClosed L]
    {f : X ⟶ Sp K} [IsSFT f] {g : Y ⟶ Sp L} {u : Sp L ⟶ Sp K} {p : Y ⟶ X}
    (sq : IsPullback p g f u) :
    (Et.pull (ZMod n) p).Qiso := by
  classical
  let := (Sp.pre u).toAlgebra
  let S := tower K L
  let b : S.obj ⊥ ⟶ Sp K := Sp.map (algebraMap K (sub K L ∅))
  have e : S.map (bot_le (a := ⊤)) ≫ b = u := by
    change Sp.map (sub K L ∅).val.toRingHom ≫ Sp.map _ = _
    rw [← Sp.map_comp]
    exact Sp.map_pre u
  refine pass_bc f S (fun _ => S.map bot_le ≫ b)
    (fun _ _ h => S.map_comp_assoc bot_le h _) ?_ (g := g) (by rwa [e])
  intro i
  have : CharZero (sub K L i) := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨t⟩ := exists_complex (sub K L i)
  exact invariance_arch t (.of_hasPullback ..)

end Extension

variable [BasicFacts.{0}]

lemma small_model [IsAlgClosed K] [CharZero K] (f : X ⟶ Sp K) [IsSFT f] :
    ∃ (k : Type) (_ : Field k) (_ : Countable k) (_ : CharZero k) (_ : IsAlgClosed k)
      (V : SchFT k) (p : X ⟶ V.X) (u : Sp K ⟶ Sp k), IsPullback p f V.π u := by
  classical
  have fp : IsFP f := .mk
  obtain ⟨i, W, ⟨U⟩⟩ := (spread_obj (tower ℚ K) (SFT.mk X f : SchFT K) fp).exists
  let k := sub ℚ K i
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ k).injective
  exact ⟨k, _, inferInstance, inferInstance, inferInstance, W.val ⊥, _, _,
    (U.cart (bot_le (a := ⊤))).pb⟩

public theorem assemblyStep [EtCoherence] [SiteTower.Continuity.{1,1,0,0,0}]
    [ArtinComparison] [ZigComparison] [Cell.HBFinite] : EtFinite where
  finite f := by
    intro _ m _ i
    obtain ⟨k, _, _, _, _, V, p, u, sq⟩ := small_model f
    obtain ⟨s⟩ := exists_complex k
    have := finite_arch (n := m) s V.π i
    exact Finite.of_surjective _ (invariance_small sq i).surjective
  invariance {K L} _ _ _ _ _ {X Y f} _ {g u p} sq m _ := by
    obtain ⟨k, _, _, _, _, V, a, v, pb⟩ := small_model f
    have h := invariance_small (n := m) (sq.paste_horiz pb)
    rw [Et.pull_comp] at h
    intro i
    apply (Function.Bijective.of_comp_iff _ (invariance_small (n := m) pb i)).mp
    simpa [Cx.Hom.comp_H] using h i

end OAI.NumberTheory.Transcendence.EtFinite
