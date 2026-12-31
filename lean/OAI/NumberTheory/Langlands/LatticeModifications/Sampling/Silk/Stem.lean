module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Silk.Petal
public import OAI.AlgebraicGeometry.Langlands.Affinoid.Ringlet
import OAI.AlgebraicGeometry.Langlands.Affinoid.MonicRoot
import OAI.AlgebraicGeometry.Langlands.FiniteModel
import OAI.AlgebraicGeometry.Langlands.Berk.FiniteFiber

/-!
# Shell as a glass cover
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands.Affinoid

namespace Silk

open AlgebraicGeometry.Langlands
open Shell

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] {r : ℕ}
variable {S : Shell r K} {d : Vec r ℝ} {a : Vec r K} {D : Detector r K}


structure Stem (S : Shell r K) (P : Polybox K (Fin r)) where
  ok (x) : P.Mem x → InShell S.Ω x
  R : AffinoidAlg K
  f : P.A →ₐ[K] R
  t : R
  glass : Glass f S.eqn.natDegree
  root (x : R →ₐ[K] K) : S.eqn.val ⟨x ∘ f ∘ P.X,x t⟩ = 0
  lifts (y : P.A →ₐ[K] K) (b : K) (h : S.eqn.val ⟨y ∘ P.X,b⟩ = 0) :
    ∃! x : R →ₐ[K] K, x.comp f = y ∧ x t = b

variable {P : Polybox K (Fin r)}

open Polynomial

private lemma substitute (g : InRoot r K) (x : P.A →ₐ[K] K) (t) :
    g.val ⟨x ∘ P.X,t⟩ =
      (g.map (MvPolynomial.aeval P.X).toRingHom).eval₂ x.toRingHom t := by
  rw [eval₂_map]
  have w : MvPolynomial.eval (x ∘ P.X) =
      x.toRingHom.comp (MvPolynomial.aeval P.X).toRingHom :=
    DFunLike.ext _ _ fun p => by
      rw [← MvPolynomial.aeval_eq_eval]
      exact DFunLike.congr_fun (MvPolynomial.comp_aeval P.X x).symm p
  rw [← w,← eval_map]
  rfl


private lemma paint {R : Type} [CommRing R] [Algebra K R]
    (g : InRoot r K) (f : P.A →ₐ[K] R) (x : R →ₐ[K] K) (t : R) :
    g.val ⟨x ∘ f ∘ P.X,x t⟩ =
      x ((g.map (MvPolynomial.aeval P.X).toRingHom).eval₂ f.toRingHom t) := by
  refine (substitute g (x.comp f) _).trans ?_
  rw [← eval_map]
  change eval (x.toRingHom t) (map (x.toRingHom.comp f.toRingHom) _) = _
  rw [← map_map,eval_map_apply,eval_map]
  rfl

lemma stem (h : S.Good) (ok : ∀ x, P.Mem x → InShell S.Ω x) :
    Nonempty (Stem S P) := by
  classical
  have := P.nontrivial
  let p := S.eqn.map (MvPolynomial.aeval P.X).toRingHom
  let f := AdjoinRoot.ofAlgHom K p
  let t := AdjoinRoot.root p
  have hd : Degree f S.eqn.natDegree := by
    change Degree (IsScalarTower.toAlgHom ..) _
    rw [degree_toAlgHom,← h.monic.natDegree_map (MvPolynomial.aeval P.X).toRingHom]
    simpa using! DegreeAlg.of_basis (AdjoinRoot.powerBasis' (g := p) (h.monic.map _)).basis
  have l (y : P.A →ₐ[K] K) (b : K) (hh : S.eqn.val ⟨y ∘ P.X,b⟩ = 0) :
      ∃! x : AdjoinRoot p →ₐ[K] K, x.comp f = y ∧ x t = b := by
    rw [substitute] at hh
    let x := AdjoinRoot.liftAlgHom p y b hh
    have h₁ : x.comp f = y := DFunLike.ext _ _ (AdjoinRoot.liftAlgHom_of p y b hh)
    have h₂ : x t = b := AdjoinRoot.liftAlgHom_root ..
    refine ⟨x, ⟨h₁,h₂⟩, ?_⟩
    rintro z ⟨hz,hz'⟩
    have : z.toRingHom = x.toRingHom := by
      apply AdjoinRoot.ringHom_ext
      · exact congrArg AlgHom.toRingHom (hz.trans h₁.symm)
      · exact hz'.trans h₂.symm
    have e := DFunLike.congr_fun this
    exact DFunLike.ext _ _ e

  have card (y : P.A →ₐ[K] K) : Nat.card (PtFiber f y) = S.eqn.natDegree := by
    apply le_antisymm (hd.card_ptFiber_le y)
    have := hd.finite_ptFiber y
    let q := S.eqn.fiber (y ∘ P.X)
    let s := q.roots.toFinset
    have sep : q.Separable := h.sep _ (ok _ (P.mem y))
    have hs : s.card = S.eqn.natDegree :=
      (Multiset.toFinset_card_of_nodup (nodup_roots sep)).trans
        ((IsAlgClosed.splits q).natDegree_eq_card_roots.symm.trans (h.monic.natDegree_map _))
    choose x hx he using fun b : s => (l y b (isRoot_of_mem_roots (Multiset.mem_toFinset.mp b.property))).exists
    rw [←hs,← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    apply Nat.card_le_card_of_injective (fun b => ⟨x b,hx b⟩)
    intro a b hab
    exact Subtype.ext ((he a).symm.trans ((congrArg (fun z : PtFiber f y => z.val t) hab).trans (he b)))
  let M := AffinoidModel.ofFinite f hd.finite
  let := M.normed
  let := M.alg
  have := M.ultra
  have := M.complete
  have := M.aff
  refine ⟨⟨ok, .of K (AdjoinRoot p), f,t,⟨hd,card⟩,?_,l⟩⟩

  intro x
  rw [paint]
  exact (congrArg x (AdjoinRoot.eval₂_root p)).trans (map_zero _)

namespace Stem
variable (B : Stem S P)

def Y : Vec r B.R := B.f ∘ P.X

def node (x : B.R →ₐ[K] K) : Node r K := ⟨x ∘ B.Y,x B.t⟩

lemma injective : Function.Injective B.node := by
  intro x z e
  obtain ⟨hy,ht⟩ := Node.mk.inj e
  exact (B.lifts (z.comp B.f) (z B.t) (B.root z)).unique
    ⟨P.hom_ext (fun i => congrFun hy i),ht⟩ ⟨rfl,rfl⟩

lemma surj {x} (hx : S.Has x) (hm : P.Mem x.y) : ∃ z, B.node z = x := by
  obtain ⟨z,hz,ht⟩ := (B.lifts (P.eval x.y hm) x.t
    (by rw [show P.eval _ hm ∘ P.X = _ from P.coord_eval ..]; exact hx.2.1)).exists
  exact ⟨z,by unfold node; rw [ht,
    show z ∘ B.Y = x.y from (congrArg P.coord hz).trans (P.coord_eval ..)]⟩

def flag (g : InRoot r K) : B.R :=
  (g.map (MvPolynomial.aeval P.X).toRingHom).eval₂ B.f.toRingHom B.t

def Retains (y : Berk B.R) : Prop :=
  ∀ i : S.tests, y (B.flag i.val.1) < y (B.flag i.val.2)

lemma has_iff (z : B.R →ₐ[K] K) : S.Has (B.node z) ↔ B.Retains (Berk.pt z) := by
  have ok := B.ok _ (P.mem (z.comp B.f))
  unfold Has
  rw [and_iff_right (show InShell _ (B.node z).y from ok),
    and_iff_right (show S.eqn.val (B.node z) = 0 from B.root z)]
  simp only [node,Y,paint]
  exact ⟨fun h i => h _ i.property,fun h i hi => h ⟨i,hi⟩⟩

open Set Filter

def fiber (q : Vec r ℝ) : Set (Berk B.R) := {y | y ∘ B.Y = q}

structure Spray (a : Vec r K) where
  J : Type
  [fin : Fintype J]
  y : J → Berk B.R
  piece (j) : Ingress (K := K) B.Y (y j)
  curl (j) : Ringlet B.f (piece j) a
  keep (j) : ∀ z ∈ (piece j).U, B.Retains z
  uniq (z) (i j : J) : z ∈ (piece i).U → z ∈ (piece j).U → i = j
  surround (z : Berk B.R) : z ∘ B.Y = sizes a → B.Retains z → ∃ i, z ∈ (piece i).U

attribute [instance] Spray.fin

lemma sprays (p : ℕ) [Fact p.Prime] [CharP K p] (stab : Stability.ValueThm)
    {q : Vec r ℝ} (hr : WildRadii K q) (hP : Inside P q) :
    ∀ᶠ s in nhds q, ∀ a, sizes a = s → Nonempty (B.Spray a) := by
  classical
  have hf : (B.fiber q).Finite := by
    rcases (B.fiber q).eq_empty_or_nonempty with h|⟨y,hy⟩
    · rw [h]; exact finite_empty
    exact (Berk.fiber_finite _ B.glass.degree.finite (Berk.map B.f y)).subset
      (fun z hz => hr.unique (x := Berk.map B.f z) hz hy)
  obtain ⟨U,hu,hdis⟩ := hf.t2_separation

  let J := {y : B.fiber q // B.Retains y.val}
  let := hf.fintype
  have wr (y : B.fiber q) : WildRadii K (y.val ∘ B.Y) :=
    by rw [show _ = _ from y.property]; exact hr
  have ret (y : B.fiber q) : ∀ᶠ z in nhds y.val, B.Retains z ↔ B.Retains y.val := by
    filter_upwards [eventually_all.mpr (fun i : S.tests =>
      B.glass.compare p stab hP.1 (wr y) (B.flag i.val.1) (B.flag i.val.2))]
      with _ hz using forall_congr' hz
  choose I hI using fun j : J =>
    B.glass.ingress p stab hP.1 (wr j.val)
      (inter_mem ((hu j.val.val).2.mem_nhds (hu _).1) (ret j.val))
  let C := {z : Berk B.R | B.Retains z → ∃ i : J, z ∈ (I i).U}
  have hc (y) (hy : y ∈ B.fiber q) : C ∈ nhds y := by
    by_cases h : B.Retains y
    · let j : J := ⟨⟨y,hy⟩,h⟩
      exact mem_of_superset (I j).near (fun _ hz _ => ⟨j,hz⟩)
    · exact mem_of_superset (ret ⟨y,hy⟩) (fun _ hz hr => (h (hz.mp hr)).elim)
  obtain ⟨V,hv,hC⟩ := surround (f := fun y : Berk B.R => y ∘ B.Y) (y := q)
    (continuous_pi fun _ => Berk.continuous_eval _) hc

  have curl (j : J) : ∀ᶠ s in nhds q, ∀ a, sizes a = s → P.Mem a → (∀ i, a i ≠ 0) →
      Nonempty (Ringlet B.f (I j) a) := by
    have h := B.glass.ringlet (I j) (wr j.val).1
    rw [show j.val.val ∘ B.f ∘ P.X = q from j.val.property] at h
    exact h
  filter_upwards [hv,hP.2,eventually_all.mpr curl] with s hv hm hh a ha
  subst s
  refine ⟨⟨J,(fun j => j.val.val),I,fun j => (hh j a rfl hm
    (fun i => norm_pos_iff.mp ((norm_pos_iff.mpr (hP.1 i)).trans_le (hm i).1))).some,
    fun j _ hz => (hI j hz).2.mpr j.property,
    ?_,fun z hz => hC (show z ∘ B.Y ∈ V from hz.symm ▸ hv)⟩⟩
  intro z i j hi hj
  apply Subtype.ext
  apply Subtype.ext
  by_contra he
  exact Set.disjoint_left.mp (hdis i.val.property j.val.property he)
    (hI i hi).1 (hI j hj).1

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Silk.Stem
