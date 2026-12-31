module

public import OAI.NumberTheory.Langlands.LatticeModifications.ScaleScreen
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Tally

/-!
# Exact step replay for continuous readings

In particular every finite price reading of the usual kinds in question
can be carried out simultaneously and exactly in the finite theory.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Wall.WT
open _root_.Filter _root_.Topology

/-- A dense linear subspace can approximate with finitely many exact
moments. -/
lemma exact_approx {X Y Z : Type*} [AddCommGroup Y] [Module ℂ Y]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {f : Y →ₗ[ℂ] X} (d : DenseRange f) (q : X →L[ℂ] Z)
    (x : X) {p : X → Prop} (h : ∀ᶠ x' in 𝓝 x, p x') :
    ∃ y, p (f y) ∧ q (f y) = q x := by
  let l := q.toLinearMap ∘ₗ f
  obtain ⟨r,e⟩ := l.rangeRestrict.exists_rightInverse_of_surjective
    l.range_rangeRestrict
  obtain ⟨s,g⟩ := r.exists_extend
  let H := (f ∘ₗ s).toContinuousLinearMap
  have rep : ∀ z, q (H (q z)) = q z := fun z => by
    refine d.induction_on z (isClosed_eq (by fun_prop) q.continuous) fun y => ?_
    have t := LinearMap.congr_fun (show _ = r from g) (l.rangeRestrict y)
    change s (l.rangeRestrict y) = _ at t
    change q (f (s (l.rangeRestrict y))) = _
    rw [t]
    exact congrArg Subtype.val (LinearMap.congr_fun e (l.rangeRestrict y))
  have c : Continuous (fun z => z + H (q (x-z))) := by fun_prop
  obtain ⟨v,hv,o,n⟩ := mem_nhds_iff.mp h
  obtain ⟨y,i⟩ := d.exists_mem_open (o.preimage c) ⟨x,by simpa using n⟩
  refine ⟨y + s (q (x-f y)),?_⟩
  rw [map_add]
  change p (f y + H _) ∧ q (f y + H _) = _
  refine ⟨hv i,?_⟩
  rw [map_add,rep,map_sub,add_sub_cancel]

/-- Test convergence with **exact** fees. The basis puts any finite set of
criteria on the occurrence. -/
def tests {ι X : Type*} (g : ι → X → Prop) : Filter X where
  sets := {s | ∃ t : Finset ι, ∀ x, (∀ i ∈ t, g i x) → x ∈ s}
  univ_sets := ⟨∅,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro s t ⟨w,e⟩ h; exact ⟨w,fun x i => h (e x i)⟩
  inter_sets := by
    classical
    rintro s t ⟨w,e⟩ ⟨v,i⟩
    exact ⟨w ∪ v,fun x h =>
      ⟨e x fun _ r => h _ (Finset.mem_union_left _ r),
        i x fun _ r => h _ (Finset.mem_union_right _ r)⟩⟩

lemma test {ι X : Type*} (g : ι → X → Prop) (i : ι) :
    ∀ᶠ x in tests g, g i x :=
  ⟨{i},fun _ h => h i (Finset.mem_singleton_self i)⟩

lemma test_tendsto {ι X Y : Type*} {g : ι → X → Prop}
    {l : Filter Y} {f : Y → X}
    (h : ∀ i, ∀ᶠ y in l, g i (f y)) :
    Tendsto f l (tests g) := by
  rintro s ⟨t,e⟩
  filter_upwards [eventually_all.mpr fun i : t => h i] with y r
  exact e _ fun i m => r ⟨i,m⟩

open Plaques
variable {R : Roster} {D : Setting R} (C : Canvas D)

/-- Step replays even at one coefficient. -/
def onRewind (x : C.space) : Filter D.plaques.simple :=
  comap C.embark (𝓝 x) ⊓
    tests fun L : C.space →L[ℂ] ℂ => fun y => L (C.embark y) = L x

lemma rewind_exact (x : C.space) (L : C.space →L[ℂ] ℂ) :
    ∀ᶠ y in onRewind C x, L (C.embark y) = L x := by
  apply mem_inf_of_right
  exact test _ L

lemma rewind_tendsto (x : C.space) :
    Tendsto C.embark (onRewind C x) (𝓝 x) :=
  tendsto_comap.mono_left inf_le_left

lemma rewind_neBot (x : C.space) : (onRewind C x).NeBot := by
  constructor
  rw [Ne,← Filter.empty_mem_iff_bot]
  rintro ⟨s,⟨p,hp,sub⟩,t,⟨w,e⟩,empty⟩
  obtain ⟨y,i,j⟩ := exact_approx C.embark_dense
    (ContinuousLinearMap.pi fun L : w => L.val) x hp
  have m : y ∈ s ∩ t := ⟨sub i,e y fun L m => congrFun j ⟨L,m⟩⟩
  rw [← empty] at m
  exact m

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT

namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.WT

open _root_.Filter _root_.Topology AG Space
variable {R : Roster} {D : Setting R} {w : List (Step R.n R.E)}
    [ChowBM R.k] [Biv (Space R.k)] [MarkProper R.p R.k R.n R.E]
    [AG.Good (pt R.k)] [ChowPointAPI R.k] [ProperCancel (Space R.k)]
    (C : Canvas D)

def boardVia (w : List (Step R.n R.E)) :
    MarkCH.Family D.stepRep w (MarkCH C.rep w) where
  app _ :=
    { toFun := fun x => MarkCH.inject C.rep x ∘ₗ C.embark
      map_zero' := by rw [map_zero]; rfl
      map_add' := fun _ _ => by rw [map_add]; rfl }
  expand h x := congrArg (· ∘ₗ C.embark) (MarkCH.inject_expand C.rep h x)
  translate h x y := MarkCH.inject_translate C.rep h x (C.embark y)

/-- Moving from step weights to C. -/
def boardStep : MarkCH D.stepRep w →ₗ[ℂ] MarkCH C.rep w :=
  (boardVia C w).lift

lemma boardStep_inject {a} (x : Op (bounded R.p R.k R.σ w a).toPt) (y) :
    boardStep C (MarkCH.inject D.stepRep x y) = MarkCH.inject C.rep x (C.embark y) :=
  (boardVia C w).lift_inject x y

def ListensTo (L : MarkCH C.rep w →ₗ[ℂ] ℂ) :=
  ∀ {a} (x : Op (bounded R.p R.k R.σ w a).toPt),
    Continuous (fun y => L (MarkCH.inject C.rep x y))

/-- Step samples replay any finite set of continuous readings **exactly**.
We use a filter so one can accumulate finitely many simultaneous requests
on equal footing. See `replay_neBot` and `rewind_replay` (in particular
we can do this even with steps very close in the coefficients). -/
def replay (x : MarkCH C.rep w) : Filter (MarkCH D.stepRep w) :=
  tests fun L : {L : MarkCH C.rep w →ₗ[ℂ] ℂ // ListensTo C L} =>
    fun z => L.1 (boardStep C z) = L.1 x

lemma replayed (x : MarkCH C.rep w)
    (L : MarkCH C.rep w →ₗ[ℂ] ℂ) (h : ListensTo C L) :
    ∀ᶠ z in replay C x, L (boardStep C z) = L x :=
  test (fun L : {L : MarkCH C.rep w →ₗ[ℂ] ℂ // ListensTo C L} =>
    fun z => L.1 (boardStep C z) = L.1 x) ⟨L,h⟩

lemma replay_tendsto {ι : Type*} {ℓ : Filter ι} {f : ι → MarkCH D.stepRep w}
    (x : MarkCH C.rep w)
    (h : ∀ L, ListensTo C L → ∀ᶠ i in ℓ, L (boardStep C (f i)) = L x) :
    Tendsto f ℓ (replay C x) :=
  test_tendsto fun L => h _ L.2

lemma rewind_replay {a} (W : Op (bounded R.p R.k R.σ w a).toPt) (x) :
    Tendsto (MarkCH.inject D.stepRep W) (onRewind C x)
      (replay C (MarkCH.inject C.rep W x)) := by
  apply replay_tendsto
  intro L h
  simp_rw [boardStep_inject]
  exact rewind_exact C x ⟨L ∘ₗ MarkCH.inject C.rep W,h W⟩

lemma replay_zero :
    Tendsto (fun _ : Unit => 0) (pure ()) (replay (w:=w) C 0) :=
  replay_tendsto C _ fun _ _ => .of_forall fun _ => by rw [map_zero]

lemma replay_add (x y : MarkCH C.rep w) :
    Tendsto (fun p => p.1 + p.2) (replay C x ×ˢ replay C y) (replay C (x+y)) := by
  apply replay_tendsto
  intro L h
  filter_upwards [(replayed C x L h).prod_mk (replayed C y L h)] with p hp
  rw [map_add,map_add,hp.1,hp.2,map_add]

lemma replay_smul (a : ℂ) (x : MarkCH C.rep w) :
    Tendsto (fun z => a • z) (replay C x) (replay C (a • x)) := by
  apply replay_tendsto
  intro L h
  filter_upwards [replayed C x L h] with z hz
  rw [map_smul,map_smul,hz,map_smul]

theorem replay_neBot (x : MarkCH C.rep w) : (replay C x).NeBot := by
  let G : Submodule ℂ (MarkCH C.rep w) :=
    { carrier := {x | (replay C x).NeBot}
      zero_mem' := (replay_zero C).neBot
      add_mem' := fun {x y} hx hy => by
        change (replay C x).NeBot at hx
        change (replay C y).NeBot at hy
        exact (replay_add C x y).neBot
      smul_mem' := fun a x hx => by
        change (replay C x).NeBot at hx
        exact (replay_smul C a x).neBot }
  suffices h : G.mkQ = 0 from (show x ∈ G from
    (Submodule.Quotient.mk_eq_zero G).mp (LinearMap.congr_fun h x))
  refine MarkCH.inject_ext _ fun _ W y => (Submodule.Quotient.mk_eq_zero G).mpr ?_
  have := rewind_neBot C y
  exact (rewind_replay C W y).neBot

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT

namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.WT

open _root_.Filter _root_.Topology AG Space
variable {R : Roster} {D : Setting R} {w : List (Step R.n R.E)}
    [ChowBM R.k] [Biv (Space R.k)] [MarkProper R.p R.k R.n R.E]
    [AG.Good (pt R.k)] [ChowPointAPI R.k] [ProperCancel (Space R.k)]
    (C : Canvas D)

lemma replay_finite {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℂ F] [T2Space F]
    [FiniteDimensional ℂ F]
    (L : MarkCH C.rep w →ₗ[ℂ] F)
    (h : ∀ {a} (x : Op (bounded R.p R.k R.σ w a).toPt),
      Continuous (fun y => L (MarkCH.inject C.rep x y)))
    (x) :
    ∀ᶠ z in replay C x, L (boardStep C z) = L x := by
  let B := Module.finBasis ℂ F
  filter_upwards [eventually_all.mpr fun i =>
    replayed C x (B.coord i ∘ₗ L) (fun y =>
      (B.coord i).continuous_of_finiteDimensional.comp (h y))] with z e
  exact B.repr.injective (Finsupp.ext e)

open Euler MvPolynomial
open scoped CoeffNorm

lemma replay_poly {σ : Type} [Finite σ] (d : ℕ)
    (L : MarkCH C.rep w →ₗ[ℂ] MvPolynomial σ ℂ)
    (h : ∀ {a} (x : Op (bounded R.p R.k R.σ w a).toPt),
      Continuous (fun y => L (MarkCH.inject C.rep x y)))
    (degree : ∀ z, (L z).totalDegree ≤ d)
    (x) :
    ∀ᶠ z in replay C x, L (boardStep C z) = L x := by
  let F := L.codRestrict (restrictTotalDegree σ ℂ d) (fun z =>
    (mem_restrictTotalDegree ..).mpr (degree z))
  filter_upwards [replay_finite C F (fun y => (h y).subtype_mk _) x] with _ e
  exact congrArg Subtype.val e

/-- Any matching operation on the marked input, induced by a compatible
change of bounded pattern, transports step replays exactly.
This includes rotations and recuts both ways whenever transported marks
have been given on generators. -/
theorem map_replay {w' : List (Step R.n R.E)}
    (L : MarkCH D.stepRep w →ₗ[ℂ] MarkCH D.stepRep w')
    (M : MarkCH C.rep w →ₗ[ℂ] MarkCH C.rep w')
    (h : ∀ {a} (x : Op (bounded R.p R.k R.σ w a).toPt),
      ∃ (a' : ℕ) (x' : Op (bounded R.p R.k R.σ w' a').toPt),
        (∀ y, L (MarkCH.inject D.stepRep x y) = MarkCH.inject D.stepRep x' y) ∧
        (∀ y, M (MarkCH.inject C.rep x y) = MarkCH.inject C.rep x' y))
    (x) :
    Tendsto L (replay C x) (replay C (M x)) := by
  have sq (z) : boardStep C (L z) = M (boardStep C z) := by
    suffices e : boardStep C ∘ₗ L = M ∘ₗ boardStep C from LinearMap.congr_fun e z
    refine MarkCH.inject_ext _ fun _ X y => ?_
    obtain ⟨_,_,l,m⟩ := h X
    rw [LinearMap.comp_apply,LinearMap.comp_apply,l,boardStep_inject,boardStep_inject,m]
  apply replay_tendsto
  intro F g
  simp_rw [sq]
  refine replayed C x (F ∘ₗ M) ?_
  intro a X
  obtain ⟨_,_,_,m⟩ := h X
  simp_rw [LinearMap.comp_apply,m]
  exact g _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT
