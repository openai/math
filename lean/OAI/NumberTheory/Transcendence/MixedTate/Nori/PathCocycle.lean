module

public import Mathlib.Topology.Subpath
public import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Real

/-!
# Path cocycles and development

Basic lemmas to integrate multivalued functions by their path differences,
and to exponentiate. Homotopy invariance allows computing local
representatives using convenient paths.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate
open Set Filter Topology
open scoped unitInterval

variable {X Y A B : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [AddCommGroup A] [AddCommGroup B]

variable (X A) in
/-- An additive function on paths (up to homotopy). -/
structure PathCocycle where
  eval {x y : X} (p : Path x y) : A
  trans {x y z : X} (p : Path x y) (q : Path y z) :
    eval (p.trans q) = eval p + eval q
  homotopy {x y : X} {p q : Path x y} : p.Homotopic q → eval p = eval q

namespace PathCocycle
variable (c : PathCocycle X A) {x y : X}

lemma cast (p : Path x y) {x' y'} (hx : x' = x) (hy : y' = y) :
    c.eval (p.cast hx hy) = c.eval p := by subst x' y'; rfl

lemma congr {p : Path x y} {x' y' : X} {q : Path x' y'} (h : ∀ t, p t = q t) :
    c.eval p = c.eval q := by
  have : x = x' := by simpa using h 0
  have : y = y' := by simpa using h 1
  subst x y
  exact congrArg _ (by ext t; exact h t)


@[simp] lemma refl (x : X) : c.eval (Path.refl x) = 0 := by
  have h := c.trans (.refl x) (.refl x)
  rw [c.homotopy (.trans_refl _)] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

@[simp] lemma symm (p : Path x y) : c.eval p.symm = -c.eval p := by
  apply neg_eq_of_add_eq_zero_right _ |>.symm
  rw [← c.trans, c.homotopy (.trans_symm p), refl]

lemma subpath (p : Path x y) (t u : I) :
    c.eval (p.subpath t u) = c.eval (p.subpath 0 u) - c.eval (p.subpath 0 t) := by
  rw [eq_sub_iff_add_eq, add_comm, ← trans]
  exact c.homotopy ⟨.subpathTransSubpath ..⟩

def pull (f : C(Y,X)) : PathCocycle Y A where
  eval p := c.eval (p.map f.continuous)
  trans p q := by rw [Path.map_trans, trans]
  homotopy h := c.homotopy (h.map f)

def map (f : A →+ B) : PathCocycle X B where
  eval p := f (c.eval p)
  trans p q := by rw [trans, map_add]
  homotopy h := congrArg f (c.homotopy h)

def prod (d : PathCocycle X B) : PathCocycle X (A × B) where
  eval p := (c.eval p, d.eval p)
  trans _ _ := Prod.ext (c.trans ..) (d.trans ..)
  homotopy h := Prod.ext (c.homotopy h) (d.homotopy h)

def pi {ι : Type*} (c : ι → PathCocycle X A) : PathCocycle X (ι → A) where
  eval p i := (c i).eval p
  trans _ _ := funext fun i => (c i).trans ..
  homotopy h := funext fun i => (c i).homotopy h

/-- Development (primitive). -/
def Develops (f : X → A) : Prop :=
  ∀ ⦃x y⦄ (p : Path x y), c.eval p = f y - f x

theorem exists_develops [PathConnectedSpace X] (o : X) (h : ∀ p : Path o o, c.eval p = 0) :
    ∃ f, c.Develops f ∧ f o = 0 := by
  let q := PathConnectedSpace.somePath o
  refine ⟨fun x => c.eval (q x), ?_, h _⟩
  intro x y p
  have e := h (((q x).trans p).trans (q y).symm)
  rw [trans, trans, symm, ← sub_eq_add_neg, sub_eq_zero] at e
  exact eq_sub_of_add_eq' e

namespace Develops

variable {c} {f g : X → A}

theorem unique [PathConnectedSpace X] (hf : c.Develops f) (hg : c.Develops g) (o : X)
    (e : f o = g o) : f = g := by
  funext x
  have k := (hf (PathConnectedSpace.somePath o x)).symm.trans (hg _)
  rw [e] at k
  exact sub_left_inj.mp k

theorem pull (hf : c.Develops f) (g : C(Y,X)) :
    (c.pull g).Develops (fun y => f (g y)) :=
  fun _ _ _ => hf _

theorem map (hf : c.Develops f) (g : A →+ B) :
    (c.map g).Develops (fun x => g (f x)) :=
  fun _ _ p => (congrArg g (hf p)).trans (map_sub ..)

end Develops


variable [TopologicalSpace A] [TopologicalSpace B]

/-- Small increments along short paths. -/
def SmallAt (x : X) : Prop :=
  ∀ V ∈ 𝓝 (0 : A), ∃ U ∈ 𝓝 x,
    ∀ ⦃y⦄ (p : Path x y), range p ⊆ U → c.eval p ∈ V

/-- Continuity along paths. -/
def PathCont : Prop :=
  ∀ ⦃x y⦄ (p : Path x y), Continuous (fun t => c.eval (p.subpath 0 t))

theorem Develops.smallAt [IsTopologicalAddGroup A]
    {c : PathCocycle X A} {f : X → A} (hf : c.Develops f) (h : ContinuousAt f x) :
    c.SmallAt x := by
  have h' : Tendsto (fun y => f y - f x) (𝓝 x) (𝓝 0) := by
    simpa using h.tendsto.sub (tendsto_const_nhds (x := f x))
  intro V hV
  refine ⟨_, h' hV, ?_⟩
  intro y p hp
  rw [hf p]
  exact hp ⟨1, p.target⟩

theorem smallAt_of_openEmbedding (f : C(Y,X)) (hf : IsOpenEmbedding f) {y : Y}
    (h : (c.pull f).SmallAt y) : c.SmallAt (f y) := by
  intro V hV
  obtain ⟨U, hU, hu⟩ := h V hV
  refine ⟨f '' U, hf.isOpenMap.image_mem_nhds hU, ?_⟩
  intro x p hp
  choose g hg hgp using fun t => hp (mem_range_self (f := p) t)
  have cont : Continuous g :=
    hf.isEmbedding.isInducing.continuous_iff.mpr ((show f ∘ g = p from funext hgp).symm ▸ p.continuous)
  let q : Path y (g 1) := ⟨⟨g, cont⟩, hf.injective ((hgp 0).trans p.source), rfl⟩
  rw [← c.congr (p := q.map f.continuous) (q := p) hgp]
  exact hu q (range_subset_iff.mpr hg)

theorem pathCont [IsTopologicalAddGroup A] (h : ∀ x, c.SmallAt x) : c.PathCont := by
  intro x y p
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have tend : Tendsto (fun u => c.eval (p.subpath 0 u) - c.eval (p.subpath 0 t))
      (𝓝 t) (𝓝 0) := by
    intro V hV
    obtain ⟨U, hU, hu⟩ := h (p t) V hV
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (p.continuous.continuousAt hU)
    rw [mem_map]
    refine mem_of_superset (Metric.ball_mem_nhds t hr) ?_
    intro u hu'
    rw [mem_preimage, ← c.subpath]
    apply hu
    rw [Path.range_subpath]
    rintro _ ⟨v, hv, rfl⟩
    apply hball
    refine lt_of_le_of_lt ?_ (Metric.mem_ball.mp hu')
    change dist (v:ℝ) t ≤ dist (u:ℝ) t
    rw [dist_comm _ (t:ℝ), dist_comm (u:ℝ)]
    exact Real.dist_left_le_of_mem_uIcc hv
  unfold ContinuousAt
  simpa using tend.add (tendsto_const_nhds (x := c.eval (p.subpath 0 t)))


namespace PathCont

variable {c}

theorem pull (h : c.PathCont) (f : C(Y,X)) : (c.pull f).PathCont :=
  fun _ _ p => h (p.map f.continuous)

theorem map (h : c.PathCont) (f : A →+ B) (hf : Continuous f) : (c.map f).PathCont :=
  fun _ _ p => hf.comp (h p)

theorem prod {d : PathCocycle X B} (hc : c.PathCont) (hd : d.PathCont) :
    (c.prod d).PathCont :=
  fun _ _ p => (hc p).prodMk (hd p)

theorem pi {ι : Type*} {d : ι → PathCocycle X A} (h : ∀ i, (d i).PathCont) :
    (PathCocycle.pi d).PathCont :=
  fun _ _ p => continuous_pi fun i => h i p

/-- The path lift by the cocycle. -/
def lift (h : c.PathCont) (p : Path x y) : Path (0 : A) (c.eval p) where
  toFun t := c.eval (p.subpath 0 t)
  continuous_toFun := h p
  source' := by simp
  target' := by simp [cast]

theorem lift_apply (h : c.PathCont) (p : Path x y) (t : I) :
    h.lift p t = c.eval (p.subpath 0 t) := rfl

end PathCont

end PathCocycle
end OAI.NumberTheory.Transcendence.MixedTate
