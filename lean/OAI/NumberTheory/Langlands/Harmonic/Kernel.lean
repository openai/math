module

public import OAI.NumberTheory.Langlands.Harmonic.Act
public import OAI.NumberTheory.Langlands.HeckeLFunctions.CProfiles

/-!
# Model relation for divisor classes

Defines the kernel attached to a complex divisor profile, when it exists.
Under the comparison with hypercohomology, this relation will express that
a degree-two class of the model represents the cycle class of the profile.

`d` denotes the unary degree functional.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open CompactlySupported HeckeLFunctions Arena PTensor Schatten

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {Y : Type} [TopologicalSpace Y] (H : Harmonic K)
  (d : C_c(Y, ℂ) →ₗ[ℂ] ℂ) {P : Permission (TimeGroup K)}

/-- Vertex charge: unary contribution plus contributions from incident edges. -/
def charge (i : Fin P.n) : P.DvsC Y →ₗ[ℂ] ℂ :=
  d.comp (P.vertexC Y i) +
    ∑ p : PairIdx P.n,
      ((if i = p.i then graphMu else 0) + (if i = p.j then graphNu else 0)).comp
        (P.edgeC Y p)

lemma charge_apply (i : Fin P.n) (h : P.DvsC Y) :
    charge d i h = d (P.vertexC Y i h) + ∑ p : PairIdx P.n,
      ((if i = p.i then graphMu (P.edgeC Y p h) else 0) +
        (if i = p.j then graphNu (P.edgeC Y p h) else 0)) := by
  simp [charge]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> rfl

lemma charge_unary (j i : Fin P.n) (f : C_c(Y, ℂ)) :
    charge d j (P.unaryC Y i f) = if j = i then d f else 0 := by
  by_cases h : j = i <;> simp [charge_apply, h]

lemma charge_graph (i : Fin P.n) (p) (b : CcOnC (P.perm p)) :
    charge d i (P.graphC Y p b) =
      (if i = p.i then graphMu b.val else 0) + (if i = p.j then graphNu b.val else 0) := by
  rw [charge_apply, Permission.vertex_graph, map_zero, zero_add, Fintype.sum_eq_single p]
  · simp
  · intro q hq; simp [hq]

/-- `x` is the kernel representing the class of `h`. -/
structure Kernel (h : P.DvsC Y) (x : H.R P.n) : Prop where
  homog : (H.R P.n).gr.Homog 2 x
  vertex i : H.oneCoord i x = charge d i h
  edge p : H.mixedAct (H.twoCoord p x) = graphOp H (P.edgeC Y p h)

lemma kernel_unary (i : Fin P.n) (f) :
    H.Kernel d (P.unaryC Y i f) (d f • H.e i) := by
  refine ⟨(H.homog_e i).smul _, fun j => ?_, fun p => ?_⟩
  · simp [oneCoord_e,charge_unary, eq_comm (a := i)]
  · simp [twoCoord_e]

lemma kernel_zero : H.Kernel d (0 : P.DvsC Y) 0 :=
  ⟨((H.R P.n).gr.piece 2).zero_mem, by simp, by simp⟩

namespace Kernel

variable {H d} {h k : P.DvsC Y} {x y : H.R P.n}

lemma add (hx : H.Kernel d h x) (hy : H.Kernel d k y) :
    H.Kernel d (h+k) (x+y) :=
  ⟨hx.1.add hy.1, by simp [hx.vertex, hy.vertex], by simp [hx.edge,hy.edge]⟩

lemma smul (hx : H.Kernel d h x) (c : ℂ) :
    H.Kernel d (c • h) (c • x) :=
  ⟨hx.1.smul c, by simp [hx.vertex], by simp [hx.edge]⟩

lemma sum {ι : Type*} {s : Finset ι} {h : ι → P.DvsC Y} {x : ι → H.R P.n}
    (hk : ∀ i ∈ s, H.Kernel d (h i) (x i)) :
    H.Kernel d (∑ i ∈ s, h i) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using H.kernel_zero (P := P) d
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hk i (Finset.mem_insert_self ..)).add
      (ih fun j hj => hk j (Finset.mem_insert_of_mem hj))

lemma unique [Nontrivial H] (t : H.MixedTrace)
    (hx : H.Kernel d h x) (hy : H.Kernel d h y) : x = y := by
  rw [← H.realize_observe hx.1, ← H.realize_observe hy.1]
  congr 1
  refine Prod.ext (funext fun i => ?_) (funext fun p => t.injective ?_)
  · simp [hx.vertex, hy.vertex]
  · simp [hx.edge, hy.edge]

lemma traceClass (t : H.MixedTrace) (hx : H.Kernel d h x) (p) :
    IsTraceClass (graphOp H (P.edgeC Y p h)) :=
  hx.edge p ▸ t.nuclear _

end Kernel

lemma exists_kernel_iff (t : H.MixedTrace) (h : P.DvsC Y) :
    (∃ x, H.Kernel d h x) ↔ ∀ p, IsTraceClass (graphOp H (P.edgeC Y p h)) := by
  refine ⟨fun ⟨_,hx⟩ => hx.traceClass t, fun hp => ?_⟩
  choose u hu using fun p => t.onto (hp p)
  let v : H.Pairs P.n := (fun i => charge d i h, u)
  refine ⟨H.realizeR P.n v, H.homog_realizeR _, fun i => ?_, fun p => ?_⟩
  · rw [← observeR_fst, observe_realize]
  · rw [← observeR_snd, observe_realize]; exact hu p

lemma exists_kernel_graph_iff (t : H.MixedTrace) (p) (b : CcOnC (P.perm p)) :
    (∃ x, H.Kernel d (P.graphC Y p b) x) ↔ IsTraceClass (graphOp H b) := by
  rw [exists_kernel_iff H d t]
  refine ⟨fun h => by simpa using h p, fun h q => ?_⟩
  rw [Permission.edge_graph]; split
  · exact h
  rw [map_zero]
  exact IsTraceClass.zero

open CategoryTheory

/-- Transverse pullback compatibility with a given substitution on profiles. -/
def KernelPull {Q : Permission (TimeGroup K)} (s : P ⟶ Q)
    (φ : Q.DvsC Y →ₗ[ℂ] P.DvsC Y) : Prop :=
  ∀ ⦃h x⦄, H.Kernel d h x → H.Kernel d (φ h) (H.pullR s.sub x)

end OAI.NumberTheory.Langlands.Harmonic
