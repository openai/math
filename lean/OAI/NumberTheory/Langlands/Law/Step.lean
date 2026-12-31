module

public import OAI.NumberTheory.Langlands.RawTransfer
public import OAI.NumberTheory.Langlands.Law.Check
import OAI.NumberTheory.Langlands.Law.Net

/-!
# Step semantics

Approximation by bipartite charts is equivalent to realization in an
ultralimit step.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Law

open scoped Ac Topology
open Filter

variable [Serre.Available.{0}] {A B C : Ac.{0}} [Abel A] [Measured A]
  {I : Type} {U : UFrame I}

abbrev Step (U : UFrame I) (A : Ac.{0}) [Abel A] [Measured A] : Ac.{0} :=
  (U.ranked fun _ => A).cat

/-- Family of charts of pointwise bounded masses. -/
structure Net (U : UFrame I) (C A : Ac.{0}) [Abel A] [Measured A] where
  tail : C → Step U A
  head : C → Step U A
  arr : ∀ i {X Y}, Mor X Y → Mor ((tail X).rep i) ((head Y).rep i)

namespace Net

variable (N : Net U C A)
local notation "P" => U.ranked fun _ => A

@[instance_reducible] def val (i : I) : BiChart C A :=
  ⟨fun X => (N.tail X).rep i, fun Y => (N.head Y).rep i, N.arr i⟩

@[instance_reducible] def top : BiChart C (Step U A) :=
  ⟨N.tail, N.head, fun {X Y} f => (P).map (N.tail X) (N.head Y) (fun i => N.arr i f)⟩

@[instance_reducible] def fmt {ι : Type} (p : Fmt C ι) : Raw (P) ι :=
  ⟨N.tail p.src, N.head p.tgt, fun i a => N.arr i (p.arr a)⟩

variable [Tensor A] [TensorMeasured A]

/-- Transfer all checks at once. -/
theorem eval (j : AF B A) (k : Check C B) :
    Tendsto (fun i => (N.val i).eval j k) U.f
      (𝓝 (N.top.eval (j.seq (U.rankedDiag A)) k)) := by
  have h := U.ranked_transfers (fun _ => A)
  cases k <;> simp only [BiChart.eval]
  case tail X => exact h (N.tail X)
  case head X => exact h (N.head X)
  case identity X => exact h.rk _ _ _
  case add X Y f g =>
    have ha := h.rk (N.tail X) (N.head Y)
      (fun i => N.arr i (f+g) - (N.arr i f + N.arr i g))
    rw [(P).map_sub, (P).map_add] at ha
    exact ha
  case comp X Y Z f g =>
    have ha := h.rk (bip (N.tail Y) (N.tail X)) (bip (N.head Y) (N.head Z))
      (fun i => bip.desc (bip.lift (N.arr i (aid Y)) (N.arr i g))
        (bip.lift (N.arr i f) (N.arr i (f ≫ₐ g))))
    rw [(P).map_desc_bip, (P).map_lift, (P).map_lift] at ha
    exact ha
  case test t =>
    exact (N.fmt t.left).rk_pair (.const U (t.right.map j))

end Net

omit [Serre.Available] in
theorem ok_of_tendsto (X : I → A) {r : ℝ} (h : Tendsto (fun i => len A (X i)) U.f (𝓝 r)) :
    (U.ranked (fun _ => A)).ok X :=
  ⟨r+1,h.eventually (ge_mem_nhds (lt_add_one r))⟩

variable [Tensor A] [TensorMeasured A] {L : Sample C B} {j : AF B A}

theorem net_of_tendsto (H : I → BiChart C A)
    (h : ∀ k, Tendsto (fun i => (H i).eval j k) U.f (𝓝 (L.target k))) :
    ∃ N : Net U C A,
      N.top.eval (j.seq (U.rankedDiag A)) = L.target ∧ N.val = H := by
  let N : Net U C A := {
    tail := fun X => ⟨fun i => (H i).tail X, ok_of_tendsto _ (h (.tail X))⟩
    head := fun X => ⟨fun i => (H i).head X, ok_of_tendsto _ (h (.head X))⟩
    arr := fun i => (H i).arr }
  exact ⟨N,funext fun k => tendsto_nhds_unique (N.eval _ k) (h k),rfl⟩

namespace Sample

theorem Approx.net (h : L.Approx j) :
    ∃ (I : Type) (U : UFrame I) (N : Net U C A),
      U.CI ∧ N.top.eval (j.seq (U.rankedDiag A)) = L.target := by
  obtain ⟨I,U,H,ci,v⟩ := net_ci h
  obtain ⟨N,e,-⟩ := net_of_tendsto H (tendsto_pi_nhds.mp v)
  exact ⟨_,_,N,ci,e⟩

theorem Approx.step (h : L.Approx j) :
    ∃ (I : Type) (U : UFrame I) (F : AF C (Step U A)), U.CI ∧
      (∀ X, len _ (F X) = L.mass X) ∧ observe F (j.seq (U.rankedDiag A)) = L.law := by
  obtain ⟨I,U,N,ci,v⟩ := h.net
  obtain ⟨F,f,g,-⟩ := N.top.diagram v
  exact ⟨I,U,F,ci,f,g⟩

/-- Local sketches in steps already suffice. -/
theorem approx_of_sketch
    (h : ∀ s : Finset C.Obj, ∃ (I : Type) (U : UFrame I)
      (H : Sketch L (j.seq (U.rankedDiag A))), ∀ X ∈ s, X ∈ H.dom) :
    L.Approx j := by
  classical
  apply closure_of_finite_net
  intro t
  obtain ⟨I,U,H,vert⟩ := h (t.biUnion Check.vertices)
  obtain ⟨T,e,g,hg⟩ :=
    (U.ranked (fun _ => A)).family_roof H.obj
      (fun X (y : Σ Y : C, Mor X Y) => H.obj y.fst)
      (fun X y => H.map y.snd)
      (t.biUnion Check.arrows)
  let N : Net U C A := ⟨T,H.obj,fun i {_ _} f => g _ ⟨_,f⟩ i⟩
  refine ⟨I,U,N.val,fun k hk => ?_⟩
  have he : N.top.eval (j.seq (U.rankedDiag A)) k = L.target k :=
    H.eval k (fun X hx => vert X (Finset.mem_biUnion.mpr ⟨k,hk,hx⟩))
      T e N.top.arr (fun f hf => (hg _ ⟨_,f⟩ (Finset.mem_biUnion.mpr ⟨k,hk,hf⟩)).symm)
  rw [← he]
  exact N.eval _ _

theorem approx_of_step (F : AF C (Step U A))
    (m : ∀ X, len _ (F X) = L.mass X)
    (h : observe F (j.seq (U.rankedDiag A)) = L.law) :
    L.Approx j :=
  approx_of_sketch fun _ => ⟨_,_,sketchAll F h m,fun _ _ => trivial⟩

end Sample

theorem Realizable.step {l : TLaw C A} (h : Realizable l) :
    ∃ (I : Type) (U : UFrame I) (F : AF C (Step U A)),
      U.CI ∧ observe F (U.rankedDiag A) = l := by
  obtain ⟨I,U,F,ci,-,v⟩ := ((realizable_iff l).mp h).step
  exact ⟨I,U,F,ci,v⟩

theorem step_realizable (F : AF C (Step U A)) :
    Realizable (observe F (U.rankedDiag A)) :=
  (realizable_iff _).mpr (Sample.approx_of_step F
    (fun X => (observe_mass F (U.rankedDiagT A) X).symm) rfl)

theorem Sample.Approx.extend (h : L.Approx j) :
    ∃ l : TLaw C A, Realizable l ∧ l.mass = L.mass ∧ l.pullCoeff j = L.law := by
  obtain ⟨I,U,F,-,m,v⟩ := h.step
  exact ⟨_,step_realizable F,
    funext fun X => (observe_mass F (U.rankedDiagT A) X).trans (m X),v⟩

end OAI.NumberTheory.Langlands.Law

