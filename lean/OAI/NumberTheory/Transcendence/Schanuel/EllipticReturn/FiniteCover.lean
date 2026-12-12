module

public import OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.MarkedPoint
import OAI.NumberTheory.Transcendence.Curves.Paths.TopRealize
import OAI.NumberTheory.Transcendence.Curves.Cover.Tame

/-!
# Finite covers from representations of the deck group

Given a quotient covering of a punctured line and a homomorphism from
its deck group to a finite group, equivariant maps on each fiber form
a finite path action. Riemann existence realizes it by an étale cover.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn
open OAI.NumberTheory.Transcendence.Schanuel.Meromorphic Curves Filter Set Topology

variable {k : Type} [Field k] [Algebra k ℂ] {L : Line k}
variable {H : Type} [TopologicalSpace H] {p : H → Base L}
variable {D G : Type} [Group D] [MulAction D H] [Group G]

private lemma realize_action [Cover.RET] [IsAlgClosed k] {F : Base L → Type}
    [∀ y, Finite (F y)] (T : PathAction F) :
    ∃ A : Cover L, Nonempty (T.Iso (A.pathAction (algebraMap k ℂ))) := by
  have := Analytic.CManifold.slc ℂ
  have := (isOpen_U (poles L)).stronglyLocallyContractibleSpace
  obtain ⟨E, _, q, hq, ⟨i⟩⟩ := T.exists_finCovering
  obtain ⟨A, e, he⟩ := Cover.RET.ess_surj L (algebraMap k ℂ) q hq.covering hq.finite_fiber
  exact ⟨A, ⟨(i.trans (Covering.isoFiberOver _ _ e he)).trans (A.pathActionIso _)⟩⟩

variable (hp : IsQuotientCoveringMap p D) (ψ : D →* G)

namespace MarkedCover

abbrev FiberLabel (y : Base L) :=
  { f : Pfiber p y → G // ∀ g x, f (hp.toPermFiber y g x) = ψ g * f x }

variable {hp ψ}

lemma eval_injective {y : Base L} (x : Pfiber p y) :
    Function.Injective (fun f : FiberLabel hp ψ y => f.val x) := by
  intro f g h
  refine Subtype.ext (funext fun z => ?_)
  obtain ⟨d, rfl⟩ := hp.exists_toPermFiber_eq x z
  rw [f.2, g.2, show f.val x = g.val x from h]

lemma eval_surjective {y : Base L} (x : Pfiber p y) :
    Function.Surjective (fun f : FiberLabel hp ψ y => f.val x) := by
  intro a
  refine ⟨⟨fun z => ψ (hp.fiberEquivGroup x z) * a, ?_⟩, by simp⟩
  intro g z
  have h : hp.fiberEquivGroup x (hp.toPermFiber y g z) = g * hp.fiberEquivGroup x z := by
    rw [hp.fiberEquivGroup_eq_iff, mul_smul, hp.fiberEquivGroup_smul_self]
    rfl
  dsimp only
  rw [h, map_mul, mul_assoc]

variable (hp ψ)

lemma finite_fiberLabel [Finite G] (y : Base L) : Finite (FiberLabel hp ψ y) :=
  Finite.of_injective _ (eval_injective ⟨_, (hp.surjective y).choose_spec⟩)

def carry {x y : Base L} (a : πpath x y) (t : FiberLabel hp ψ x) :
    FiberLabel hp ψ y :=
  ⟨fun z => t.val (hp.isCoveringMap.monodromy a.symm z),
   fun g z => by dsimp only; rw [hp.monodromy_toPermFiber, t.2]⟩

def action : PathAction (FiberLabel hp ψ) where
  act a := {
    toFun := carry hp ψ a
    invFun := carry hp ψ a.symm
    left_inv := fun t => Subtype.ext (funext fun z => by
      dsimp only [carry]
      simp only [← Covering.act]
      rw [← PathAction.act_trans]
      simp)
    right_inv := fun t => Subtype.ext (funext fun z => by
      dsimp only [carry]
      simp only [← Covering.act]
      rw [← PathAction.act_trans]
      simp)
  }
  act_trans a b t := Subtype.ext (funext fun z => by
    dsimp only [Equiv.coe_fn_mk, carry]
    simp only [← Covering.act]
    rw [← PathAction.act_trans]
    simp)

lemma read {x y : Base L} (a : πpath x y) (t : FiberLabel hp ψ x) (z : Pfiber p x) :
    ((action hp ψ).act a t).val (hp.isCoveringMap.monodromy a z) = t.val z := by
  change t.val _ = _
  simp only [← Covering.act]
  rw [← PathAction.act_trans]
  simp

end MarkedCover

structure MarkedCover where
  cover : Cover L
  iso : (cover.pathAction (algebraMap k ℂ)).Iso (MarkedCover.action hp ψ)

lemma exists_markedCover [Finite G] [IsAlgClosed k] [Cover.RET] : Nonempty (MarkedCover hp ψ) := by
  have := MarkedCover.finite_fiberLabel hp ψ
  obtain ⟨A, ⟨i⟩⟩ := realize_action (MarkedCover.action hp ψ)
  exact ⟨A, i.symm⟩

namespace MarkedCover
open Equiv

variable {hp ψ}
variable (b : MarkedCover hp ψ) {Z : Type*} (ρ : G →* Perm Z)

def atFiber {y : Base L} (x : Pfiber p y) : Point b.cover Z :=
  ⟨y, fun t => ρ ((b.iso.e y t).val x)⟩

def pt (x : H) : Point b.cover Z := b.atFiber ρ ⟨x, rfl⟩

lemma atFiber_eq {y : Base L} (x : Pfiber p y) :
    b.atFiber ρ x = b.pt ρ x.val := by
  rcases x with ⟨x, (h : p x = y)⟩
  subst y
  rfl

lemma z (x : H) : (b.pt ρ x).z = p x := rfl

lemma mark (x : H) : Set.range (b.pt ρ x).mark = Set.range ρ := by
  refine Set.Subset.antisymm (by rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩) ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨t, rfl⟩ := (eval_surjective ⟨x, rfl⟩).comp (b.iso.e (p x)).surjective g
  exact ⟨t, rfl⟩

lemma deg_pos : 0 < b.cover.deg := by
  let y : Base L := toU _ 0
  rw [← b.cover.card_fiber_proj _ y, Nat.card_congr (b.cover.projFiber _ y)]
  obtain ⟨x, hx⟩ := hp.surjective y
  have : Nonempty _ :=
    ((eval_surjective ⟨x, hx⟩).comp (b.iso.e y).surjective).nonempty
  exact Nat.card_pos

lemma equivariant (d : D) (x : H) :
    b.pt ρ (d • x) = (b.pt ρ x).shift (ρ (ψ d)) := by
  refine (b.atFiber_eq ρ (hp.toPermFiber (p x) d ⟨x, rfl⟩)).symm.trans ?_
  refine congrArg (Point.mk (p x)) (funext fun t => ?_)
  exact ((congrArg ρ ((b.iso.e (p x) t).2 d ⟨x, rfl⟩)).trans (map_mul _ _ _))

end MarkedCover

def Near (x y : H) : Prop :=
  hp.isCoveringMap.monodromy (direct (p x) (p y)) ⟨x, rfl⟩ = ⟨y, rfl⟩

variable {hp ψ}

lemma MarkedCover.move (b : MarkedCover hp ψ) {Z : Type*} (ρ : G →* Equiv.Perm Z) {x y : H}
    (h : Near hp x y) :
    b.pt ρ y = (b.pt ρ x).move (p y) := by
  rw [Point.move_coe]
  refine congrArg (Point.mk (p y)) (funext fun t => ?_)
  obtain ⟨t, rfl⟩ := (b.cover.monodromy (direct (p x) (p y))).surjective t
  refine Eq.trans ?_ (congrArg (b.pt ρ x).mark
    ((b.cover.monodromy (direct (p x) (p y))).symm_apply_apply t).symm)
  have e := MarkedCover.read hp ψ (direct (p x) (p y)) (b.iso.e (p x) t) ⟨x, rfl⟩
  unfold Near at h
  rw [b.iso.commutes, h] at e
  exact congrArg ρ e

variable (hp)

lemma near_eventually (x : H) : ∀ᶠ y in 𝓝 x, Near hp x y :=
  hp.isCoveringMap.eventually_monodromy_direct x

/-- On compacta, a radius for straight transport; simultaneous control
of base displacement. The auxiliary coordinate specifies the metric
used, e.g. Euclidean instead of hyperbolic distance on ℍ. -/
lemma near_uniform {f : H → ℂ} (hf : IsInducing f) {s : Set H} (hs : IsCompact s)
    {ε : ℝ} (he : 0 < ε) :
    ∃ r > 0, ∀ x ∈ s, ∀ y, dist (f y) (f x) < r →
      Near hp x y ∧ dist (p y : ℂ) (p x) < ε := by
  have h (a : H) : ∃ u, IsOpen u ∧ f a ∈ u ∧ ∀ x y, f x ∈ u → f y ∈ u →
      Near hp x y ∧ dist (p y : ℂ) (p x) < ε := by
    obtain ⟨δ, hd, hball⟩ := Metric.mem_nhds_iff.mp
      (inter_mem ((isOpen_U _).mem_nhds (p a).property)
        (Metric.ball_mem_nhds _ (half_pos he)))
    have ht := (near_eventually hp a).and
      ((continuous_subtype_val.comp hp.continuous).continuousAt.eventually
        (Metric.eventually_nhds_iff.mpr ⟨δ, hd, fun _ h => Metric.mem_ball.mpr h⟩))
    rw [hf.nhds_eq_comap] at ht
    obtain ⟨t, ht, ht'⟩ := ht
    refine ⟨interior t, isOpen_interior, mem_interior_iff_mem_nhds.mpr ht, ?_⟩
    intro x y hx hy
    obtain ⟨hx, hx'⟩ := ht' (show x ∈ f ⁻¹' t from mem_preimage.mpr (interior_subset hx))
    obtain ⟨hy, hy'⟩ := ht' (show y ∈ f ⁻¹' t from mem_preimage.mpr (interior_subset hy))
    constructor
    · unfold Near at hx hy ⊢
      simp only [← Covering.act] at hx hy ⊢
      rw [← hx, ← PathAction.act_trans, direct_trans (convex_ball _ _)
        (hball.trans inter_subset_left) (Metric.mem_ball_self hd) hx' hy']
      exact hy
    · calc
        _ ≤ _ := dist_triangle_right _ _ (p a : ℂ)
        _ < ε/2 + ε/2 := add_lt_add (hball hy').2 (hball hx').2
        _ = ε := add_halves _
  choose u hu hmem gu using h
  obtain ⟨r, hr, gr⟩ := lebesgue_number_lemma_of_metric (hs.image hf.continuous)
    hu (by rintro _ ⟨a, -, rfl⟩; exact mem_iUnion.mpr ⟨a, hmem a⟩)
  refine ⟨r, hr, fun x hx y hy => ?_⟩
  obtain ⟨a, ga⟩ := gr _ (mem_image_of_mem _ hx)
  exact gu _ _ _ (ga (Metric.mem_ball_self hr)) (ga hy)

/-- The line used below. -/
def rail : Line ℂ := .punctured {0, 1}

open Polynomial in
lemma mem_base_rail (z : ℂ) : z ∈ Base rail ↔ z ≠ 0 ∧ z ≠ 1 := by
  rw [Base, U, Set.mem_compl_iff, Finset.mem_coe, poles, Line.mem_poles]
  simp [rail, Line.punctured, sub_eq_zero]

lemma into_core {s : Set ℂ} (hs : IsCompact s) (h : s ⊆ Base L) :
    ∀ᶠ b in atTop, ∀ z ∈ s, Core L b z := by
  obtain ⟨r, hr, g⟩ := hs.exists_thickening_subset_open (isOpen_U _) h
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn continuousOn_id
  filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually (ge_mem_nhds hr),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop C)] with b hb hb'
  intro z hz
  refine ⟨(hC z hz).trans hb', fun x hx => hb.trans ?_⟩
  by_contra! e
  exact g (Metric.mem_thickening_iff.mpr ⟨z, hz, (dist_comm x z).trans_lt e⟩) hx

end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn
