module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.GraphMoves
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.ProfilesLift

/-!
# Compatibility and functoriality criteria
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

open _root_.MeasureTheory CompactlySupported TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {P Q : Permission (TimeGroup K)}
open _root_.CategoryTheory

open Profiles Permission

variable {D : Type} [AddCommGroup D] [Module ℂ D]
    {A : Submodule ℂ C_c(TimeGroup K, ℂ)}
    (j : C_c(PlacePt K, ℂ) →ₗ[ℂ] D)
    (d : D →ₗ[ℂ] ℂ)
    (R : SubRule (TimeGroup K) D A)

structure FitsProfiles : Prop where
  injective : Function.Injective j
  degree (u) : d (j u) = deg K u
  turn (r u) : R.unary r (j u) = j (turnC r u)
  both (r s b) : (R.both r s b).val = swing r s b.val
  swap (b) : (R.swap b).val = checkGraph b.val
  transverse (b : A) (hb : 1 ∉ tsupport b.val) (u : C_c(PlacePt K, ℂ)) :
    (∀ x, u x = ∫ z, b.val z ∂x.contact) → R.collapse b = j u

structure Costed (H : Harmonic K) : Prop where
  degree (r u) : d (R.unary r u) = scale r * d u
  nuclear (b : A) : Schatten.IsTraceClass (graphOp H b)
  diagonal (b : A) : H.graphSTr b = d (R.collapse b)

variable (H : Harmonic K)

/-- Compatibility, functoriality, and class compatibility. -/
structure Works : Prop extends FitsProfiles j d R, R.Laws where
  lift {P Q : Permission (TimeGroup K)} (s : P ⟶ Q) {v f} :
    Lift j v f → Lift j (pullD s v) (R.pull s.sub f)
  cycles : ∃ c : A →ₗ[ℂ] (H.R 2),
    (∀ b : A, H.KernelGraph b (c b)) ∧
    CompatibleCycle d c R ∧
    ∀ {P : Permission (TimeGroup K)} {v : P.DvsC (PlacePt K)} {f}, Lift j v f →
      H.Kernel (deg K) v (cycle d c f)

variable {j d R H}

omit [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] in
private lemma lift_edge' (p : PairIdx P.n) (b : CcOnC (P.perm p)) (a : A)
    (e : a.val = b.val) :
    Lift j (P.graphC _ p b) (Profiles.edge p a) := by
  have eb : a.val ∈ CcOnC (P.perm p) := e.symm ▸ b.prop
  rw [← show (⟨a.val,eb⟩ : CcOnC (P.perm p)) = b from Subtype.ext e]
  exact lift_edge _ _ _ _

lemma FitsProfiles.laws (h : FitsProfiles j d R)
    (uno : ∀ u, R.unary 1 u = u)
    (mul : ∀ r s u, R.unary (r*s) u = R.unary s (R.unary r u))
    (swap : ∀ b, R.collapse (R.swap b) = R.collapse b)
    (both : ∀ r b, R.collapse (R.both r r b) = R.unary r (R.collapse b)) :
    R.Laws where
  unary_one := uno
  unary_mul := mul
  both_one b := by apply Subtype.ext; rw [h.both,swing_one]
  both_mul _ _ _ _ b := by apply Subtype.ext; rw [h.both,h.both,h.both,swing_mul]
  swap_swap b := by apply Subtype.ext; rw [h.swap,h.swap,checkGraph_checkGraph]
  both_swap _ _ b := by apply Subtype.ext; rw [h.both,h.swap,h.swap,h.both,swing_checkGraph]
  collapse_swap := swap
  collapse_both := both

variable [(land K).DivPull]

lemma FitsProfiles.lift (h : FitsProfiles j d R) (s : P ⟶ Q)
    {v} {f : Profiles D A Q.n} (l : Lift j v f) :
    Lift j (pullD s v) (R.pull s.sub f) := by
  apply l.induction (fun x y => Lift j (pullD s x) (R.pull s.sub y))
  · intro i u
    rw [pullD_unary, SubRule.pull_vertex, h.turn]
    exact lift_vertex ..
  · intro p b hb
    rw [SubRule.pull_edge]
    let a : CcOnC (Q.perm p) := ⟨b.val,hb⟩
    let i := s.sub.label p.i
    let k := s.sub.label p.j
    change Lift j (pullD s (Q.graphC _ p a)) (R.ordered i.leg k.leg (R.both i.z k.z b))
    rcases lt_trichotomy i.leg k.leg with hij|hij|hij
    · obtain ⟨_,e⟩ := pullD_graph_lt s p a hij
      rw [e, R.ordered_lt hij]
      exact lift_edge' _ _ _ (h.both _ _ _)
    · obtain ⟨u,e,eu⟩ := pullD_graph_eq s p a hij
      have he : R.collapse (R.both i.z k.z b) = j u := by
        apply h.transverse
        · rw [h.both]
          exact miss_swing s p a hij
        · rw [h.both]
          exact eu
      rw [e, ← hij, R.ordered_self, he]
      exact lift_vertex ..
    · obtain ⟨_,e⟩ := pullD_graph_gt s p a hij
      rw [e, R.ordered_gt hij]
      apply lift_edge'
      rw [h.swap, h.both]
  · rw [map_zero, map_zero]; exact lift_zero _
  · intro _ _ _ _ hx hy
    rw [map_add,map_add]; exact hx.add hy


lemma FitsProfiles.kernel (h : FitsProfiles j d R)
    (g : Geometry H) {c : A →ₗ[ℂ] (H.R 2)} (hc : ∀ b : A, H.KernelGraph b (c b))
    {v : P.DvsC (PlacePt K)} {f : Profiles D A P.n} (l : Lift j v f) :
    H.Kernel (deg K) v (cycle d c f) := by
  apply l.induction (fun x y => H.Kernel (deg K) x (cycle d c y))
  · intro i u; rw [cycle_vertex,h.degree]
    exact H.kernel_unary ..
  · intro p b hb; rw [cycle_edge]
    exact g.edge p _ (hc b)
  · rw [map_zero]; exact H.kernel_zero ..
  · intro _ _ _ _ hx hy
    rw [map_add]; exact hx.add hy

theorem FitsProfiles.works [Nontrivial H]
    (h : FitsProfiles j d R) (g : Geometry H) (hr : R.Laws) (cost : Costed d R H) :
    Works j d R H where
  toFitsProfiles := h
  toLaws := hr
  lift s _ _ l := h.lift s l
  cycles := by
    obtain ⟨c,hc⟩ := g.graph_linear cost.nuclear
    refine ⟨c,hc,⟨cost.degree, ?_, ?_, ?_⟩, fun l => h.kernel g hc l⟩
    · intro r s b
      apply (hc _).unique g.mixed
      rw [h.both]; exact g.move_swing (hc b) _ _
    · intro b
      apply (hc _).unique g.mixed
      rw [h.swap]; exact g.move_checkGraph (hc b)
    · intro b
      rw [← cost.diagonal]
      exact pull_dd (hc b)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

