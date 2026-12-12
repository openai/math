module

public import OAI.Yamabe.TorusCap.Boundary.CuttingComparison
public import OAI.Yamabe.Degree.EquationEmbedding
import OAI.Yamabe.Degree.EmbeddingInvariance
import OAI.Yamabe.TorusCap.RelativeDegreeIdentities
import OAI.Yamabe.Degree.Linearization

/-!
The splitting certificate identifies the corresponding orbits and transports the absolute
degrees across the cut.
-/

namespace OAI

@[expose] public section
noncomputable section

namespace Yamabe.TorusCap.Boundary.Cutting

open Yamabe.Manifolds Yamabe.Gauge

variable {p : BoundaryAction} {m n : ℕ} {T : Fin m → Type} {N : Fin n → Type}
  [∀ i, NormedAddCommGroup (T i)] [∀ i, NormedSpace ℝ (T i)]
  [∀ i, NormedAddCommGroup (N i)] [∀ i, NormedSpace ℝ (N i)]

variable (c : InteriorProblem p) (j : InteriorProblem (p.prod p))
  (cfg : c.Configurations →ᴬ[ℝ] j.Configurations) (tgt : c.EquationSpace →L[ℝ] j.EquationSpace) (gau : c.GaugeGroup →G j.GaugeGroup)
  (r : j.Configurations →ᴬ[ℝ] ∀ i, N i)
  (q : j.Configurations →ᴬ[ℝ] p.TraceSpace)
  (t : ∀ i, j.Configurations →ᴬ[ℝ] T i)
  (d : ∀ i, j.EquationSpace →L[ℝ] T i)

namespace CutCertificate

variable {c j cfg tgt gau r q t d} (h : CutCertificate c j cfg tgt gau r q t d)

include h

variable {w : BoundarySubgroup p}

variable [∀ i, CompleteSpace (N i)] [ConnectedSpace w.GroupType]
  {B : BoundaryTarget w} {S : BoundaryTarget w.diag}
  {b : p.TraceSpace → B.Target} {s : (p.prod p).TraceSpace → S.Target}

omit [∀ (i : Fin n), CompleteSpace (N i)] in
theorem make_emb (rows : Rows B S b s) (sv : S.Valid s) (gj : j.IsEquivariantProblem) :
    ∃ ι : B.Target →L[ℝ] S.Target, (∀ v, ι (b v) = s (v, v)) ∧ Degree.EquationEmbedding
      (c.constrainedAction w) (c.constrainedRepresentation B) (c.equationWithTrace b)
      (j.constrainedAction w.diag) (j.constrainedRepresentation S) (j.equationWithTrace s)
      (h.rho w) cfg (tgt.prodMap ι) r.contLinear := by
  obtain ⟨ι, D, inj, rep, ker, diag, diff⟩ := rows
  have diff' (x) : D (s (j.traceMap x)) = q x := (diff _ _).trans (h.jump x).symm
  have sm : Differentiable ℝ (j.equationWithTrace s) :=
    (gj.contDiff_f.prodMk (sv.contDiff.comp gj.contDiff_tr)).differentiable (by simp)
  have aug := fun x => h.tri.attach ι D ker (fun y => s (j.traceMap y)) diff' x (sm _)
  exact ⟨ι, diag, {
    map_config := fun g x => h.configuration_act g.fst x
    map_representation := fun g y => Prod.ext (h.target_act g.fst y.1) (rep g.snd y.2)
    map_equation := fun x => Prod.ext (h.chain x) (by
      change s (j.traceMap (cfg x)) = ι (b (c.traceMap x))
      rw [h.tr_configuration, diag])
    injective_h := SmoothGroupHom.injective_dLie _ h.rho_injective
    injective_i := aff_injective h.injective_configuration
    injective_j := fun _ _ eq => Prod.ext (h.injective_target (congrArg Prod.fst eq)) (inj (congrArg Prod.snd eq))
    annihilates_image := fun v => congrArg Prod.fst (((h.tri.fields' _).1 ⟨v, rfl⟩).1)
    gauge_injective := fun x ξ => h.slice_velocity _ (h.vanish x) ξ
    gauge_surjective := fun x => (h.correction (w := w)).surjective (cfg x)
    augmented_injective := fun x => (aug x).1
    augmented_surjective := fun x => (aug x).2
    shield := Or.inl h.shield
  }⟩

omit [∀ (i : Fin n), CompleteSpace (N i)] [ConnectedSpace w.GroupType] in
private theorem lift_normal_solution (rows : Rows B S b s) (x : j.Configurations)
    (hx : r x = 0) (sx : j.equationWithTrace s x = 0) :
    x ∈ Set.range cfg := by
  obtain ⟨_, D, _, _, _, _, diff⟩ := rows
  have qx : q x = 0 := calc
    q x = D (s (j.traceMap x)) := (h.jump x).trans (diff _ _).symm
    _ = 0 := by
      rw [show s (j.traceMap x) = 0 from congrArg Prod.snd sx, map_zero]
  have : j.equation x = 0 := congrArg Prod.fst sx
  exact h.tri.detect x (Prod.ext hx qx) ⟨0, (map_zero _).trans this.symm⟩

omit [∀ (i : Fin n), CompleteSpace (N i)] [ConnectedSpace w.GroupType] in
/-- Membership and orbits comparing solutions on a region and its preimage. -/
theorem orbits (rows : Rows B S b s) {u}
    (eu : Degree.EquationEmbedding
      (c.constrainedAction w) (c.constrainedRepresentation B) (c.equationWithTrace b)
      (j.constrainedAction w.diag) (j.constrainedRepresentation S) (j.equationWithTrace s)
      (h.rho w) cfg u r.contLinear)
    (K : Set j.Configurations) (island : j.IsIsolatedSolutionLocus w.diag s K) :
    (∀ x ∈ c.sol b (cfg ⁻¹' K), cfg x ∈ j.sol s K) ∧
    ∀ x ∈ j.sol s K, ∃ y ∈ c.sol b (cfg ⁻¹' K), ∃ g, (j.constrainedAction w.diag).act g (cfg y) = x := by
  have iff (x) : cfg x ∈ j.sol s K ↔ x ∈ c.sol b (cfg ⁻¹' K) := by
    change cfg x ∈ K ∧ j.equationWithTrace s (cfg x) = 0 ↔ cfg x ∈ K ∧ c.equationWithTrace b x = 0
    rw [eu.map_equation, ← map_zero u, eu.injective_j.eq_iff]
  refine ⟨fun x => (iff x).2, fun x hx => ?_⟩
  -- Normalize by a gauge (island preserves membership); now with zero
  -- normal jump, `lift_normal_solution` puts the solution in the image.
  obtain ⟨g, _, ng⟩ := h.normalize x (1 : j.Group w.diag)
  have kg : (j.constrainedAction w.diag).act g x ∈ j.sol s K := island.stable g hx
  obtain ⟨y, eq⟩ := h.lift_normal_solution rows _ ng kg.2
  refine ⟨y, (iff _).1 (eq.symm ▸ kg), g⁻¹, ?_⟩
  rw [eq, ← AffineAction.mul_act, inv_mul_cancel, AffineAction.one_act]

theorem compare (rows : Rows B S b s) (sv : S.Valid s) (gj : j.IsEquivariantProblem)
    (fc : c.Fredholm B b) (fj : j.Fredholm S s) :
    DegreeComparison c j cfg gau B S b s := by
  obtain ⟨i, hi⟩ := fc
  obtain ⟨k, hk⟩ := fj
  obtain ⟨ι, -, eu⟩ := h.make_emb rows sv gj
  have res := eu.result hi hk
  have ha : (∀ g, c.Positive B b g) ↔ ∀ g, j.Positive S s g := by
    constructor
    · intro pos g
      obtain ⟨k, jn⟩ := h.full_components g
      exact (hk.positive_congr jn).2 ((res.positive_iff k).1 (pos k))
    · intro pos g
      exact (res.positive_iff g).2 (pos _)
  refine ⟨?_, ha, ?_⟩
  · intro g k fst snd
    have eq : h.rho w g = k := LiePullback.ext fst snd
    rw [← eq]
    exact res.positive_iff g
  · intro K island island'
    obtain ⟨maps, lifts⟩ := h.orbits rows eu K island
    exact res.degree ha island' island maps (fun x _ y _ => h.orbit_lift x y) lifts

omit [ConnectedSpace w.GroupType] in
/-- A cut certificate proves the whole matching comparison. -/
theorem matching : Match c j cfg gau where
  tr_configuration := h.tr_configuration
  tr_gauge := h.tr_gauge
  configuration_act := h.configuration_act
  sol x := by rw [h.chain, ← map_zero tgt, h.injective_target.eq_iff]
  compare _ _ _ _ _inst rows _ sv _ gj fc fj := h.compare rows sv gj fc fj

end CutCertificate

end Yamabe.TorusCap.Boundary.Cutting

end

end

end OAI
