module

import Mathlib.Topology.MetricSpace.Lipschitz
import OAI.NumberTheory.Langlands.EN.GeoBasic
public import OAI.NumberTheory.Langlands.BlochKato.ReplicaBasic
public import OAI.NumberTheory.Langlands.EN.Geo.Embed
public import OAI.NumberTheory.Langlands.BlochKato.FlipAPI
public import OAI.NumberTheory.Langlands.CenterDefs
import OAI.NumberTheory.Langlands.CAT0Projection

/-!
# Prolongation and projection

Isometric embeddings lift to the replica; metric projection of a
realized sequence realizes the projection; and it respects tensor
under Swap for the source. In fact, split input becomes asymptotically
flip-invariant; so does the contraction output.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.Filter Lab EN BlochKato
open scoped Topology

variable {K : LabelKit} {G H : Geo K} {A B : Lab K}

namespace BlochKato

variable {d : PosReal}

theorem exists_repTo_of_small (u : RepSeq G A)
    (h : ∀ ε > (0 : ℝ), ∃ x, ∀ᶠ n in UFrame.omega.f, dist (repEmbed d (u n)) x < ε) :
    ∃ x, RepTo (d := d) u x := by
  apply cauchy_iff_exists_le_nhds.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
  obtain ⟨x, hx⟩ := h _ (half_pos hε)
  refine ⟨{y | dist y x < ε / 2}, hx, fun y hy z hz => (dist_triangle_right y z x).trans_lt ?_⟩
  exact (add_lt_add hy hz).trans_eq (add_halves _)

variable [ReplicaAPI]

theorem approx_repEmbed_ge (k : ℕ) (x : State (replica d G) A) {ε} (hε : 0 < ε) :
    ∃ n ≥ k, ∃ y : State G (rep n A), dist x (repEmbed d y) < ε := by
  obtain ⟨n, y, hy⟩ := approx_repEmbed x hε
  refine ⟨max k n, le_max_left .., repFurther y (max k n), ?_⟩
  rwa [repEmbed_further _ _ (le_max_right ..)]

theorem repTo_map (f : ∀ n, State G (rep n A) → State H (rep n B))
    (hf : ∀ n, Isometry (f n)) (k : ℕ)
    (hn : ∀ n ≥ k, ∀ y, f _ (repNext y) = repNext (f n y))
    {u : RepSeq G A} {x} (hx : RepTo (d := d) u x) :
    RepTo (fun n => f n (u n)) (repLimit d fun n => f n (repRealizer x n)) := by
  have h : ∃ y, RepTo (d := d) (fun n => f n (u n)) y := by
    apply exists_repTo_of_small
    intro ε hε
    obtain ⟨n, hk, y, hy⟩ := approx_repEmbed_ge k x hε
    refine ⟨repEmbed d (f n y), ?_⟩
    filter_upwards [UFrame.omega_le_atTop (eventually_ge_atTop n),
      (hx.dist (repTo_further d y)).eventually (gt_mem_nhds hy)] with m hm hm'
    have h' : repEmbed d (f m (repFurther y m)) = repEmbed d (f n y) := by
      clear hm'
      induction m, hm using Nat.le_induction with
      | base => rw [repFurther_self]
      | succ m hm ih => rw [repFurther_succ _ hm, hn m (hk.trans hm), repEmbed_next, ih]
    rw [← h', dist_repEmbed, (hf m).dist_eq]
    exact hm'
  obtain ⟨y, hy⟩ := h
  have hy' : RepTo (fun n => f n (repRealizer x n)) y := by
    rw [hy.iff_dist]
    simp only [(hf _).dist_eq]
    exact hx.iff_dist.mp (repTo_realizer x)
  rwa [hy'.limit]

end BlochKato

namespace EN.Geo.Embed

open Langlands

variable (e : G.Embed H)

def project (x : State H A) : State G A :=
  Classical.epsilon fun y => IsGeoProj (Set.range (e.app (A := A))) x (e y)

theorem isGeoProj (x : State H A) :
    IsGeoProj (Set.range (e.app (A := A))) x (e (e.project x)) := by
  apply Classical.epsilon_spec (p := fun y => IsGeoProj _ _ (e y))
  have h := (e.isometry A).geoConvex_range.isGeoProj
    (e.isometry A).isClosedEmbedding.isClosed_range.isComplete (Set.range_nonempty _) x
  obtain ⟨y, hy⟩ := h.1
  exact ⟨y, hy.symm ▸ h⟩

theorem project_min (x : State H A) (y) :
    dist x (e (e.project x)) ≤ dist x (e y) :=
  (e.isGeoProj x).min (Set.mem_range_self y)

theorem project_eq (x : State H A) (y)
    (h : dist x (e y) ≤ dist x (e (e.project x))) : e.project x = y :=
  (e.inj ..).mp ((e.isGeoProj x).fixed (fun _ => e y) (Set.mem_range_self y) h).symm

@[simp]
theorem project_apply (x : State G A) : e.project (e x) = x :=
  e.project_eq _ _ (by simp)

theorem dist_project_le (x y : State H A) : dist (e.project x) (e.project y) ≤ dist x y := by
  simpa only [e.dist_eq] using (e.isGeoProj x).dist_le (e.isGeoProj y)

theorem project_push (g : Gate A B) (x : State H A) :
    e.project (push g x) = push g (e.project x) := by
  apply e.project_eq
  rw [← dist_push g.symm _ (e (e.project _)), push_symm_push, ← e.map_push,
    e.map_push g, dist_push]
  exact e.project_min ..

variable [ReplicaAPI] {d : PosReal}

private theorem repTo_app {u : RepSeq G A} {x} (hx : RepTo (d := d) u x) :
    RepTo (fun n => e (u n)) (repLimit d fun n => e (repRealizer x n)) :=
  repTo_map (fun _ => e.app) (fun _ => e.isometry _) 0 (fun _ _ y => e.map_tens y y) hx

def rep (d : PosReal) : (replica d G).Embed (replica d H) where
  app x := repLimit d fun n => e (repRealizer x n)
  map_zero A := by
    rw [← (e.repTo_app (repTo_zero d G A)).limit]
    simp only [e.map_zero]
    exact (repTo_zero ..).limit
  map_push g x := by
    rw [← (e.repTo_app ((repTo_realizer x).push g)).limit]
    simp only [e.map_push]
    exact ((e.repTo_app (repTo_realizer x)).push g).limit
  map_tens x y := by
    rw [← (e.repTo_app ((repTo_realizer x).tens (repTo_realizer y))).limit]
    simp only [repTens, e.map_push, e.map_tens]
    exact ((e.repTo_app (repTo_realizer x)).tens (e.repTo_app (repTo_realizer y))).limit

  isometry A := by
    refine Isometry.of_dist_eq fun x y => tendsto_nhds_unique
      ((e.repTo_app (repTo_realizer x)).dist (e.repTo_app (repTo_realizer y))) ?_
    simp only [e.dist_eq]
    exact (repTo_realizer x).dist (repTo_realizer y)

theorem repTo_rep {u : RepSeq G A} {x} (hx : RepTo (d := d) u x) :
    RepTo (fun n => e (u n)) (e.rep d x) := e.repTo_app hx

theorem rep_repEmbed {n} (x : State G (_root_.OAI.NumberTheory.Langlands.BlochKato.rep n A)) :
    e.rep d (repEmbed d x) = repEmbed d (e x) := by
  refine tendsto_nhds_unique (e.repTo_rep (repTo_further d x)).tendsto
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [UFrame.omega_le_atTop (eventually_ge_atTop n)] with m hm
  induction m, hm using Nat.le_induction with
  | base => rw [repFurther_self]
  | succ m hm ih =>
    have : e (repNext (repFurther x m)) = repNext (e (repFurther x m)) := e.map_tens _ _
    rw [repFurther_succ _ hm, this, repEmbed_next, ih]

theorem repTo_project {u : RepSeq H A} {x} (hx : RepTo (d := d) u x) :
    RepTo (fun n => e.project (u n)) ((e.rep d).project x) := by
  let E := e.rep d
  let y := E.project x
  let z n := repEmbed d (e.project (u n))
  let v := repRealizer y
  let b n := dist x (repEmbed d (u n)) + repScale d n * dist (u n) (e (v n))
  have hb : Tendsto b UFrame.omega.f (𝓝 (dist x (E y))) := by
    simpa only [dist_self, zero_add] using (tendsto_const_nhds (x := x)).dist hx.tendsto |>.add
      (hx.dist (e.repTo_rep (repTo_realizer y)))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [(hb.pow 2).eventually (gt_mem_nhds
    (lt_add_of_pos_right _ (pow_pos hε 2)))] with n hn
  change dist (z n) y < ε
  rw [dist_comm, ← E.dist_eq]
  have h : dist x (E (z n)) ≤ b n := by
    unfold b z E
    rw [e.rep_repEmbed]
    refine (dist_triangle _ (repEmbed d (u n)) _).trans ?_
    rw [dist_repEmbed]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (e.project_min ..) (repScale_pos ..).le) _
  have h' : dist x (E y) ^ 2 + _ ≤ b n ^ 2 :=
    ((E.isGeoProj x).obtuse _ (Set.mem_range_self (z n))).trans
      (pow_le_pow_left₀ dist_nonneg h _)
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_add_lt_add_left (h'.trans_lt hn))

variable [FlipAPI]

theorem project_repFlipLeft (k) (x : State (replica d H) (A.prod B)) :
    (e.rep d).project (repFlipLeft k x) = repFlipLeft k ((e.rep d).project x) := by
  rw [← (e.repTo_project (FlipAPI.repTo_flipLeft k (repTo_realizer x))).limit]
  simp only [e.project_push]
  exact (FlipAPI.repTo_flipLeft k (e.repTo_project (repTo_realizer x))).limit

theorem project_tens (h : Swap G) (x : State (replica d H) A) (y : State (replica d H) B) :
    (e.rep d).project (x ⊗ₑ y) = (e.rep d).project x ⊗ₑ (e.rep d).project y := by
  let E := e.rep d
  have h' : IsSplit ((e.rep d).project (x ⊗ₑ y)) := by
    apply FlipAPI.split_of_tends h
    simp only [← e.project_repFlipLeft]
    have hc : LipschitzWith 1 (E.project (A := A.prod B)) :=
      lipschitzWith_iff_dist_le_mul.mpr fun a b => by simpa using E.dist_project_le a b
    exact (hc.continuous.tendsto _).comp (FlipAPI.tends_of_split ⟨x, y, rfl⟩)
  obtain ⟨a, b, hab⟩ := h'
  apply (e.rep d).project_eq
  rw [hab, map_tens, map_tens]
  apply le_of_sq_le_sq _ dist_nonneg
  rw [dist_tens_sq, dist_tens_sq]
  exact add_le_add (pow_le_pow_left₀ dist_nonneg (E.project_min x a) _)
    (pow_le_pow_left₀ dist_nonneg (E.project_min y b) _)

end EN.Geo.Embed
end OAI.NumberTheory.Langlands
