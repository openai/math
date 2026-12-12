module

public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Recurrence.Tree
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Joint projections by orbit trees

For an arbitrary family of nonexpansive maps on a CAT space, the common fixed point
projection can be obtained using just chords, given maps, and limits. Even jointly
for two inputs: there is one finite expression approximating simultaneously.

Hypotheses: a common fixed point exists, and the generated chordal orbit has complete
closure.
-/

open Filter Topology

namespace OAI.NumberTheory.Transcendence.Schanuel.Recurrence

open CAT
open scoped unitInterval

noncomputable section

variable {X Y A : Type*} [MetricSpace X] [Space X] [MetricSpace Y] [Space Y]

@[expose] public section

def fixed (T : A → X → X) : Set X := {x | ∀ a, T a x = x}

def orbit (T : A → X → X) (x : X) : Set X := Set.range (Tree.run T chord x)

structure Stable (T : A → X → X) (x : X) : Prop where
  contract (a : A) (v w : X) : dist (T a v) (T a w) ≤ dist v w
  nonempty : (fixed T).Nonempty
  complete : IsComplete (closure (orbit T x))

end

variable {T : A → X → X} {S : A → Y → Y} {x : X} {y : Y}

private theorem Stable.lip (h : Stable T x) (a : A) : LipschitzWith 1 (T a) :=
  .of_dist_le_mul fun v w => by simpa using h.contract a v w

private theorem Stable.geoFixed (h : Stable T x) : Geoconvex (fixed T) :=
  fun _ hv _ hw t a => Geoconvex.fixed (h.lip a) (hv a) (hw a) t

private theorem Stable.closedFixed (h : Stable T x) : IsClosed (fixed T) := by
  rw [fixed, Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_eq (h.lip a).continuous continuous_id

private theorem self_orbit : x ∈ orbit T x :=
  ⟨.leaf, by rw [Tree.run]⟩

private theorem geoOrbit : Geoconvex (orbit T x) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ t
  exact ⟨.chord a b t, by rw [Tree.run]⟩

private theorem Stable.maps (h : Stable T x) (a : A) :
    Set.MapsTo (T a) (closure (orbit T x)) (closure (orbit T x)) :=
  Set.MapsTo.closure (by
    rintro _ ⟨c, rfl⟩
    exact ⟨.node a c, by rw [Tree.run]⟩) (h.lip a).continuous

private theorem Stable.exists_min (h : Stable T x) :
    ∃ p ∈ closure (orbit T x), Projects (fixed T) x p := by
  let s := closure (orbit T x)
  have hs : x ∈ s := subset_closure self_orbit
  have gs : Geoconvex s := geoOrbit.closure
  have ps := gs.projects h.complete ⟨_, hs⟩
  have inv {z} (hz : z ∈ fixed T) : project s z ∈ s ∩ fixed T := by
    refine ⟨(ps z).mem, fun a => (ps z).unique (h.maps a (ps z).mem) ?_⟩
    simpa only [hz a] using h.contract a z (project s z)
  obtain ⟨u, hu⟩ := h.nonempty
  have hp := (gs.inter h.geoFixed).projects (by
      intro f cf hf
      have := cf.1
      obtain ⟨z, hz, hzf⟩ := h.complete f cf (hf.trans (principal_mono.mpr Set.inter_subset_left))
      exact ⟨z, ⟨hz, h.closedFixed.mem_of_tendsto (show Tendsto id f (𝓝 z) by rwa [tendsto_id'])
        (Eventually.mono (le_principal_iff.mp hf : ∀ᶠ x in f, x ∈ s ∩ fixed T) fun _ hy => hy.2)⟩, hzf⟩)
    ⟨_, inv hu⟩ x
  refine ⟨_, hp.mem.1, hp.mem.2, ?_⟩
  refine fun _ hz => (quad_dist (fixed T) x).variance h.geoFixed hp.mem.2
    (isMinOn_iff.mpr fun z hz => ?_) hz
  refine pow_le_pow_left₀ dist_nonneg ((hp.dist_le (inv hz)).trans ?_) _
  simpa only [project_self hs] using (ps x).contract (ps z)

public theorem Stable.projects (h : Stable T x) :
    Projects (fixed T) x (project (fixed T) x) := by
  obtain ⟨p, -, hp⟩ := h.exists_min
  rw [project, dite_eq_left (show ∃ p, Projects (fixed T) x p from ⟨p, hp⟩)]
  exact Exists.choose_spec _

private theorem Stable.in_orbit (h : Stable T x) :
    project (fixed T) x ∈ closure (orbit T x) := by
  obtain ⟨p, hp, hproj⟩ := h.exists_min
  rwa [hproj.unique h.projects.mem (h.projects.dist_le hproj.mem)]

section prod
open WithLp

local notation "Z" => WithLp 2 (X × Y)

omit [Space X] [Space Y] in
private theorem sq (p q : Z) :
    dist p q ^ 2 = dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2 := by
  rw [prod_dist_eq_add (by norm_num)]
  norm_num
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]

local instance : Space Z where
  segment p q t := by
    refine ⟨toLp _ (chord p.fst q.fst t, chord p.snd q.snd t), ?_⟩
    intro r
    simp [sq]
    linear_combination cn p.fst q.fst t r.fst + cn p.snd q.snd t r.snd

private theorem chord_eq (p q : Z) (t : I) :
    chord p q t = toLp _ (chord p.fst q.fst t, chord p.snd q.snd t) := by
  have h0 := unitInterval.nonneg t
  have h1 := unitInterval.one_minus_nonneg t
  symm
  apply eq_chord <;> refine le_of_sq_le_sq ?_ (by positivity) <;>
    simp [mul_pow, sq, mul_add]

private def pair (T : A → X → X) (S : A → Y → Y) (a : A) (p : Z) : Z :=
  toLp 2 (T a p.fst, S a p.snd)

private theorem run_pair (t : Tree A) :
    t.run (pair T S) chord (toLp 2 (x, y)) =
      toLp 2 (t.run T chord x, t.run S chord y) := by
  induction t with
  | leaf => simp only [Tree.run]
  | node _ _ h => rw [Tree.run, Tree.run, Tree.run, h]; rfl
  | chord _ _ _ h k => rw [Tree.run, Tree.run, Tree.run, h, k, chord_eq]; rfl

omit [MetricSpace X] [MetricSpace Y] [Space X] [Space Y] in
private theorem mem_pair {p : Z} :
    p ∈ fixed (pair T S) ↔ p.fst ∈ fixed T ∧ p.snd ∈ fixed S :=
  ⟨fun h => ⟨fun a => congrArg WithLp.fst (h a), fun a => congrArg WithLp.snd (h a)⟩,
    fun h a => by rw [pair, h.1, h.2]; rfl⟩

private theorem Stable.paired (h : Stable T x) (k : Stable S y) :
    Stable (pair T S) (toLp 2 (x, y)) where
  contract a p q := by
    refine le_of_sq_le_sq ?_ dist_nonneg
    rw [sq, sq p q]
    exact add_le_add (pow_le_pow_left₀ dist_nonneg (h.contract a p.fst q.fst) _)
      (pow_le_pow_left₀ dist_nonneg (k.contract a p.snd q.snd) _)
  nonempty := h.nonempty.elim fun m hm => k.nonempty.elim fun n hn =>
    ⟨toLp 2 (m, n), mem_pair.mpr ⟨hm, hn⟩⟩
  complete := by
    let O := closure (orbit (pair T S) (toLp 2 (x, y)))
    intro f cf hf
    have := cf.1
    have uf : UniformContinuous (WithLp.fst : Z → X) :=
      uniformContinuous_fst.comp (prod_uniformContinuous_ofLp 2 X Y)
    have us : UniformContinuous (WithLp.snd : Z → Y) :=
      uniformContinuous_snd.comp (prod_uniformContinuous_ofLp 2 X Y)
    have m₁ : Set.MapsTo WithLp.fst O (closure (orbit T x)) :=
      Set.MapsTo.closure (by rintro _ ⟨t, rfl⟩; rw [run_pair]; exact ⟨t, rfl⟩) uf.continuous
    have m₂ : Set.MapsTo WithLp.snd O (closure (orbit S y)) :=
      Set.MapsTo.closure (by rintro _ ⟨t, rfl⟩; rw [run_pair]; exact ⟨t, rfl⟩) us.continuous
    have hf' : ∀ᶠ z in f, z ∈ O := le_principal_iff.mp hf
    obtain ⟨p, -, hp⟩ := h.complete _ (cf.map uf) (le_principal_iff.mpr (hf'.mono m₁))
    obtain ⟨q, -, hq⟩ := k.complete _ (cf.map us) (le_principal_iff.mpr (hf'.mono m₂))
    have hlim : Tendsto id f (𝓝 (toLp 2 (p, q))) :=
      ((prod_continuous_toLp 2 X Y).tendsto (p, q)).comp
        ((show Tendsto WithLp.fst f _ from hp).prodMk_nhds hq)
    exact ⟨_, isClosed_closure.mem_of_tendsto hlim hf', tendsto_id'.mp hlim⟩

private theorem projPair (h : Stable T x) (k : Stable S y) :
    project (fixed (pair T S)) (toLp 2 (x, y)) =
      toLp 2 (project (fixed T) x, project (fixed S) y) := by
  symm
  let a := project (fixed (pair T S)) (toLp 2 (x, y))
  have hp := (h.paired k).projects
  refine hp.unique (mem_pair.mpr ⟨h.projects.mem, k.projects.mem⟩)
    (le_of_sq_le_sq ?_ dist_nonneg)
  rw [sq, sq (q := a)]
  obtain ⟨h₁, h₂⟩ := mem_pair.mp hp.mem
  exact add_le_add (pow_le_pow_left₀ dist_nonneg (h.projects.dist_le h₁) _)
    (pow_le_pow_left₀ dist_nonneg (k.projects.dist_le h₂) _)

/-- Simultaneous approximation by common expressions. -/
public theorem Stable.approx (h : Stable T x) (k : Stable S y) :
    ∃ t : ℕ → Tree A, Tendsto (fun n => (t n).run T chord x) atTop (𝓝 (project (fixed T) x))
      ∧ Tendsto (fun n => (t n).run S chord y) atTop (𝓝 (project (fixed S) y)) := by
  have h' := (h.paired k).in_orbit
  rw [projPair h k] at h'
  obtain ⟨p, hp, hlim⟩ := mem_closure_iff_seq_limit.mp h'
  choose t ht using hp
  rw [← funext ht] at hlim
  simp only [run_pair] at hlim
  have h'' := ((prod_continuous_ofLp 2 X Y).tendsto _).comp hlim
  exact ⟨t, (continuous_fst.tendsto _).comp h'', (continuous_snd.tendsto _).comp h''⟩

end prod

end
end OAI.NumberTheory.Transcendence.Schanuel.Recurrence
