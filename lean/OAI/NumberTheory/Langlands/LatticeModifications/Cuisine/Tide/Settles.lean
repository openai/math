module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Table

/-!
# Settling cuts after sampling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open Stereo Filter
open scoped Ac Topology

variable {I J : Type} {U : UFrame I} {W : UFrame J}
variable {N : J → Type} {V : ∀ j, UFrame (N j)}

abbrev slice (π : (W.bind V).Reindex U) (j) (k : N j) : I :=
  π ⟨j,k⟩

variable [Serre.Available.{0}]
variable (H : I → Heart) (π : (W.bind V).Reindex U)
variable (X : ∀ i, (H i).C)

abbrev mesa (U : UFrame I) (H : I → Heart) (X : ∀ i, (H i).C) : Table I :=
  ⟨U,H,X⟩

abbrev island (j : J) : Table (N j) :=
  ⟨V j, fun k => H (slice π j k), fun k => X (slice π j k)⟩

local notation "P" => mesa U H X
local notation "R" => island H π X

def Settles (a : (P).Result) (b : ∀ j, (R j).Result) :=
  ∃ p : (P).Domain, (P).vote p = a ∧
    Tendsto (fun j => dist ((R j).vote (fun k => p (slice π j k))) (b j)) W.f (𝓝 0)

variable {H π X}

omit [Serre.Available] in
theorem rows_tendsto_iff {D : Type*} [PseudoMetricSpace D] {Y : Sigma N → D} {y : J → D} (z : D)
    (h : ∀ᶠ j in W.f, Tendsto (fun k => Y ⟨j,k⟩) (V j).f (𝓝 (y j))) :
    Tendsto Y (W.bind V).f (𝓝 z) ↔ Tendsto y W.f (𝓝 z) := by
  constructor
  · intro hz
    rw [Metric.tendsto_nhds] at *
    intro ε p
    filter_upwards [h,W.eventually_bind.mp (hz _ (half_pos p))] with j v u
    exact lt_of_le_of_lt (le_of_tendsto (v.dist tendsto_const_nhds)
      (u.mono fun _ hu => hu.le)) (half_lt_self p)
  · intro hz
    rw [Metric.tendsto_nhds] at *
    intro ε p
    rw [W.eventually_bind]
    filter_upwards [h,hz _ p] with j v u
    exact v.eventually (Metric.isOpen_ball.mem_nhds u)

omit [Serre.Available] in
theorem slice_eventually (π : (W.bind V).Reindex U) {A : I → Prop}
    (h : ∀ᶠ i in U.f, A i) : ∀ᶠ j in W.f, ∀ᶠ k in (V j).f, A (slice π j k) :=
  W.eventually_bind.mp (π.tendsto.eventually h)

omit [Serre.Available] in
theorem island_ok (π : (W.bind V).Reindex U) (h : (P).Ok) :
    ∀ᶠ j in W.f, (island H π X j).Ok := by
  obtain ⟨c,h⟩ := h
  exact (slice_eventually π h).mono fun j w => ⟨c,w⟩

private lemma near_p {p q : (P).Domain}
    (ok : (P).Ok) (e : (P).vote p = (P).vote q) :
    Tendsto (fun j => dist ((R j).vote (fun k => p (slice π j k)))
      ((R j).vote (fun k => q (slice π j k)))) W.f (𝓝 0) := by
  have t := (P).resonance ok p q
  rw [e,dist_self] at t
  refine (rows_tendsto_iff _ ?_).mp (t.comp π.tendsto)
  filter_upwards [island_ok π ok] with j g
  exact (R j).resonance g _ _

omit [Serre.Available] in
private lemma triangle {A : J → Type} [∀ j, PseudoMetricSpace (A j)]
    {x y z : ∀ j, A j} (h : Tendsto (fun j => dist (x j) (y j)) W.f (𝓝 0))
    (k : Tendsto (fun j => dist (y j) (z j)) W.f (𝓝 0)) :
    Tendsto (fun j => dist (x j) (z j)) W.f (𝓝 0) := by
  have t := h.add k
  rw [add_zero] at t
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_triangle ..) t

lemma Settles.near {a : (P).Result} {b : ∀ j, (R j).Result} {p : (P).Domain} (h : Settles H π X a b)
    (ok : (P).Ok) (e : (P).vote p = a) :
    Tendsto (fun j => dist ((R j).vote (fun k => p (slice π j k))) (b j)) W.f (𝓝 0) := by
  obtain ⟨q,rfl,h⟩ := h
  exact triangle (near_p ok e) h

variable {a c : (mesa U H X).Result} {b d : ∀ j, (island H π X j).Result}

lemma Settles.congr (h : Settles H π X a b) (e : ∀ᶠ j in W.f, b j = d j) :
    Settles H π X a d := by
  obtain ⟨p,g,t⟩ := h
  exact ⟨p,g,t.congr' (e.mono fun _ e => congrArg _ e)⟩

lemma Settles.top (ok : (P).Ok) : Settles H π X ⊤ (fun _ => ⊤) := by
  refine ⟨⊤, (P).top ok, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [island_ok π ok] with j g
  change (0 : ℝ) = dist ((R j).vote ⊤) ⊤
  rw [(R j).top g,dist_self]

lemma Settles.inf (h : Settles H π X a b) (k : Settles H π X c d)
    (ok : (P).Ok) :
    Settles H π X (a ⊓ c) (fun j => b j ⊓ d j) := by
  obtain ⟨p,rfl,t⟩ := h
  obtain ⟨q,rfl,u⟩ := k
  refine ⟨_, (P).inf ok p q, ?_⟩
  have s := t.add u
  rw [add_zero] at s
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ s
  filter_upwards [island_ok π ok] with j g
  dsimp
  refine le_trans ?_ (dist_sup_add_dist_inf ..)
  rw [← (R j).inf g]
  exact le_add_of_nonneg_left dist_nonneg

lemma Settles.infs {D : Type*} {s : Finset D} {a : D → (P).Result}
    {b : D → ∀ j, (R j).Result}
    (h : ∀ i ∈ s, Settles H π X (a i) (b i)) (ok : (P).Ok) :
    Settles H π X (s.inf a) (fun j => s.inf (b · j)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.inf_empty]
    exact .top ok
  | insert a s _ ih =>
    simp only [Finset.inf_insert]
    exact .inf (h a (Finset.mem_insert_self ..)) (ih fun i e => h i (Finset.mem_insert_of_mem e)) ok

variable {Y : ∀ i, (H i).C} (f : ∀ i, Mor (X i) (Y i))

local notation "Q" => mesa U H Y
local notation "planX" => Heart.plan U H

private theorem vote_push (hx : (P).Ok) (hy : (Q).Ok) (p : (P).Domain) :
    (Q).vote (fun i => (f i).push (p i)) = ((planX).totalMap X Y f).push ((P).vote p) := by
  apply ((planX).totalIso Y hy).hom_monic.push_injective
  rw [← Mor.seq_push, (planX).totalMap_hom X Y hx hy, Mor.seq_push]
  rw [(Q).push, (P).push]
  exact (planX).sub_push ((planX).obj X hx) ((planX).obj Y hy) f p

private theorem vote_pull (hx : (P).Ok) (hy : (Q).Ok) (q : (Q).Domain) :
    (P).vote (fun i => (f i).pull (q i)) = ((planX).totalMap X Y f).pull ((Q).vote q) := by
  rw [(Q).vote_eq hy, (P).vote_eq hx, ← Mor.seq_pull,
      (planX).totalMap_hom X Y hx hy, Mor.seq_pull, ← (planX).sub_pull]

lemma Settles.push (h : Settles H π X a b)
    (hx : (P).Ok) (hy : (Q).Ok) :
    Settles H π Y (((planX).totalMap X Y f).push a)
      (fun j => ((Heart.plan (V j) (fun k => H (slice π j k))).totalMap
        (fun k => X (slice π j k)) (fun k => Y (slice π j k))
        (fun k => f (slice π j k))).push (b j)) := by
  obtain ⟨p,rfl,t⟩ := h
  refine ⟨_, vote_push f hx hy p, squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ t⟩
  filter_upwards [island_ok π hx,island_ok π hy] with j x y
  have r := @vote_push (N j) (V j) _ (fun k => H (slice π j k))
    (fun k => X (slice π j k)) (fun k => Y (slice π j k))
    (fun k => f (slice π j k)) x y (fun k => p (slice π j k))
  rw [r]
  exact Mor.dist_push_le ..

lemma Settles.pull {a : (Q).Result} {b : ∀ j, (island H π Y j).Result}
    (h : Settles H π Y a b)
    (hx : (P).Ok) (hy : (Q).Ok) :
    Settles H π X (((planX).totalMap X Y f).pull a)
      (fun j => ((Heart.plan (V j) (fun k => H (slice π j k))).totalMap
        (fun k => X (slice π j k)) (fun k => Y (slice π j k))
        (fun k => f (slice π j k))).pull (b j)) := by
  obtain ⟨p,rfl,t⟩ := h
  refine ⟨_, vote_pull f hx hy p, squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ t⟩
  filter_upwards [island_ok π hx,island_ok π hy] with j x y
  have r := @vote_pull (N j) (V j) _ (fun k => H (slice π j k))
    (fun k => X (slice π j k)) (fun k => Y (slice π j k))
    (fun k => f (slice π j k)) x y (fun k => p (slice π j k))
  rw [r]
  exact Mor.dist_pull_le ..

private theorem vote_len (t : Table I) (ok : t.Ok) :
    Tendsto (fun i => len _ (t.X i)) t.U.f (𝓝 (len _ t.total)) := by
  have h := t.mint ok (fun _ => ⊤)
  simp_rw [Sb.rk_top] at h
  rw [← Sb.rk_top, ← t.top ok]
  exact h

lemma island_len (ok : (P).Ok) :
    Tendsto (fun j => len _ (R j).total) W.f (𝓝 (len _ (P).total)) := by
  refine (rows_tendsto_iff _ ?_).mp ((vote_len P ok).comp π.tendsto)
  filter_upwards [island_ok π ok] with j g
  exact vote_len _ g

lemma Settles.vanish (ok : (P).Ok) (z : len _ (P).total = 0) : Settles H π X a b := by
  obtain ⟨p,rfl⟩ := (P).surjective ok a
  refine ⟨p,rfl,squeeze_zero (fun _ => dist_nonneg) ?_ (z ▸ island_len (π := π) ok)⟩
  intro j
  rw [dist_eq_rdist,rdist_eq,← Sb.rk_top]
  exact (sub_le_self _ (by rw [← Sb.rk_bot (R j).total]; exact rk_mono bot_le)).trans (rk_mono le_top)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
