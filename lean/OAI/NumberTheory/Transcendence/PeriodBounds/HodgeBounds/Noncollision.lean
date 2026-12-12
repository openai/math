module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ArithmeticNodes

/-!
# Coordinates and noncollision
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Set Filter _root_.Topology Metric

lemma Stem.Clean.not_start {Z : Type} {s : Stem Z} (c : s.Clean)
    (i) (h : i ≠ 0) : s.stop i ≠ .start := by
  by_cases hi : i = Fin.last s.n
  · rw [hi,s.last]; nofun
  · obtain ⟨z,r⟩ := c.inside i h hi
    rw [r]; nofun

variable [Digit] {V : Chapel} {I : Type} {i : I}

lemma TestFamily.node_zero {O : Origin V} (L : TestFamily O) (j t i a u) :
    L.node j t i a 0 u = u := by
  rw [node,Stem.start]; rfl

lemma TestFamily.node_start {O : Origin V} (L : TestFamily O) (j t i a b u)
    (h : (L.stem j a).stop b = .start) :
    L.node j t i a b u = u := by rw [node,h]; rfl

lemma TestFamily.node_swap {O : Origin V} (L : TestFamily O) (j t i a b u u')
    (h : (L.stem j a).stop b ≠ .start) : L.node j t i a b u = L.node j t i a b u' := by
  unfold node
  cases h' : (L.stem j a).stop b <;> first | rfl | contradiction

namespace RouteSelection
variable (g : RouteSelection V)

lemma node_zero (j k) : g.node j k 0 = none := by
  rw [node, Stem.start]; rfl

lemma node_last (j k) : g.node j k (Fin.last _) = some (V.f j).C.aux := by
  rw [node, Stem.last]; rfl

lemma mem_vertices (j z) : z ∈ g.vertices j ↔ ∃ k b, g.node j k b = some z := by
  simp [vertices]

end RouteSelection

namespace Hour
variable {a : Hour V I} {p : a.Choice i} {g : RouteSelection V} {m : Stage V}

lemma node_zero (a : Hour V I) (p : a.Choice i) (g s w j k) :
    a.node p g s w j k 0 = a.arg p j w :=
  TestFamily.node_zero ..

lemma node_start (a : Hour V I) (p : a.Choice i) (g : RouteSelection V) (s w j k b)
    (h : (g.L.stem j k).stop b = .start) :
    a.node p g s w j k b = a.arg p j w :=
  TestFamily.node_start _ _ _ _ _ _ _ h

lemma node_last (a : Hour V I) (p : a.Choice i) (g s w j k) :
    a.node p g s w j k (Fin.last _) = (V.f j).P.aux (a.place p s) := by
  rw [node, TestFamily.node, Stem.last]
  rfl

lemma Acts.plays (h : a.Acts p g) (s : ℂ) (hs : ‖s‖ < g.r) (j) :
    g.L.Fast g.δ (a.scene p g.key g.c s) j (a.star p g s j) :=
  (g.performs j _ (h s hs)).self_of_nhds.2

lemma Acts.at_star (h : a.Acts p g) (s : ℂ) (hs : ‖s‖ < g.r) (j) :
    a.At p j s g.c (a.star p g s j) :=
  (h.plays s hs j).1

lemma Acts.continuous_star (h : a.Acts p g) (ha : a.AdmissibleStage m) (fit : g.Fits m)
    (s : ℂ) (hs : ‖s‖ < g.r) (j) :
    ContinuousAt (fun t => a.star p g t j) s :=
  (g.performs j _ (h s hs)).self_of_nhds.1.comp
    (((ha.cont p).continuousAt (isOpen_ball.mem_nhds (by simpa using hs.trans_le fit.sub))).prodMk
      continuousAt_const)

lemma Track.key {loc D} (h : a.Track p loc D m.size) (ha : a.AdmissibleStage m) (key : Key V)
    (s : ℂ) (hs : ‖s‖ < m.size) :
    loc (a.place p s) key = p.σ (a.b key) := by
  have hc : ContinuousOn (fun t => key.showAt (loc (a.place p t))) (ball 0 m.size) :=
    fun t ht => tendsto_subtype_rng.mpr (h.analytic t (by simpa using ht) key).continuousAt.continuousWithinAt
  have eq := (convex_ball (0 : ℂ) m.size).isPreconnected.constant hc
    (x := s) (by simpa using hs) (mem_ball_self m.size_pos)
  rw [ha.zero p,h.start] at eq
  exact congrArg Subtype.val eq

lemma Holds.node {loc D} (h : a.Holds p loc D m.size g.O)
    (ha : a.AdmissibleStage m) (s : ℂ) (hs : ‖s‖ < m.size) (w j k b) :
    a.node p g s w j k b =
      (g.node j k b).elim (a.arg p j w) (loc (a.place p s)) := by
  rw [Hour.node, TestFamily.node, RouteSelection.node]
  cases (g.L.stem j k).stop b with
  | start => rfl
  | aux => exact ((h.shown j).aux _ (h.lands _ hs)).symm
  | mid z =>
    change _ = loc _ (_ - _)
    rw [map_sub,TiltedLaw.map,h.toTrack.key ha _ _ hs,h.center s hs j]
    rfl

lemma TunedIn.node_hole (ht : a.TunedIn p g) {s : ℂ} (hs : ‖s‖ < g.r)
    (w j k b) (hb : (g.L.stem j k).stop b ≠ .start) (d) :
    g.δ < dist (a.node p g s w j k b) ((V.f j).hole d (a.place p s)) := by
  rw [node,TestFamily.node_swap _ _ _ _ _ _ _ 0 hb]
  exact (ht s hs).holes _ k b hb d

theorem TunedIn.clearance (ht : a.TunedIn p g) (ha : a.AdmissibleStage m) (fit : g.Fits m)
    {s w : ℂ} (hs : ‖s‖ < g.r) (hw : ‖w‖ < m.r) (j k b) :
    ball (a.node p g s w j k b) (min g.δ (min (‖w‖/2) m.size)) ⊆
      ((V.f j).P.U (a.place p s) : Set ℂ) := by
  by_cases h : (g.L.stem j k).stop b = .start
  · rw [node_start _ _ _ _ _ _ _ _ h]
    exact (ball_subset_ball (min_le_right ..)).trans (ha.clearance p j s w (hs.trans_le fit.sub) hw)
  intro z hz
  refine ((V.f j).puncturedLine ..).mpr fun d e => ?_
  rw [e,mem_ball,dist_comm] at hz
  exact ((ht.node_hole hs w j k b h d).not_ge (hz.le.trans (min_le_left ..)))

theorem TunedIn.gap (ht : a.TunedIn p g) (ha : a.AdmissibleStage m)
    {s w : ℂ} (hs : ‖s‖ < g.r) (hw : ‖w‖ < m.r)
    (test : (w = g.c ∧ g.L.strict) ∨ 2 * m.C * ‖w‖ ≤ g.δ/2)
    (j k) (b : Fin (g.len j k)) :
    g.δ / 2 < dist (a.node p g s w j k b.castSucc) (a.node p g s w j k b.succ) := by
  unfold node
  rcases test with ⟨rfl,strict⟩|test
  · exact (half_lt_self g.positive).trans ((ht s hs).at_c strict j k b)
  let z (d) := g.L.node j (a.place p s) (p.σ (a.b g.key)) k d
  let u := a.arg p j w
  have hd (d) : dist (z d 0) (z d u) ≤ g.δ / 2 := by
    unfold z
    by_cases h : (g.L.stem j k).stop d = .start
    · rw [TestFamily.node_start _ _ _ _ _ _ 0 h,TestFamily.node_start _ _ _ _ _ _ u h,dist_zero_left]
      exact (ha.in_pen p j w hw).1.trans test
    · rw [TestFamily.node_swap _ _ _ _ _ _ 0 u h,dist_self]
      exact (half_pos g.positive).le
  have h : g.δ < dist (z b.castSucc 0) (z b.succ 0) := (ht s hs).gaps j k b
  by_cases q : (g.L.stem j k).stop b.succ = .start
  · have r : (g.L.stem j k).stop b.castSucc ≠ .start := by
      intro r
      dsimp only [z] at h
      rw [TestFamily.node_start _ _ _ _ _ _ _ r,TestFamily.node_start _ _ _ _ _ _ _ q,dist_self] at h
      exact h.not_ge g.positive.le
    rw [TestFamily.node_swap _ _ _ _ _ _ _ 0 r,dist_comm]
    rw [dist_comm] at h
    change _ < dist (z b.succ u) (z b.castSucc 0)
    linarith [dist_triangle (z b.succ 0) (z b.succ u) (z b.castSucc 0), hd b.succ]
  · rw [TestFamily.node_swap _ _ _ _ _ _ _ 0 q]
    change _ < dist (z b.castSucc u) (z b.succ 0)
    linarith [dist_triangle (z b.castSucc 0) (z b.castSucc u) (z b.succ 0), hd b.castSucc]

end Hour

def RouteSelection.NodesBounded (g : RouteSelection V) (m : Stage V) (M : ℝ) : Prop :=
  ∀ {I : Type} (a : Hour V I), a.AdmissibleStage m →
    ∀ ⦃i⦄ (p : a.Choice i) {s w : ℂ}, ‖s‖ < m.size → ‖w‖ < m.r →
      ∀ j k b, ‖a.node p g s w j k b‖ ≤ M

theorem RouteSelection.bound (g : RouteSelection V) (m : Stage V) :
    ∀ᶠ M in atTop, g.NodesBounded m M := by
  have bd : ∀ᶠ M : ℝ in atTop, ∀ j k b (key : TiltedLaw.wind),
      ∀ t ∈ m.S, ‖g.L.node j t key k b 0‖ ≤ M := by
    rw [eventually_all]; intro j; rw [eventually_all]; intro k
    rw [eventually_all]; intro b; rw [eventually_all]; intro key
    have hc : Continuous (fun t => g.L.node j t key k b 0) :=
      (g.L.continuous_node j k b continuous_const).comp
        (show Continuous (fun t : V.T => (t,key,(0 : V.J → ℂ))) by fun_prop)
    obtain ⟨M,hM⟩ := m.compact.exists_bound_of_continuousOn hc.continuousOn
    exact (eventually_ge_atTop M).mono fun _ h t ht => (hM t ht).trans h
  filter_upwards [bd,eventually_ge_atTop (2*m.C*m.r)] with M bd h
  intro I a ha i p s w hs hw j k b
  by_cases hb : (g.L.stem j k).stop b = .start
  · rw [Hour.node_start _ _ _ _ _ _ _ _ hb]
    exact (ha.in_pen p j w hw).1.trans ((mul_le_mul_of_nonneg_left hw.le
      (mul_nonneg (by norm_num) m.pos.le)).trans h)
  rw [Hour.node,TestFamily.node_swap _ _ _ _ _ _ _ 0 hb]
  exact bd j k b (g.key.showAt (p.σ.comp a.b)) _ (ha.lands p _ hs)

namespace Hour
variable {a : Hour V I} {p : a.Choice i} {g : RouteSelection V} {m : Stage V}

theorem Anchored.vertices (ha : a.Anchored m g.O) (ht : a.TunedIn p g)
    {M : ℝ} (bd : g.NodesBounded m M) {j : V.J} {z} (hz : z ∈ g.vertices j) :
    ‖p.σ (a.b z)‖ ≤ M ∧ ∀ d : (V.f j).C.holes, g.δ < dist (p.σ (a.b z)) (p.σ (a.b d)) := by
  obtain ⟨k,b,hz⟩ := (g.mem_vertices ..).mp hz
  obtain ⟨loc,D,h⟩ := ha.holds p
  have hs : ‖(0 : ℂ)‖ < m.size := by simpa using m.size_pos
  have hnode := h.node ha.toAdmissibleStage 0 hs 0 j k b
  rw [hz,ha.zero,h.start] at hnode
  change _ = p.σ (a.b z) at hnode
  rw [← hnode]
  refine ⟨bd a ha.toAdmissibleStage p hs (by simpa using m.good) j k b, fun d => ?_⟩
  have hd := (h.shown j).hole d _ (h.lands _ hs)
  rw [ha.zero,h.start,← ha.zero p,RingHom.comp_apply] at hd
  rw [hd]
  apply ht.node_hole (by simpa using g.good)
  intro hb
  rw [RouteSelection.node,hb] at hz
  cases hz

theorem AdmissibleStage.anchored (ha : a.AdmissibleStage m) : a.Anchored m 0 := by
  refine ⟨ha, fun p => ?_⟩
  obtain ⟨loc,D,h⟩ := ha.track p
  exact ⟨_, _, h, fun _ _ _ => map_zero _⟩

/-- H absolute origin. -/
theorem AdmissibleStage.anchored_static (ha : a.AdmissibleStage m) (static : ∀ t z, V.flow t z = t)
    (O : Origin V) (hO : ∀ ⦃i⦄ (p : a.Choice i) j, p.σ (a.b (O.center j)) =
      O.loc j (a.stop p).t) :
    a.Anchored m O := by
  refine ⟨ha, fun p => ?_⟩
  obtain ⟨loc,D,h⟩ := ha.track p
  exact ⟨_,_,h,fun s _ j => by rw [place,static,h.start]; exact hO p j⟩

end Hour

-- HeightSpread.anchored in StageProof.

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
