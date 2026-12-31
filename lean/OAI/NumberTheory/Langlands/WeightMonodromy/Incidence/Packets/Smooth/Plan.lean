module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets.Venue
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.IncidenceLaw.AtlasGraph
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Rail
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Dot

/-!
# Smooth loom

Stitching a smooth packet from near squares and far incidence.

* The layout of low vertices is chosen according to the far graph,
  giving it the sharp defect.
* Near squares have possibly larger low observations; to stitch it suffices
  for our layout to be settled on these, so there is no conflict.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets.Smooth

open Real

variable {K K₀ : GField} {C : Ac.{0}} [Abel C] [Measured C] {X : C}
variable {V ι κ α β : Type}
variable [Fintype V] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]

variable (le : K₀ ≤ K) (bad : Set (FinPlace ℚ)) (η μ T c : ℝ)
variable (P : Route V K.G) (A : Atlas K.G (Sb X)) (reg : Finset K.G → Prop)

/-- Compatible square with near partner. -/
def Near (Q : Meshed K.G ι) (U : Meshed K.G κ) (Y : U.Vert → Sb X) : Prop :=
  ∃ Z m n E w, Square (len C).sb Z m Y n E w (rapid T / 112) ∧
    A.low Q ≤ Z ∧
    ∀ z i, 0 < w z i → ∃ v, P.Link Q U z i v

variable (Q : K₀.G → Meshed K.G ι) (U : K₀.G → Meshed K.G κ)
variable (F : Meshed K.G α) (G : Meshed K.G β)

structure Loom : Prop where
  μ_pos : 0 < μ
  μ_le : 2*μ ≤ T
  center : c ∈ Set.Icc (0:ℝ) 1
  slope_low (a) : ∀ x ∈ (Q a).I, x ∈ Set.Icc c (c + exp (-η*T))
  slope_high (a) : ∀ x ∈ (U a).I, |x + η*T| ≤ T ^ (0.7 : ℝ)
  slope_far : ∀ x ∈ F.I, |x + T| ≤ μ + 4
  label_low (a) : ∀ x ∈ (Q a).S, GField.res le x = a
  label_high (a) : ∀ x ∈ (U a).S, GField.res le x = a
  sight (a) : ∀ x ∈ (Q a).I, ∀ t : ℝ, |t - T| ≤ μ → x - t ∈ F.I
  all (x) : x ∈ F.S
  horiz : F.horiz = 2 * (μ + 4)
  vol : P.vol = 1
  size : len C X = 1
  ε : 14 * P.ε ≤ sharp η T
  ε' : P.ε ≤ rapid T / 112
  sharp_one : sharp η T ≤ 1
  regular : P.Regular reg
  law : IncidenceLaw P (len C).sb A reg
  screen : P.Screen bad T
  reg_far : reg F.S
  reg_spare : reg G.S
  disj : Disjoint F.region G.region
  far (a) : P.Connection (Q a) F
  spare (a) : P.Connection (Q a) G
  high (b) : (U b).Good
  fine (b) : (U b).Fine P.η
  near (b) : ∃ Y, ∀ a, Near T P A (Q a) (U b) Y

namespace Loom

variable {le bad η μ T c P A reg Q U F G}
variable (h : Loom le bad η μ T c P A reg Q U F G)
include h

lemma graph : RankMotion.Graph (sharp η T) K₀.d
    (fun i : Σ a, (Q a).Vert => A.low (Q i.1) i.2)
    (fun i => P.lowProb (Q i.1) F i.2) := by
  let := Fintype.ofFinite K₀.G
  apply h.law.graph_low _ _ h.regular _ h.sharp_one _
    Q h.disj h.far h.spare h.reg_far h.reg_spare
  · exact (len C).sb_bot _
  · rw [h.vol]
    exact ((len C).sb_top X).trans h.size
  · linarith only [h.ε, h.regular.ε_pos]
  · rw [← Nat.card_eq_fintype_card, K₀.card_G]

omit [Fintype β] in
lemma tickets (a) (z : (Q a).Vert) :
    ∃ (p : F.Vert → FinPlace ℚ) (r : ℝ),
      (∀ i, P.lowProb (Q a) F z i ≠ 0 →
        Link bad T (Q a).pins F.pins z i (p i)) ∧
      |r - (2 * (μ + 4))⁻¹| ≤ sharp η T ∧
      ∀ q : FinPlace ℚ, |log q.q - T| ≤ μ →
        ∑ i, ({q} : Set _).indicator (fun _ => P.lowProb (Q a) F z i) (p i) =
          r * weight q := by
  have conn := h.far a
  obtain ⟨t, ht⟩ := h.screen.ticket h.regular.toRanged conn.lowGood
    conn.low.quality.fine conn.high.quality.fine
  have he : P.ε ≤ 1 / 2 := by linarith only [h.ε, h.sharp_one]
  obtain ⟨r, hr, mass⟩ := conn.low_rate ht h.screen h.regular h.reg_far he h.all z
  refine ⟨fun i => t (z,i), r, ?_, ?_, ?_⟩
  · intro i hp
    obtain ⟨_, l⟩ := Route.lowProb_link hp
    exact h.screen.link ht conn.lowGood conn.high.quality.fine l
  · rw [← h.horiz]
    apply hr.trans
    apply le_trans (div_le_self (by linarith only [h.regular.ε_pos])
      (by rw [h.horiz]; linarith only [h.μ_pos]))
    linarith only [h.ε, h.regular.ε_pos]
  · intro q hq
    apply mass q _ (h.sight a _ (conn.lowGood.pin_mem z) _ hq)
    rw [abs_le] at hq
    constructor <;> linarith only [hq, h.μ_le, h.μ_pos]

omit [Fintype α] [Fintype β] in
private lemma stitches
    (x : ∀ a, Layout X (Q a).Vert)
    (hx : ∀ a, Settled (x a) (A.low (Q a)) (rapid T / 112))
    (b) :
    ∃ y : Layout X (U b).Vert, y.defect (len C) ≤ rapid T ∧
      ∀ a, Nonempty (Stitch bad T ((Q a).row (x a)) ((U b).row y)) := by
  obtain ⟨Y, sq⟩ := h.near b
  obtain ⟨y, hy⟩ : ∃ y, Settled y Y (rapid T / 112) := by
    obtain ⟨_, _, _, _, _, s, _⟩ := sq 1
    obtain ⟨y, hy⟩ := s.right.exists_layout
    exact ⟨y, hy.settled⟩
  refine ⟨y, hy.defect.trans (by linarith only [show 0 < rapid T from exp_pos _]), ?_⟩
  intro a
  obtain ⟨Z, m, n, E, w, s, le, link⟩ := sq a
  obtain ⟨t, ht⟩ := h.screen.ticket h.regular.toRanged (h.far a).lowGood
    (h.far a).low.quality.fine (h.fine b)
  have hi z i (pos : 0 < w z i) :
      Link bad T (Q a).pins (U b).pins z i (t (z,i)) := by
    obtain ⟨_, l⟩ := link z i pos
    exact h.screen.link ht (h.far a).lowGood (h.fine b) l
  obtain ⟨p, _⟩ := s.exists_stitch (a := (Q a).row (x a)) (b := (U b).row y)
    ((hx a).mono le le_rfl) hy (by linarith) hi
  exact ⟨p⟩

theorem packet : Nonempty (Packet le bad η μ T X) := by
  choose x hx using fun a => (h.law.connected (h.far a) h.reg_far).left.exists_layout
  choose y hy st using h.stitches x fun a =>
    (hx a).settled.mono le_rfl (by rw [h.vol, mul_one]; exact h.ε')
  choose prime factor link coeff mass using h.tickets
  exact ⟨{
    c := c
    center := h.center
    low a := (Q a).row (x a)
    high b := (U b).row (y b)
    far := F.pins
    slope_low a i := h.slope_low a _ ((h.far a).lowGood.pin_mem i)
    slope_high b i := h.slope_high b _ ((h.high b).pin_mem i)
    slope_far i := h.slope_far _ ((h.far 1).highGood.pin_mem i)
    label_low a i := h.label_low a _ i.2.property
    label_high b i := h.label_high b _ i.2.property
    defect_low a := (hx a).defect.trans (by rw [h.vol, mul_one]; exact h.ε)
    defect_high := hy
    pair a b := (st b a).some
    obs i := A.low (Q i.1) i.2
    prob i := P.lowProb (Q i.1) F i.2
    represents a := (hx a).represents
    graph := h.graph
    prime i := prime i.1 i.2
    link i := link i.1 i.2
    factor i := factor i.1 i.2
    coeff i := coeff i.1 i.2
    mass i := mass i.1 i.2 }⟩

end Loom

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets.Smooth

/-!
# Planning the Smooth packet

A single board marked for all cuts in both near and far squares,
at every stage of the zoom. Near uses dyadic averaging while changing
degree. Far applies on a leaf with final degree and larger width.
This file handles passage from numerical/geometry parameters through
the dyadic argument and stitching.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets.Smooth

open Real Restr Zoom

structure Plan (K K₀ : GField) where
  base : Scale
  k : ℕ
  copies : ℕ
  tolerance : ℝ
  labels : K₀.G → Finset K.G
  J : Seg
  F : Side K.G
  G : Side K.G
  board : Board

namespace Plan

variable {K K₀ : GField} (p : Plan K K₀)

def near (I : Seg) : Scale :=
  { p.base with d := p.base.d * I.cost }

def far (I : Seg) : Scale :=
  { p.near I with τ := p.tolerance, H := p.copies * p.base.H }

def side (I : Seg) (a : K₀.G) : Side K.G := ⟨I, p.labels a⟩

variable (le : K₀ ≤ K) (η μ T : ℝ) (reg : Finset K.G → Prop)

structure Good : Prop where
  -- Near requirements
  valid {n I} : n ≤ p.k → Node n I → (p.near I).Valid
  low {n I} : n ≤ p.k → Node n I → ∀ a, (p.near I).Soft (p.side I a)
  root_low (a) : (p.near unitI).Low (p.side unitI a)
  density (I a) : 1 / p.base.R ≤ (p.side I a).density
  high {n I} : n ≤ p.k → Node n I → ∀ a, (p.near I).High (p.side p.J a)
  zoom_error :
    (p.k + 1 : ℝ) * K₀.d * K₀.d * (3 * p.base.ε) ≤ rapid T / 112
  -- Far requirements
  far_valid {I} : Node p.k I → (p.far I).Valid
  far_low {I} : Node p.k I → ∀ a, (p.far I).Low (p.side I a)
  far_F {I} : Node p.k I → (p.far I).High p.F
  far_G {I} : Node p.k I → (p.far I).High p.G
  vol {I} : Node p.k I → (p.far I).vol = 1
  ε (I) : 14 * (p.far I).ε ≤ sharp η T
  ε' (I) : (p.far I).ε ≤ rapid T / 112
  sharp_one : sharp η T ≤ 1
  -- Board
  modest : p.board.Modest
  radius : p.board.R = p.base.R
  marks {n I} : n ≤ p.k → Node n I → p.board.Marks I
  marks_J : p.board.Marks p.J
  marks_F : p.board.Marks p.F.I
  marks_G : p.board.Marks p.G.I
  -- Shapes
  regNear (a) : reg (p.labels a)
  regF : reg p.F.S
  regG : reg p.G.S
  label (a) : ∀ x ∈ p.labels a, GField.res le x = a
  short : (2 ^ p.k : ℝ)⁻¹ ≤ exp (-η*T)
  slope_high : ∀ x ∈ p.J, |x + η*T| ≤ T ^ (0.7 : ℝ)
  slope_far : ∀ x ∈ p.F.I, |x + T| ≤ μ + 4
  sight : ∀ x ∈ unitI, ∀ t : ℝ, |t - T| ≤ μ → x - t ∈ p.F.I
  all (x) : x ∈ p.F.S
  horiz : p.F.horiz = 2 * (μ + 4)
  disj : Disjoint p.F.region p.G.region
  μ_pos : 0 < μ
  μ_le : 2*μ ≤ T

lemma root : p.near unitI = p.base := by rw [near, cost_unitI, mul_one]

lemma far_vol (I) : (p.far I).vol = p.copies * (p.near I).vol :=
  mul_assoc ..

abbrev top (i : K₀.G) : Meshed K.G (p.board.HighIx p.J) :=
  p.board.high (p.side p.J i)

namespace Good

variable {p le η μ T reg} (h : p.Good le η μ T reg)
variable {V A : Type} [Fintype V] [Fintype A] {C : Ac.{0}} [Abel C] [Measured C]
variable {v : Venue K V A C} {bad : Set (FinPlace ℚ)}

omit [Fintype A] [Abel C] [Measured C] in
lemma degree_level {a} (ha : v.world.degree a = p.base.d) (I : Seg) :
    v.world.degree (levelFloor a I) = (p.near I).d := by
  rw [levelFloor, World.degree, v.world.dot_smul, ← mul_neg, ← World.degree, ha]
  exact mul_comm _ _

include h

lemma base_valid : p.base.Valid :=
  p.root ▸ h.valid (Nat.zero_le _) topNode

variable (g : Armed v reg bad T p.base.R)
include g

lemma study {x a} (hx : width x = p.base.H) (ha : v.world.degree a = p.base.d) (ha' : a ≤ 0)
    (i j : K₀.G) :
    Study v.diagram v.world id (v.route p.base) x a (p.top j)
      p.board (p.labels i) p.k where
  marks := h.marks
  top := by
    have q := h.root_low i
    have u := h.high (Nat.zero_le _) topNode j
    rw [p.root] at q u
    exact (g.live rfl h.base_valid).square hx ha h.modest h.radius q u (h.regNear j) h.marks_J
  scope {n I} hn hi :=
    (g.live (p := p.near I) rfl (h.valid hn hi)).scope hx (degree_level ha _)
      (smul_nonpos_of_nonneg_of_nonpos hi.pos.cost_pos.le ha')
      h.modest h.radius (h.low hn hi i) (h.density _ i)
      (h.high hn hi j) (h.regNear j) h.marks_J

lemma runZoom :
    ∃ I, Node p.k I ∧ ∃ x a,
      width x = (p.far I).H ∧ v.world.degree a = (p.far I).d ∧
      ∀ j, ∃ Y, ∀ i, Near T (v.route (p.far I)) (v.atlas (p.far I) x a)
        (strip p.board (p.labels i) I) (p.top j) Y := by
  have live := g.live rfl h.base_valid
  obtain ⟨a, ha', ha⟩ := live.floor
  obtain ⟨u, v', ne⟩ := g.coords
  let r : Rail A := ⟨u, v', ne, p.copies, p.base.H, h.base_valid.H_pos⟩
  let := Fintype.ofFinite K₀.G
  have err (I) (hi : Node p.k I) :
      (p.k + 1 : ℝ) * Fintype.card K₀.G * Fintype.card K₀.G * (3 * p.base.ε) *
        (Fintype.card (Fin r.N) * (p.near I).vol) ≤ rapid T / 112 := by
    rw [← Nat.card_eq_fintype_card, K₀.card_G, Fintype.card_fin, show r.N = p.copies by rfl,
      ← p.far_vol, h.vol hi, mul_one]
    exact h.zoom_error
  obtain ⟨I, hi, Y, twin⟩ := select_twins (x := r.big) (y := r.strip)
    (fun _ _ => ⟨r.strip_le_big, r.isIso_box live.diagram _⟩)
    (fun i j k => h.study g (r.width_strip k) ha ha' i j) err
  refine ⟨I, hi, r.big, levelFloor a I, r.width_big, degree_level ha _, ?_⟩
  intro j
  refine ⟨Y j, fun i => ?_⟩
  obtain ⟨Z, m, n, E, w, sq, le, hw⟩ := twin i j
  refine ⟨Z, m, n, E, w, sq, le, fun z y pos => ?_⟩
  obtain ⟨k, l⟩ := Route.exists_link_of_weight_ne (hw z y pos).ne'
  exact ⟨k, l.active, l.label, l.inside⟩

theorem packet : ∃ X : C, len C X = 1 ∧ Nonempty (Packet le bad η μ T X) := by
  obtain ⟨I, hi, x, a, hx, ha, near⟩ := h.runZoom g
  have l := g.live (p := p.far I) rfl (h.far_valid hi)
  have top (j) : (v.route (p.near I)).HighChart (p.top j) :=
    h.modest.high h.radius (h.high le_rfl hi j)
  have w : Loom le bad η μ T I.lo (v.route (p.far I)) (v.atlas (p.far I) x a) reg
      (fun i => strip p.board (p.labels i) I) p.top (p.board.high p.F) (p.board.high p.G) := {
    μ_pos := h.μ_pos
    μ_le := h.μ_le
    center := ⟨hi.lo, hi.pos.lt.le.trans hi.hi_le_one⟩
    slope_low i y hy := by
      have hs := hi.span.trans (hi.cost.le.trans h.short)
      exact ⟨hy.1, hy.2.le.trans (sub_le_iff_le_add'.mp hs)⟩
    slope_high _ := h.slope_high
    slope_far := h.slope_far
    label_low := h.label
    label_high := h.label
    sight _ y hy := h.sight y (Seg.mem_mono hi.inside hy)
    all := h.all
    horiz := h.horiz
    vol := h.vol hi
    size := (l.size hx ha).trans (h.vol hi)
    ε := h.ε I
    ε' := h.ε' I
    sharp_one := h.sharp_one
    regular := l.regular
    law := l.law hx ha
    screen := l.screen
    reg_far := h.regF
    reg_spare := h.regG
    disj := h.disj
    far i := h.modest.connect h.radius l.regular.toRanged
      (h.far_low hi i) (h.far_F hi) h.marks_F
    spare i := h.modest.connect h.radius l.regular.toRanged
      (h.far_low hi i) (h.far_G hi) h.marks_G
    high j := (top j).quality.good (top j).high.toGood
    fine j := (top j).quality.fine
    near := near }
  exact ⟨_, w.size, w.packet⟩

end Good
end Plan

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets.Smooth
