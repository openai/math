module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.MeasurementLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.FlatFields

/-!
# Domains and their stability

Displacement bounds at the identity are also global constraints
on exponentials (thrust). Useful for closedness.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec

open Filter OAI.NumberTheory.Transcendence.Schanuel CAT
open scoped Matrix.Norms.Frobenius Topology ComplexConjugate

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def lever (g : Matrix ι ι ℂ) : Matrix (ι × Bool) (ι × Bool) ℝ := realify g⁻¹.transpose

lemma vet_lever {g : Matrix ι ι ℂ} (h : g.det ≠ 0) : (lever g).det ≠ 0 :=
  realify_det_ne (by simp [Matrix.det_nonsing_inv,h])

lemma wire_act [Digit] {A : Arena} {t : Therm} [A.FlagInterpolation] [A.Fold] [StateLaws]
    (x : ComplexState A t ι) (g : Matrix ι ι ℂ) : x.wire g = x.act (lever g) :=
  StateSpace.wire_eq_label _ _

end

/-! ## Reversal -/

def tint : Two →+* Two := (starRingEnd ℂ).mapMatrix

lemma tint_eq (g : Two) : tint g = g.map (starRingEnd ℂ) := rfl

lemma tint_special {g : Two} (h : g ∈ special) : tint g ∈ special := by
  refine ⟨?_,?_,?_⟩
  · simp [tint_eq, StateSpace.det_map_star, h.1]
  · simp [tint_eq,h.2.1]
  · simp [tint_eq,h.2.2]

lemma tint_special_cross {g : Two} (h : g ∈ special) :
    g * cross = cross * tint g := by
  ext (_|_) (_|_) : 2 <;> simp [Matrix.mul_apply,cross,twoByTwo,tint_eq,h.2.1,h.2.2]

lemma tint_norm (g : Two) : ‖tint g - 1‖ = ‖g - 1‖ := by
  nth_rw 1 [← map_one tint]
  rw [← map_sub]
  exact Matrix.frobenius_norm_map_eq _ (starRingEnd ℂ) norm_star

lemma tint_near : Tendsto tint (𝓝 1) (𝓝 1) :=
  (tendsto_iff_norm_sub_tendsto_zero).mpr (by
    simp only [tint_norm]
    exact tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id)

lemma vet_cross : cross.det ≠ 0 := Tape.vet_turn false

variable [Digit] {A : Arena} {t : Therm}
local notation "N" => ComplexState A t Unit
local notation "Y" => ComplexState A t Bool

inductive Frame
| gl
| su

namespace Frame

def Cage (F : Frame) (x : Y) (C : ℝ) : Prop :=
  match F with
  | gl => OrbitBound x C
  | su => SUCap x C

variable {F : Frame} [StateLaws] [A.FlagInterpolation] [A.Fold]
  {C C' : ℝ} {a b c d : ComplexState A t Unit} {x y : ComplexState A t Bool}

lemma Cage.rev (h : F.Cage (pair a b) C) : F.Cage (pair b a) C := by
  cases F
  · exact pair_rev h
  · change SUCap _ _ at *
    refine ⟨h.1, fun ε he => ?_⟩
    filter_upwards [tint_near.eventually (h.2 ε he)] with g hg gsu
    rw [← Tape.cross_pair, ← StateSpace.wire_mul (special_det gsu) vet_cross, tint_special_cross gsu,
      StateSpace.wire_mul vet_cross (special_det (tint_special gsu)), (StateSpace.isometry_wire vet_cross).dist_eq]
    simpa only [tint_norm] using hg (tint_special gsu)

lemma cost_tint (a b : N) {g : Two} (hg : g.det ≠ 0) :
    dist ((pair a.conj b.conj).wire g) (pair a.conj b.conj) =
      dist ((pair a b).wire (tint g)) (pair a b) := by
  rw [← StateSpace.conj_pair, ← StateSpace.isometry_conj.dist_eq, StateSpace.conj_wire hg, StateSpace.conj_conj]; rfl

lemma Cage.conj (h : F.Cage (pair a b) C) : F.Cage (pair a.conj b.conj) C := by
  cases F
  · change OrbitBound _ _ at *
    refine ⟨h.1, fun ε he => ?_⟩
    filter_upwards [tint_near.eventually (h.2 ε he), vet_thick vet_one] with g hg gv
    rw [cost_tint _ _ gv]
    simpa only [tint_norm] using hg
  · change SUCap _ _ at *
    refine ⟨h.1, fun ε he => ?_⟩
    filter_upwards [tint_near.eventually (h.2 ε he)] with g hg gsu
    rw [cost_tint _ _ (special_det gsu)]
    simpa only [tint_norm] using hg (tint_special gsu)

/-! ## Tests -/

def needles : Frame → Set Two
  | gl => Set.univ
  | su => Set.range CyclicCoordinates.lift

lemma cage_iff : F.Cage x C ↔
    0 ≤ C ∧ ∀ v ∈ F.needles, OrbitDisplacementBound x v (C * ‖v‖) := by
  cases F
  · simpa only [needles,Set.mem_univ,true_implies] using! (orbit_iff (x := x) (B := C))
  · rw [needles,Set.forall_mem_range]
    exact suCap_thrust_iff

lemma Cage.mono (h : F.Cage x C) (le : C ≤ C') : F.Cage x C' := by
  rw [cage_iff] at *
  exact ⟨h.1.trans le, fun v hv => (h.2 v hv).mono (by gcongr)⟩

lemma disp_closed (g : Two) (hg : g.det ≠ 0) (B : ℝ) :
    IsClosed {x : Y | dist (x.wire g) x ≤ B} :=
  isClosed_le ((StateSpace.isometry_wire hg).continuous.dist continuous_id) continuous_const

lemma cage_closed (F : Frame) (C : ℝ) : IsClosed {x : Y | F.Cage x C} := by
  simp only [cage_iff, OrbitDisplacementBound, Set.ofPred_and, Set.ofPred_forall]
  exact isClosed_const.inter <|
    isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => disp_closed _ (vet_exp _) _

lemma disp_chord (g : Two) (hg : g.det ≠ 0)
    (hx : sway x g ≤ C) (hy : sway y g ≤ C) (r : unitInterval) :
    sway (chord x y r) g ≤ C := by
  rw [sway,(StateSpace.isometry_wire hg).map_chord]
  exact (dist_chord_le ..).trans ((add_le_add (mul_le_mul_of_nonneg_left hx (by unit_interval))
    (mul_le_mul_of_nonneg_left hy r.2.1)).trans (by linarith))

lemma Cage.join (h : F.Cage x C) (k : F.Cage y C) (r : unitInterval) :
    F.Cage (chord x y r) C := by
  rw [cage_iff] at *
  exact ⟨h.1, fun v hv s => disp_chord _ (vet_exp _) (h.2 v hv s) (k.2 v hv s) r⟩

lemma Cage.of_sway {t' : Therm} {z : ComplexState A t' Bool} (h : F.Cage x C)
    (le : ∀ g : Two, g.det ≠ 0 → sway z g ≤ sway x g) : F.Cage z C := by
  rw [cage_iff] at *
  exact ⟨h.1, fun v hv s => (le _ (vet_exp _)).trans (h.2 v hv s)⟩

lemma Cage.dial (h : F.Cage (pair a b) C) (r : ℝ) :
    F.Cage (pair (a.dial r) (b.dial r)) C :=
  h.of_sway fun g hg => by
    simp [sway,← dial_pair,wire_act, StateSpace.act_dial (vet_lever hg),
      (StateSpace.isometry_dial r).dist_eq]

lemma sway_out (x y : Y) {g : Two} (hg : g.det ≠ 0) :
    sway (x.lowOut y) g ≤ sway x g + sway y g ∧
    sway (x.highOut y) g ≤ sway x g + sway y g := by
  simp only [sway, wire_act, ← StateSpace.lowOut_act (vet_lever hg), ← StateSpace.highOut_act (vet_lever hg)]
  have h := StateSpace.sq_out (x.act (lever g)) (y.act (lever g)) x y
  have := mul_nonneg (dist_nonneg (x := x.act (lever g)) (y := x))
    (dist_nonneg (x := y.act (lever g)) (y := y))
  constructor <;> apply le_of_sq_le_sq _ (by positivity) <;> nlinarith

lemma Cage.out (h : F.Cage x C) (k : F.Cage y C') :
    F.Cage (x.lowOut y) (C+C') ∧ F.Cage (x.highOut y) (C+C') := by
  simp only [cage_iff] at *
  constructor <;> refine ⟨add_nonneg h.1 k.1, fun v hv s => ?_⟩ <;> rw [add_mul,mul_add]
  · exact (sway_out x y (vet_exp _)).1.trans (add_le_add (h.2 v hv s) (k.2 v hv s))
  · exact (sway_out x y (vet_exp _)).2.trans (add_le_add (h.2 v hv s) (k.2 v hv s))

lemma low_pair (a b c d : N) :
    (pair a b).lowOut (pair c d) = pair (a.lowOut c) (b.lowOut d) := by
  simp only [pair, StateSpace.cfamily, StateSpace.creindex, StateSpace.cpile, StateSpace.lowOut_reindex, StateSpace.lowOut_pile]
  congr 3
  funext i; cases i <;> rfl

lemma high_pair (a b c d : N) :
    (pair a b).highOut (pair c d) = pair (a.highOut c) (b.highOut d) := by
  simp only [pair, StateSpace.cfamily, StateSpace.creindex, StateSpace.cpile, StateSpace.highOut_reindex, StateSpace.highOut_pile]
  congr 3
  funext i; cases i <;> rfl

/-! ## Domains -/

def Zone (F : Frame) (a b : N) :=
  a.Maxwell ∧ b.Maxwell ∧ ∃ C : ℝ, F.Cage (pair a b) C

lemma Zone.rebase (h : F.Zone a b) (t' : Therm) (e : t'.width = t.width) :
    F.Zone (a.rebase t') (b.rebase t') := by
  obtain ⟨ha,hb,C,hC⟩ := h
  exact ⟨ha.rebase e.symm,hb.rebase e.symm,C,hC.of_sway fun _ hg => (sway_rebase e.symm _ _ hg).le⟩

lemma join_node (ha : a.Maxwell) (hb : b.Maxwell) (r : unitInterval) :
    (chord a b r).Maxwell :=
  StateSpace.geoconvex_Maxwell ha hb r

lemma zone_stable (F : Frame) : Stable (t := t) (A := A) F.Zone where
  rev := fun ⟨ha,hb,C,h⟩ => ⟨hb,ha,C,h.rev⟩
  turn := fun ⟨ha,hb,C,h⟩ => ⟨hb.conj, ha.conj,C,h.rev.conj⟩
  dial := fun ⟨ha,hb,C,h⟩ s => ⟨ha.dial _,hb.dial _,C,h.dial s⟩
  rebase h := h.rebase
  shift h s := h.rebase (t.offset s) (by simp)
  slice := by
    rintro a b ⟨ha,hb,C,h⟩ s
    exact ⟨⟨ha.sliceLow _, hb.sliceLow _, C, h.of_sway fun _ hg => (sway_slice a b s hg).1⟩,
      ⟨ha.sliceHigh _, hb.sliceHigh _, C, h.of_sway fun _ hg => (sway_slice a b s hg).2⟩⟩
  compare := by
    rintro a b c d ⟨ha,hb,C,h⟩ ⟨hc,hd,D,k⟩ m
    have w := h.out k
    rw [low_pair,high_pair] at w
    exact ⟨⟨down_node ha hc _, down_node hb hd _, C+D,
        by rw [down_eq,down_eq]; exact w.1.dial _⟩,
      ⟨up_node ha hc _, up_node hb hd _, C+D, by rw [up_eq,up_eq]; exact w.2.dial _⟩⟩
  convex := by
    rintro a b c d ⟨ha,hb,C,h⟩ ⟨hc,hd,D,k⟩ r
    refine ⟨join_node ha hc _, join_node hb hd _, max C D, ?_⟩
    rw [← pair_chord]
    exact (h.mono (le_max_left ..)).join (k.mono (le_max_right ..)) r

end Frame

variable [StateLaws] [A.FlagInterpolation] [A.Fold]

lemma domains : Domains (A := A) (t := t) where
  embedding := by
    refine AntilipschitzWith.isClosedEmbedding (K := 1) ?_ lip_pair.uniformContinuous
    refine AntilipschitzWith.of_le_mul_dist fun p q => ?_
    rw [NNReal.coe_one,one_mul,Prod.dist_eq]
    apply max_le <;> apply le_of_sq_le_sq _ dist_nonneg <;> rw [dist_pair] <;> nlinarith
  dist_pair := dist_pair
  edge := Frame.gl.zone_stable
  arc := Frame.su.zone_stable
  orbit_closed := Frame.gl.cage_closed
  orbit_chord := Frame.Cage.join (F := .gl)
  orbit_dial := Frame.Cage.dial (F := .gl)
  su_closed := Frame.su.cage_closed
  su_chord := Frame.Cage.join (F := .su)
  su_dial := Frame.Cage.dial (F := .su)
  disp_closed := Frame.disp_closed
  disp_chord g hg := Frame.disp_chord g hg
  pair_chord := pair_chord
  closed C :=
    (StateSpace.isClosed_Maxwell.preimage continuous_fst).inter
      ((StateSpace.isClosed_Maxwell.preimage continuous_snd).inter
        ((Frame.su.cage_closed C).preimage continuous_pair))
  hcap_chord h k r :=
    ⟨Frame.join_node h.1 k.1 _, Frame.join_node h.2.1 k.2.1 _, by
      rw [← pair_chord]
      exact Frame.Cage.join (F := .su) h.2.2 k.2.2 r⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
