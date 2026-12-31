module

public import OAI.Probability.Langlands.WeightedSep.Juxtapose
import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Padding

Fit `a` copies of the basic panel in the desired array K, padding any
remainder by zero. Lift a test by identity-extension to a complete `a+1`
copies; width multiplier `a+1`. Quality loss O(1/a); test cost loss
O(1/√a).
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.WeightedSep

open NumberTheory.Langlands.Score Real Filter _root_.Topology

def bij {I K : Type} [Finite I] [Finite K] (h : Nat.card I = Nat.card K) : I ≃ K := by
  letI := Fintype.ofFinite I
  letI := Fintype.ofFinite K
  exact Fintype.equivOfCardEq (by simpa [Nat.card_eq_fintype_card] using h)

structure Pad (I K : Type) (a : ℕ) where
  R : Type
  S : Type
  [finiteR : Finite R]
  [finiteS : Finite S]
  room : K ≃ Fin a × I ⊕ R
  last : Unit × I ≃ R ⊕ S

namespace Pad

open NumberTheory.Langlands

attribute [instance] finiteR finiteS

variable {I K : Type} [Finite I] [Finite K] {a : ℕ} (p : Pad I K a)

theorem exists_pad [Nonempty I] : Nonempty (Pad I K (Nat.card K / Nat.card I)) := by
  let r := Nat.card K % Nat.card I
  constructor
  refine { R := Fin r, S := Fin (Nat.card I - r), room := ?_, last := ?_ }
  · apply bij
    simp only [Nat.card_sum, Nat.card_prod, Nat.card_fin, r]
    rw [mul_comm, Nat.div_add_mod]
  · apply bij
    have hr : r < Nat.card I := Nat.mod_lt _ Nat.card_pos
    simp [Nat.card_prod, Nat.add_sub_of_le hr.le]

abbrev B (a : ℕ) := Fin a ⊕ Unit

theorem card_B : Nat.card (B a) = a+1 := by simp [B]

/-- Full array fitted as K plus missing chunk. -/
def full : B a × I ≃ K ⊕ p.S :=
  (Equiv.sumProdDistrib ..).trans <|
  ((Equiv.refl _).sumCongr p.last).trans <|
  (Equiv.sumAssoc ..).symm.trans <|
  p.room.symm.sumCongr (Equiv.refl _)

/-- Reciprocal number of copies. -/
def loss (a : ℕ) : ℝ := 1 / (a+1)

theorem loss_bounds (a : ℕ) : 0 ≤ loss a ∧ loss a ≤ 1 := by
  unfold loss
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by simp)⟩

variable [Nonempty I] [Nonempty K]

include p in
/-- Fractions kept in the two extension steps. -/
private theorem ratios :
    (Nat.card (Fin a × I) : ℝ) / Nat.card K ∈ Set.Icc (1-loss a) 1 ∧
    (Nat.card K : ℝ) / Nat.card (B a × I) ∈ Set.Icc (1-loss a) 1 := by
  have h₁ : (Nat.card (Fin a × I) : ℝ) ≤ Nat.card K := by
    rw [Nat.card_congr p.room, Nat.card_sum]
    simp
  have h₂ : (Nat.card K : ℝ) ≤ Nat.card (B a × I) := by
    rw [Nat.card_congr p.full, Nat.card_sum]
    simp
  have hp : (0 : ℝ) < Nat.card K := Nat.cast_pos.mpr Nat.card_pos
  have eqn : 1 - loss a = (Nat.card (Fin a × I) : ℝ) / Nat.card (B a × I) := by
    have : (0 : ℝ) < Nat.card I := Nat.cast_pos.mpr Nat.card_pos
    simp only [loss, Nat.card_prod, Nat.card_fin, card_B]
    push_cast
    field_simp
    ring
  rw [eqn]
  exact ⟨⟨by gcongr, (div_le_one hp).mpr h₁⟩,
    ⟨by gcongr, (div_le_one (hp.trans_le h₂)).mpr h₂⟩⟩

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {E : C}

/-- Panel extended to K. -/
def put (F : Panel I E) : Panel K E :=
  beside p.room (F.replicate (Fin a)) 0

/-- Further zero-extension of `put`. -/
def blank (F : Panel I E) : Panel (B a × I) E :=
  beside p.full (p.put F) 0

omit [Nonempty I] [Nonempty K] in
private theorem blank_eq (F : Panel I E) :
    p.blank F = beside (Equiv.sumProdDistrib ..) (F.replicate (Fin a)) 0 := by
  unfold blank put
  conv_rhs => rw [← beside_zero p.last]
  apply ext_array
  intro t x
  simp only [mem_beside, and_assoc]
  simp [full]

omit [Nonempty I] [Nonempty K] in
private theorem view_put (F : Panel I E) (m : Mode) :
    view m (p.put F) = p.put (view m F) := by
  unfold put replicate
  rw [view_beside, view_tile, view_zero]

private theorem lz {J : Type} [Finite J] : (0 : Panel J E).L2 :=
  (bounded_constant 0).l2

omit [Nonempty I] in
private theorem unit_mass {J : Type} [Finite J] [Nonempty J] (F : Panel I E) :
    (F.replicate J).nd2 0 = F.nd2 0 := by
  rw [replicate, ← tile_zero (K := J) (Equiv.refl _), nd2_tile]

variable {F : Panel I E} {ε : ℝ}

omit [Nonempty K] in
private theorem near (he : 0 < len C E) (hf : F.L2) (hm : F.nd2 0 ^ 2 ≤ 1) :
    (p.blank F).nd2 (F.replicate (B a)) ≤ √(loss a) := by
  apply le_sqrt_of_sq_le
  rw [blank_eq, rep_beside (Equiv.refl (Fin a ⊕ Unit)) F]
  change (beside _ _ _).nd2 (beside (Equiv.sumProdDistrib ..) _ _) ^ 2 ≤ _
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr (Nat.card_pos (α := B a × I)))
  rw [beside_eq _ he (hf.replicate _) lz (hf.replicate _) (hf.replicate _),
    nd2_self, zero_pow (by decide), mul_zero, zero_add, nd2_comm, unit_mass]
  refine le_trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hm) ?_
  simp only [Nat.card_prod, card_B, loss, Nat.card_unique, one_mul]
  push_cast
  apply le_of_eq
  field_simp

/-- The put-panel retains quality. -/
theorem good (ha : 0 < a) (h : Good ε F) : Good (ε + 4*loss a) (p.put F) := by
  let : Nonempty (Fin a) := ⟨⟨_,ha⟩⟩
  let t := (Nat.card (Fin a × I) : ℝ) / Nat.card K
  obtain ⟨ht, ht'⟩ : t ∈ Set.Icc _ _ := p.ratios.1
  have frac (m : Mode) : mass m (p.put F) = t * mass m F := by
    rw [mass, mass, view_put, put, ← beside_zero p.room]
    dsimp [t]
    rw [div_mul_eq_mul_div, eq_div_iff (Nat.cast_pos.mpr Nat.card_pos).ne', mul_comm,
      beside_eq _ h.pos ((view_l2 m h.l2).replicate _) lz lz lz, unit_mass, nd2_self]
    ring
  obtain ⟨hl, hl'⟩ := loss_bounds a
  have tp : 0 ≤ t := by linarith
  refine ⟨h.pos, range_beside _ (h.bound.replicate _) ?_, ?_, ?_, ?_⟩
  · exact ⟨constant_mono (by norm_num), constant_mono (by norm_num)⟩
  · rw [frac]
    exact (mul_le_of_le_one_right tp h.norm).trans ht'
  · rw [frac, show t * mass .bit F - 1/2 = t * (mass .bit F - 1/2) + (t-1)/2 by ring]
    apply le_trans (abs_add_le ..)
    rw [abs_mul, abs_of_nonneg tp, abs_of_nonpos (show (t-1)/2 ≤ 0 by linarith)]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) ht').trans h.fraction) (by linarith)
  · intro m
    rw [view_put, put]
    refine le_trans ?_ (switch_le _ h.pos ((view_l2 m h.l2).replicate _) lz)
    rw [switch_rep]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.strong m) (sq_nonneg t))
    have h₂ : t^2 ≤ 1 := pow_le_one₀ tp ht'
    have hb : target m - ε ≤ 2 :=
      (sub_le_self _ ((abs_nonneg _).trans h.fraction)).trans (target_le m)
    linarith only [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h₂), ht, sq_nonneg (1-t)]

/-- Matrix for the test lifted by identity. -/
def widened (r : Test K) : MatIso (r.H × (B a × I)) (r.H × (B a × I)) :=
  block (rows p.full r.H) r.g 1

def expand (r : Test K) : Test I :=
  ⟨r.H × B a, (p.widened r).pull (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)⟩

omit [Nonempty I] [Nonempty K] in
theorem width (r : Test K) : (p.expand r).width = (a+1)*r.width := by
  simp [Test.width, expand, Nat.card_prod, mul_comm]

variable [QLinear C] (m : Mode) (r : Test K)

set_option backward.isDefEq.respectTransparency.types false in
omit [Nonempty I] [Nonempty K] in
private theorem expand_eq :
    (p.expand r).cost m F =
      (((view m F).replicate (B a)).replicate r.H).moved2 (p.widened r) ^ 2 := by
  simp only [expand, Test.cost, moved2_pull, replicate]
  rw [reindex_tile, tile_tile]
  rfl

omit [Nonempty K] in
private theorem charge_eq (h : Good ε F) :
    ((p.blank (view m F)).replicate r.H).moved2 (p.widened r) ^ 2 =
      ((Nat.card K : ℝ) / Nat.card (B a × I)) * r.cost m (p.put F) := by
  have gl : (p.put (view m F)).L2 :=
    l2_beside _ ((view_l2 _ h.l2).replicate _) lz
  rw [blank, beside_rep, Test.cost, view_put, div_mul_eq_mul_div,
    eq_div_iff (Nat.cast_pos.mpr Nat.card_pos).ne', mul_comm]
  apply mul_left_cancel₀ (Nat.cast_pos (α := ℝ) |>.mpr (Nat.card_pos (α := r.H))).ne'
  rw [← mul_assoc, ← Nat.cast_mul, ← Nat.card_prod, widened,
    block_eq _ h.pos (gl.replicate _) (lz.replicate _), moved2_one,
    Nat.card_prod, Nat.cast_mul]
  ring

private theorem approx {x y r g l : ℝ} (hy : y^2 ≤ 4) (hg : g ≤ 4) (hl : l ∈ Set.Icc 0 1)
    (hr : r ∈ Set.Icc (1-l) 1) (eqn : x^2 = r*g) (h : |x-y| ≤ 2*√l) :
    g ≤ y^2 + 12*√l := by
  have hx : x^2 ≤ 4 := by
    rw [eqn]
    refine (mul_le_mul_of_nonneg_left hg ((sub_nonneg.mpr hl.2).trans hr.1)).trans ?_
    linarith [hr.2]
  have hb : |x+y| ≤ 4 := by
    rw [abs_le]
    constructor
    · linarith only [hx,hy,sq_nonneg (x+2),sq_nonneg (y+2)]
    · linarith only [hx,hy,sq_nonneg (x-2),sq_nonneg (y-2)]
  have hm : (x-y)*(x+y) ≤ 2*√l * 4 :=
    (le_abs_self _).trans (by rw [abs_mul]; gcongr)
  have : l ≤ √l := le_sqrt_of_sq_le (by nlinarith only [hl.1, hl.2])
  linarith only [this, mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hr.2), hr.1, eqn, hm]

theorem cost_le (ha : 0 < a) (h : Good ε F) :
    r.cost m (p.put F) ≤ (p.expand r).cost m F + 12*√(loss a) := by
  have hy := h.cost_le m (p.expand r)
  rw [expand_eq] at hy ⊢
  refine approx hy ((p.good ha h).cost_le ..) (loss_bounds _) p.ratios.2
    (p.charge_eq m r h) ?_
  have hf := view_l2 m h.l2
  have hb : (p.blank (view m F)).L2 :=
    l2_beside _ (l2_beside _ (hf.replicate _) lz) lz
  refine (abs_moved2_sub (hb.replicate _) ((hf.replicate _).replicate _) _).trans ?_
  rw [nd2_replicate]
  exact mul_le_mul_of_nonneg_left (p.near h.pos hf (h.mass_le m)) (by norm_num)

theorem threshold {δ : ℝ} (hd : 0 < δ) :
    ∃ B₀ : ℕ, 0 < B₀ ∧ ∀ n ≥ B₀, 4*loss n ≤ δ ∧ 12*√(loss n) ≤ δ := by
  have h₁ : Tendsto loss atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
      tendsto_natCast_atTop_atTop)
  have h₂ := (h₁.const_mul 4).eventually
    (ge_mem_nhds (show (4 : ℝ)*0 < δ by simpa using hd))
  have h₃ := (h₁.sqrt.const_mul 12).eventually
    (ge_mem_nhds (show (12 : ℝ)*√0 < δ by simpa using hd))
  obtain ⟨b,hb⟩ := eventually_atTop.mp (h₂.and h₃)
  exact ⟨b+1, by omega, fun n hn => hb n (by omega)⟩

end OAI.Probability.Langlands.WeightedSep.Pad
