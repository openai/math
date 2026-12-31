module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Cone
public import OAI.NumberTheory.Langlands.LatticeModifications.Ledger

/-!
# The unary authorizing ledger

For palette widths in one slot, take the debit directions of a counter
as yaw group. Positive domain for evaluation: nonzero nonnegative width,
effective fee, corrected line weak on the special fiber. In particular
this domain allows walking on walls.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG Lab Supply

/-- One active slot. -/
def Supply.Face.HasOneSlot (F : Face) := ∃ r, F.slots = {r}

private theorem positive_aux {F : Face} (hf : F.HasOneSlot)
    (x : Col → ℚ) (hx : 0 ≤ qr (F.pack x)) (ne : qr (F.pack x) ≠ 0)
    (r : ℕ) (hr : r ∈ F.slots) : ∃ k, 0 < x (r, k) := by
  obtain ⟨s, hs⟩ := hf
  rw [hs, Finset.mem_singleton] at hr
  subst s
  by_contra h
  apply ne
  funext c
  rcases c with ⟨⟨i,k⟩, hc⟩
  have hi : i ∈ F.slots := Finset.mem_image.mpr ⟨(_, _), hc, rfl⟩
  rw [hs, Finset.mem_singleton] at hi
  subst i
  refine le_antisymm ?_ (hx _)
  exact Rat.cast_nonpos.mpr (not_lt.mp (fun pos => h ⟨k, pos⟩))

namespace Wall.Counter

variable {R : Roster} {S : Shape R} {F : Face}
  (Q : Counter S F)

/-- Rational yaw (cost) coordinates of a counter. -/
abbrev Yaw {σ : Type} (Q : Counter S σ) := Q.costs.ν → ℚ


/-- Ledger with the positive domain of evaluation the live labels. -/
def ledger : Ledger F Q.Yaw Q.ι where
  chart := {
    Q.costs.pair with
    invFun z := (Q.costs.width z, Q.costs.vert z)
    left_inv _ := rfl
    right_inv z := Q.costs.pair_parts z }
  eff d := d ∈ Q.costs.E
  cone := Q.cone
  live x d := F.supports x ∧ Q.Live (qr (Q.costs.pair (F.pack x, d)))

theorem live_iff {x d} :
    Q.ledger.live x d ↔ F.supports x ∧ Q.Live (qr (Q.ledger.label x d)) :=
  .rfl

theorem width_label (x d) : Q.width (Q.ledger.label x d) = F.pack x := rfl

theorem fee_label (x d) :
    Q.fee (qr (Q.ledger.label x d)) = Q.costs.cost (qr d) := rfl

theorem label_zero (x) : Q.ledger.label x 0 = Q.hor (F.pack x) := rfl

theorem vert_label (x d) : Q.costs.vert (Q.ledger.label x d) = d := rfl

theorem label_relax (d : Q.E) : Q.ledger.label 0 (-d.val) = Q.relax d :=
  Q.costs.label_ext (by rw [← width, width_label, width_relax, map_zero]) rfl

variable {Q} {x : Col → ℚ} {d : Q.Yaw}

theorem Healthy.live_hor (h : Q.Healthy) (hs : F.supports x)
    (hx : 0 ≤ x) (hn : x ≠ 0) : Q.ledger.live x 0 := by
  refine (Q.live_iff).mpr ⟨hs, ?_⟩
  rw [label_zero, ← hor_qr]
  refine h.hor_live (fun _ => Rat.cast_nonneg.mpr (hx _)) ?_
  intro hz
  have hp : F.pack x = 0 := funext fun c => Rat.cast_eq_zero (α := ℝ) |>.mp (congrFun hz c)
  apply hn
  conv_lhs => rw [← hs.extend_pack]
  rw [hp, map_zero]

theorem Healthy.valid_ledger (h : Q.Healthy) (hf : F.HasOneSlot) :
    Q.ledger.Valid where
  eff_zero := Q.costs.E.zero_mem
  eff_add := Q.costs.E.add_mem
  eff_smul {p} _ hp h := Q.costs.E.smul_mem ⟨p,hp⟩ h
  live_add {x a y b} p q := by
    rw [live_iff] at p q ⊢
    rw [Q.ledger.label_add, map_add]
    refine ⟨fun c hc => ?_, p.2.add q.2⟩
    rw [Pi.add_apply, p.1 c hc, q.1 c hc, add_zero]
  live_smul {p x a} hp ha := by
    rw [live_iff] at ha ⊢
    refine ⟨fun c hc => ?_, ?_⟩
    · rw [Pi.smul_apply, ha.1 c hc, smul_zero]
    · rw [Q.ledger.label_smul, map_smul, ← Rat.cast_smul_eq_qsmul ℝ]
      exact ha.2.smul (Rat.cast_pos.mpr hp)
  live_supports ha := ha.1
  live_nonneg {x a} ha := by
    rw [live_iff] at ha
    have hx : 0 ≤ F.pack x := fun c => (Rat.cast_nonneg (K := ℝ)).mp (ha.2.1.1 c)
    rw [← ha.1.extend_pack]
    exact Face.extend_nonneg hx
  live_positive {x a} ha := by
    rw [live_iff] at ha
    exact positive_aux hf x ha.2.1.1 ha.2.2
  live_eff {x a} ha := by
    rw [live_iff] at ha
    exact h.rows.some.eff (Q.costs.rational a) (h.rows.some.nonneg ha.2.1.2.1)
  live_nn ha := h.nn.mpr ha.2.1
  live_of_pos hx ha := ⟨hx, h.gold_live (h.pos.mp ha)⟩

end Wall.Counter
end OAI.NumberTheory.Langlands.LatticeModifications
