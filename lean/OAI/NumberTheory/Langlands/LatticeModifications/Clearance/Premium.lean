module

public import OAI.NumberTheory.Langlands.LatticeModifications.Site
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Volume
import OAI.NumberTheory.Langlands.LatticeModifications.Clearance.Reserve

/-!
# Principal expense premium at full colors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clearance

open Wall Mandate Supply

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {D : Domain S.clock} {s : PriceSheet D} {t : TariffCard}
  {P : Site l y} {L : Layout P}

variable {r : Stage l} {κ v : ℝ}

private lemma small (j : r.shape.Panel) :
    r.shape.principal j ≤ panelFactor S.Leg := by
  rcases j with ⟨⟨⟩,j|j⟩
  · have eq := Fintype.card_congr r.arr.legEquiv
    rw [Fintype.card_fin] at eq
    change ↑(r.arr.profile.word.length + j.val) ≤ 2 * (Fintype.card S.Leg : ℝ) + 1
    have hj : j.val < r.arr.profile.word.length := j.isLt
    exact_mod_cast show r.arr.profile.word.length + j.val ≤
      2 * Fintype.card S.Leg + 1 by omega
  · change ((1 : ℕ) : ℝ) ≤ 2 * (Fintype.card S.Leg : ℝ) + 1
    rw [Nat.cast_one]
    exact le_add_of_nonneg_left (by positivity)

variable {G : Face} {x : G → ℝ}

lemma Domain.Buffered.debit {δ : ℝ} (b : D.Buffered δ) (hp : P.Good)
    (hr : P.s.q.shape = r.q)
    (hg : G ⊆ P.F) (hc : ∀ i ∈ G, P.t.colors i ∈ D.K)
    (hx : 0 < x) (vp : 0 ≤ v)
    (cheap : v * panelFactor S.Leg ≤ (∑ i, x i) * δ) :
    r.shape.ValidWidth (r.arrange (P.span G x) - v • r.shape.principal) := by
  have res := Domain.Buffered.colors (A := r.arr) (cols:=fun i : G => P.t.colors i)
    b (fun i => hc _ i.property) p.prop.pos
    (fun i => by
      change S.clock.Strict (r.q.order false) _
      rw [←hr]; exact hp.strict (hg i.property) false)
    (fun i => hp.spread (hg i.property)) hx
  rintro ⟨⟩
  let u := fun j => v * r.shape.principal ⟨(),j⟩
  exact res.spend u
    (fun j => mul_nonneg vp (Nat.cast_nonneg _))
    (fun j => (mul_le_mul_of_nonneg_left (small _) vp).trans cheap)

/-- For `Shape.Backs`, pair `hv` with the conclusion.
No reference widths or alignment needed here. -/
lemma PriceSheet.Good.finance (h : s.Good) (o : s.Offers t) (hp : P.Good)
    (hr : P.s.q.shape = r.q)
    (hg : G ⊆ P.F) (hc : ∀ i ∈ G, P.t.colors i ∈ D.K)
    {a : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hw : t.g * a ≤ ∑ i, x i)
    (hk : 1 / 4 ≤ κ) (hv : 0 ≤ v) (vc : v ≤ (2 / D.θ) * a) :
    r.shape.ValidWidth (r.arrange (P.span G x) - (v / κ) • r.shape.principal) := by
  obtain ⟨δ,dp,b,-,cheap⟩ := h.buffer
  have xp : 0 < x := lt_of_le_of_ne hx fun e => by
    have ht := (mul_pos (Rat.cast_pos.mpr o.g_pos) ha).trans_le hw
    rw [←e] at ht
    simp at ht
  have kp : 0 < κ := lt_of_lt_of_le (by norm_num) hk
  apply b.debit hp hr hg hc xp (div_nonneg hv kp.le)
  calc
    _ ≤ ((2 / D.θ) * a / (1 / 4)) * panelFactor S.Leg :=
      mul_le_mul_of_nonneg_right
        (div_le_div₀ (hv.trans vc) vc (by norm_num) hk) panelFactor_pos.le
    _ = ((2 / D.θ) * 4 * panelFactor S.Leg) * a := by ring
    _ ≤ (s.gmin * δ) * a := mul_le_mul_of_nonneg_right cheap ha.le
    _ = (s.gmin * a) * δ := mul_right_comm ..
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right o.le ha.le).trans hw) dp.le

/-- A depth with room on both sides. -/
lemma Domain.Good.rational {Leg : Type} {c : ClockData Leg} {D : Domain c}
    (d : D.Good) {a : ℝ} (ha : 0 < a) :
    ∃ v : ℚ, 0 < v ∧ a < D.θ * v ∧ (v : ℝ) ≤ (2 / D.θ) * a := by
  have hb := div_pos ha d.θ_pos
  obtain ⟨v,lo,hi⟩ := exists_rat_btwn (lt_add_of_pos_right (a/D.θ) hb)
  refine ⟨v,Rat.cast_pos.mp (hb.trans lo),(div_lt_iff₀' d.θ_pos).mp lo,hi.le.trans ?_⟩
  exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.LatticeModifications.Clearance
