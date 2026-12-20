module

public import OAI.NumberTheory.ShaFiniteness.Tape.Profile
public import OAI.NumberTheory.RankCircuits.Place.API

/-!
# A heavy move

Optimizers stay optimizers (at adjusted delay) under moves along
comparable cuts. If a move is applied along an arbitrary cut, at
large cost, we can approximate that cut by optimizers after the move.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR

theorem Script.exists_active (D : Script) {L : Type*} (X : L) {c : ℝ} (hc : 0 ≤ c) :
    ∃ m : Move D.K L, m.X = X ∧ Unram D.K m.v.1 ∧ m.cost = c := by
  obtain ⟨q,hq⟩ := (cofinite_unram D.K).exists
  obtain ⟨v⟩ := (inferInstance : Nonempty (VPlace D.K q))
  exact ⟨⟨⟨q,v⟩,c / v.weight,div_nonneg hc v.weight_pos.le,X⟩,rfl,hq,
    mul_div_cancel₀ _ v.weight_pos.ne'⟩

namespace Tape

variable {D : Script} {S : Square D} (t : Tape S) [t.Valid]
  {B : t.Hist} {m : Move D.K t.Cut} {X Y : t.Cut} {a : ℝ}

theorem super (B) (hx : t.Small X) (hy : t.Small Y) :
    t.deg B X + t.deg B Y ≤ t.deg B (X ⊓ Y) + t.deg B (X ⊔ Y) :=
  (t.delay_good B).super hx hy

theorem opt_of_nested (hx : t.Small X)
    (h : ∀ Y, t.Small Y → (X ≤ Y ∨ Y ≤ X) →
      t.deg B Y + a * len Y ≤ t.deg B X + a * len X) : t.Opt B a X := by
  refine t.opt_of_forall_le hx fun Y hy => ?_

  linear_combination h _ (hx.inf hy) (.inr inf_le_left) +
    h _ (hx.sup hy) (.inl le_sup_left) + t.super B hx hy - a * len_val X Y

theorem sec_cons_of_le (hm : t.Small m.X) (hle : X ≤ m.X) (B) :
    t.sec (m :: B) X = t.sec B X := by
  funext w
  exact le_antisymm
    (inf_le_inf (t.sol_anti m B w) le_rfl)
    (le_inf ((t.sec_mono B hle w).trans (t.sol_cons hm B w)) inf_le_right)

namespace Opt

variable {t}

theorem bound (h : t.Opt B a X) (hy : t.Small Y) :
    t.deg B Y + a * len Y ≤ t.deg B X + a * len X :=
  (t.le_len_sol B hy a).trans h.eq.ge

theorem cons_le (h : t.Opt B a X) (hm : t.Adm m.X) (hle : X ≤ m.X) :
    t.Opt (m :: B) a X :=
  t.opt_of_forall_le h.small fun Y hy => by
    rw [t.deg_cons_of_le h.small.adm hm hle]
    exact (add_le_add_left (t.deg_cons_le ..) _).trans (h.bound hy)

theorem cons_ge (h : t.Opt B a X) (hm : t.Adm m.X) (hle : m.X ≤ X) :
    t.Opt (m :: B) (a + m.cost) X := by
  refine t.opt_of_nested h.small fun Y hy k => ?_
  rcases k with k|k
  · rw [t.deg_cons_of_ge h.small.adm hm hle,
      t.deg_cons_of_ge hy.adm hm (hle.trans k)]
    linear_combination h.bound hy
  · linear_combination h.bound hy + t.le_rel_deg_cons hy.adm h.small.adm k m B

end Opt


variable {t}

/-- Leakage of an optimizer on either side of the protected cut. -/
theorem leak (hm : t.Small m.X) (h : t.Opt (m :: B) a Y) :
    (m.cost - a) * gap Y m.X ≤ -t.deg B m.X ∧ a * gap m.X Y ≤ -t.deg B m.X := by
  have k := t.super (m :: B) hm h.small
  have i := h.bound (hm.inf h.small)
  have s := h.bound (hm.sup h.small)
  rw [t.deg_cons_of_le hm.adm hm.adm le_rfl] at k
  constructor
  · rw [t.deg_cons_of_ge (hm.sup h.small).adm hm.adm le_sup_left] at k
    have e : gap Y m.X = len (m.X ⊔ Y) - len m.X := by
      rw [gap,inf_comm]
      linarith [len_val m.X Y]
    rw [e]
    linear_combination k + i + t.deg_nonpos (hm.sup h.small) B - a * len_val m.X Y
  · rw [gap]
    linear_combination k + s + t.deg_nonpos (hm.inf h.small) (m :: B) - a * len_val m.X Y

theorem heavy (hm : t.Small m.X) (h : t.Opt (m :: B) a Y)
    (ha : 1 ≤ a) (hc : a + a * a ≤ m.cost) :
    dist Y m.X ≤ 2 * (-t.deg B m.X / a) ∧
    t.deg B m.X - (-t.deg B m.X / a) ≤ t.deg (m :: B) Y := by
  have ha' : 0 < a := zero_lt_one.trans_le ha
  obtain ⟨i,j⟩ := leak hm h
  have p : a * gap Y m.X ≤ -t.deg B m.X / a := by
    rw [le_div_iff₀' ha',← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (by linarith : a*a ≤ m.cost-a) (gap_nonneg ..)).trans i
  constructor
  · rw [dist_eq_d1,d1_eq,two_mul]
    exact add_le_add ((le_mul_of_one_le_left (gap_nonneg ..) ha).trans p)
      ((le_div_iff₀' ha').mpr j)
  · have k := h.bound hm
    rw [t.deg_cons_of_le hm.adm hm.adm le_rfl] at k
    rw [gap] at p
    linear_combination p + k + a * len_mono (inf_le_right (a:=Y) (b:=m.X))

end Tape
end OAI.NumberTheory.ShaFiniteness
