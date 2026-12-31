module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Kart
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Kite.Pin

/-!
# Price of a bonus
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open Slide Filter Topology

variable {M : ModeAlg} {ι L : Type} [Fintype ι] [CompleteLattice L] [Ranked L]
  {K : Kite M ι L} {n : ℕ}
variable {G F : FlagChain L n} {C : ∀ i, G.Cell i} {J : ∀ i, F.Cell i}
variable {p q : Price n} {i : Fin n} {A B R η δ ε l : ℝ}
variable {x : M.Probe ι} {Y : M.Sq ι}

lemma box_cost (h : Box R p) (i) : |p i| ≤ R :=
  (norm_le_pi_norm p i).trans h.2

lemma Click.len (h : Click R p q i l) : l ≤ 2*R := by
  have := h.step i
  rw [ite_eq_left rfl] at this
  linarith [(abs_le.mp (box_cost h.before i)).2, (abs_le.mp (box_cost h.after i)).1]

variable (G)

lemma Click.charge (h : Click R p q i l) (u : L) :
    G.charge p u = G.charge q u + l * bonus G (⊤ : G.Cell i) u := by
  simp only [FlagChain.charge,h.step, add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,G.rk_cut_cell]
  rfl

lemma bonus_at (c t : G.Cell i) :
    bonus G c t.val = rk (t ⊓ c) := by
  rw [bonus, inf_eq_right.mpr t.lower]
  rfl

lemma bonus_cmp (u : L) {a b : G.Cell i} (h : a ≤ b) :
    0 ≤ bonus G b u - bonus G a u ∧ bonus G b u - bonus G a u ≤ rk b - rk a := by
  have e : rk b - rk a = rk b.val - rk a.val := by rw [a.rk_eq,b.rk_eq]; ring
  have d := gap_triangle u b.val a.val
  change a.val ≤ b.val at h
  rw [gap,gap,gap, inf_eq_right.mpr h] at d
  rw [bonus,bonus,sub_sub_sub_cancel_right,e]
  exact ⟨sub_nonneg.mpr (rk_mono (inf_le_inf_left u h)),by linarith⟩

lemma bonus_bounds (c : G.Cell i) (u : L) :
    0 ≤ bonus G c u ∧ bonus G c u ≤ rk c := by
  simpa [bonus,RankIcc.rk_eq] using bonus_cmp G u (bot_le (a := c))

namespace Kite
variable {G}

lemma Laws.preamble (s : K.Laws) (hg : K.regular G) (x : M.Probe ι) (i) :
    (∑ j, if j < i then G.mass j * K.slope G (M.square x) j else 0) =
      (K.h x (G.lo i)).toReal := by
  have e := FlagChain.tally (fun j => (K.h x (G.cut j)).toReal) i.castSucc
  rw [G.cut_zero,(K.h x).bot,EReal.toReal_zero,sub_zero] at e
  rw [FlagChain.lo, ← e]
  simp only [← K.total_eq, Fin.castSucc_lt_castSucc_iff,s.agree x (hg _),EReal.toReal_coe]
  rfl

variable {b : ℝ}

lemma Cap.pin (c : K.Cap G x p l (C i) b)
    (s : K.Laws) (hg : K.regular G) (h : Click R p q i l) :
    K.pin G C i x ((p i + q i)/2) l + l/2 * rk (C i) +
      (∑ j, if j < i then G.mass j * (K.slope G (M.square x) j - p j) else 0)
      ≤ K.W G x p + b := by
  rw [← le_sub_iff_add_le, ← le_sub_iff_add_le]
  let : Nonempty {U : G.Cell i // K.h x U.val ≠ ⊥} := ⟨⟨⊥,s.hends hg x _⟩⟩
  refine ciSup_le (fun ⟨u,hu⟩ => ?_)
  have cp := c u.val hu
  rw [bonus_at,G.charge_grade] at cp

  have e : (p i + q i) /2 + l/2 = p i := by
    rw [h.step i,ite_eq_left rfl]; ring
  rw [fee_eq,hc,e]
  have pre : (∑ j, if j < i then G.mass j * (K.slope G (M.square x) j - p j) else 0)
      = (K.h x (G.lo i)).toReal - (∑ j, if j < i then p j * G.mass j else 0) := by
    rw [← s.preamble hg, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by split <;> ring)
  rw [pre]
  linarith only [cp]

lemma Cap.penalty (c : K.Cap G x p l (C i) b)
    (s : K.Laws) (hg : K.regular G) (h : Click R p q i l)
    (pB : 0 ≤ B) :
    K.penalty G B C x p q i l ≤ B * b := by
  refine mul_le_mul_of_nonneg_left
    (max_le (max_le ?_ ?_) (sub_le_iff_le_add'.mpr (c.pin s hg h))) pB
  · suffices K.W G x p ≤ K.W G x p + b by linarith only [this]
    refine G.pressure_le_real _ _ (fun u hu => le_trans ?_ (c u hu))
    exact le_add_of_nonneg_right (mul_nonneg h.pos.le (bonus_bounds G _ _).1)
  · rw [sub_le_iff_le_add,sub_le_iff_le_add]
    refine G.pressure_le_real _ _ (fun u hu => ?_)
    have d := c u hu
    rw [h.charge G] at d
    have hh := mul_le_mul_of_nonneg_left (bonus_cmp G u (le_top (a := C i))).2 h.pos.le
    rw [G.rk_top_cell] at hh
    linarith only [hh,d]


lemma Laws.call_witness [CutOK L] (s : K.Laws) (hg : K.regular G) (hy : M.PD Y)
    (pB : 0 ≤ B) (C : ∀ j, G.Cell j) (r : ℝ)
    (u : G.Cell i) (hu : K.reg u.val) :
    K.cell G Y i u + B * rk (u ⊓ C i) - r * rk u ≤ K.call G Y B C i r := by
  obtain ⟨_,h⟩ := s.fits hy
  exact ((hg.fit h i).tilt pB (C i)).isRaw.net_le hu r

end Kite
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
