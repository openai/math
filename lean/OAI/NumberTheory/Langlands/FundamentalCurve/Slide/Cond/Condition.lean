module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Slide.VarAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Slide.Game

/-!
# Conditioning a degree on having already acquired the prefix
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Slide

open Filter Topology MeasureTheory Set

namespace Cond

variable {n : ℕ} {p q : Price n} {ℓ : ℝ} {i : Fin n}

lemma down (s : Step p q i ℓ) : q ≤ p := by
  intro j
  by_cases e : j = i
  · subst j; linarith only [s.pos,s.at_i]
  · rw [s.elsewhere _ e]

variable {L : Type*} [CompleteLattice L] [Ranked L] (C : FlagChain L n)
  (D : Degree L)

lemma step (s : Step p q i ℓ) :
    C.pressure D q - C.pressure D p ∈ Icc 0 (ℓ*C.mass i) := by
  refine ⟨sub_nonneg.mpr (C.pressure_antitone D (down s)),
    (C.pressure_sub_le D q p).trans ?_⟩
  rw [Finset.sum_eq_single i]
  · rw [s.at_i,add_sub_cancel_left,max_eq_left s.pos]
  · intro j _ hj
    simp [s.elsewhere _ hj]
  · simp

def net (p : Price n) (x : L) := (D x).toReal - C.charge p x

variable (z : L)

def offers (p : Price n) : Set ℝ :=
  {r | ∃ x : L, D x ≠ ⊥ ∧ z ≤ x ∧ r = net C D p x}

def value (p : Price n) := sSup (offers C D z p)

/-- Extra obtainable beyond the base z. -/
def gain (p : Price n) := value C D z p - net C D p z

lemma lower (p) {x} (hx : D x ≠ ⊥) (h : z ≤ x) : net C D p x ≤ value C D z p := by
  apply le_csSup _ (show _ ∈ offers C D z p from ⟨x,hx,h,rfl⟩)
  refine ⟨C.pressure D p, ?_⟩
  rintro _ ⟨y,hy,_,rfl⟩
  exact C.le_pressure_real D p hy

lemma upper (p) {r} (h : ∀ x, D x ≠ ⊥ → z ≤ x → net C D p x ≤ r) :
    value C D z p ≤ r := by
  refine csSup_le (show (offers C D z p).Nonempty from
    ⟨_,⊤,D.top_ne_bot,le_top,rfl⟩) ?_
  rintro _ ⟨x,hx,hz,rfl⟩
  exact h x hx hz

lemma continuous : Continuous (gain C D z) := by
  let err (p q : Price n) := ∑ i, max (p i - q i) 0 * C.mass i
  have bd (p q : Price n) : value C D z q ≤ value C D z p + err p q := by
    apply upper
    intro x hx hz
    apply le_trans _ (add_le_add (lower C D z p hx hz) le_rfl)
    unfold net err
    linarith only [C.charge_sub_le p q x]
  refine Continuous.sub ?_ (show Continuous (fun p => net C D p z) from by
    unfold net FlagChain.charge; fun_prop)
  rw [continuous_iff_continuousAt]
  intro p
  have h1 : Continuous (fun q => value C D z p - err q p) := by unfold err; fun_prop
  have h2 : Continuous (fun q => value C D z p + err p q) := by unfold err; fun_prop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_
    (fun q => sub_le_iff_le_add.mpr (bd q p)) (bd p)
  · simpa [err] using h1.tendsto p
  · simpa [err] using h2.tendsto p

lemma first (p) : gain C D (C.cut 0) p = C.pressure D p := by
  simp only [gain,net,C.cut_zero,C.charge_bot,D.bot,EReal.toReal_zero,sub_zero]
  exact le_antisymm
    (upper C D ⊥ p fun _ hx _ => C.le_pressure_real D p hx)
    (C.pressure_le_real D p fun _ hx => lower C D ⊥ p hx bot_le)

lemma last (p) : gain C D (C.cut (Fin.last n)) p = 0 := by
  rw [C.cut_last,gain,sub_eq_zero]
  exact le_antisymm (upper C D ⊤ p fun _ _ h => by rw [top_le_iff.mp h])
    (lower C D ⊤ p D.top_ne_bot le_rfl)

lemma pay (h : q ≤ p) {x y} (hxy : x ≤ y) :
    net C D q x - net C D p x ≤ net C D q y - net C D p y := by
  have c := C.charge_mono _ (sub_nonneg.mpr h) hxy
  unfold net
  conv_lhs => rw [show p = q + (p-q) from (add_sub_cancel ..).symm, C.charge_add]
  conv_rhs => rw [show p = q + (p-q) from (add_sub_cancel ..).symm, C.charge_add]
  linarith only [c]

lemma anti : Antitone (gain C D z) := by
  intro q p h
  rw [gain,gain,sub_le_iff_le_add]
  apply upper
  intro x hx hz
  linarith only [pay C D h hz,lower C D z q hx hz]

variable [CutOK L]

lemma uncross (hp : Monotone p) {x y} (hx : D x ≠ ⊥) (hy : D y ≠ ⊥) :
    net C D p x + net C D p y ≤ net C D p (x ⊔ y) + net C D p (x ⊓ y) := by
  obtain ⟨hs,hi⟩ := D.finite_sup_inf hx hy
  rw [net,net,net,net,sub_add_sub_comm,sub_add_sub_comm (D (x ⊔ y)).toReal]
  refine sub_le_sub ?_ (C.charge_submod _ hp ..)
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_add, D.coe_of_ne_bot hx,
    D.coe_of_ne_bot hy, D.coe_of_ne_bot hs, D.coe_of_ne_bot hi]
  exact D.supermod ..

lemma rise (hq : Monotone q) (h : q ≤ p) :
    C.pressure D q + value C D z p ≤ value C D z q + C.pressure D p := by
  rw [← le_sub_iff_add_le]
  apply C.pressure_le_real
  intro x hx
  change net C D q x ≤ _
  rw [le_sub_comm]
  apply upper
  intro y hy hz
  obtain ⟨hs,hi⟩ := D.finite_sup_inf hx hy
  have a : net C D p (x ⊓ y) ≤ C.pressure D p := C.le_pressure_real D p hi
  linarith only [a, lower C D z q hs (hz.trans le_sup_right),uncross C D hq hx hy,
    pay C D h (show x ⊓ y ≤ y from inf_le_right)]

lemma change_gain (j : Fin (n+1)) (s : Step p q i ℓ) :
    (if j ≤ i.castSucc then C.pressure D q - C.pressure D p else 0) ≤
      gain C D (C.cut j) q - gain C D (C.cut j) p := by
  split_ifs with h
  · have hz : C.cut j ≤ C.lo i := C.mono h
    have e : net C D q (C.cut j) = net C D p (C.cut j) := by
      unfold net FlagChain.charge
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases he : k = i
      · rw [he,C.rk_cut_cell,inf_eq_left.mpr (hz.trans (C.le i)),inf_eq_left.mpr hz,
          sub_self,mul_zero,mul_zero]
      · rw [s.elsewhere _ he]
    unfold gain
    linarith only [e,rise C D (C.cut j) s.mono (down s)]
  · exact sub_nonneg.mpr (anti C D _ (down s))

variable (hc : ∀ j, D (C.cut j) ≠ ⊥)

lemma window (i : Fin n) (p) (x : C.Cell i) (hx : D x.val ≠ ⊥) :
    net C D p x.val - net C D p (C.lo i) ≤ (piece C D hc i).profit (p i) := by
  have h : (D x.val).toReal - (D (C.lo i)).toReal - p i * rk x ≤
      (piece C D hc i).profit (p i) := by
    apply EReal.coe_le_coe_iff.mp
    rw [EReal.coe_sub,EReal.coe_sub,D.coe_of_ne_bot hx,
      D.coe_of_ne_bot (show D (C.lo i) ≠ ⊥ from hc _)]
    exact Degree.net_le_profit (piece C D hc i) (p i) x
  have e := C.charge_grade p i ⊥
  rw [RankIcc.val_bot,rk_bot] at e
  rw [net,net,C.charge_grade,e]
  linarith only [h]

lemma next_gain (i : Fin n) (hp : Monotone p) :
    gain C D (C.lo i) p ≤ (piece C D hc i).profit (p i) + gain C D (C.hi i) p := by
  rw [gain,gain,sub_le_iff_le_add]
  apply upper
  intro x hx h
  have hy : D (C.hi i) ≠ ⊥ := hc _
  obtain ⟨hs,hi⟩ := D.finite_sup_inf hx hy
  have w : net C D p (x ⊓ C.hi i) - net C D p (C.lo i) ≤
      (piece C D hc i).profit (p i) :=
    window C D hc i p ⟨_,le_inf h (C.le i),inf_le_right⟩ hi
  linarith only [w, uncross C D hp hx hy, lower C D (C.hi i) p hs le_sup_right]

lemma high (s : ℝ) (h : D.profit s = 0) (hp : ∀ i, s ≤ p i) :
    C.pressure D p = 0 := by
  apply le_antisymm _ (C.pressure_nonneg ..)
  rw [← h, ← C.pressure_const]
  exact C.pressure_antitone D hp

set_option backward.isDefEq.respectTransparency.types false in
lemma low (s : ℝ) (h : D.profit s = D.total - s * rk (⊤ : L)) (hp : ∀ i, p i ≤ s) :
    C.pressure D p = ∑ i, ((piece C D hc i).total - C.mass i * p i) := by
  have e : C.pressure D p = net C D p ⊤ := by
    have h' : C.pressure D (fun _ => s) = net C D (fun _ => s) ⊤ := by
      rw [C.pressure_const,h,net,C.charge_const]; rfl
    apply le_antisymm _ (C.le_pressure_real D p D.top_ne_bot)
    apply C.pressure_le_real
    intro x hx
    have b : net C D (fun _ => s) x ≤ _ := C.le_pressure_real D _ hx
    rw [h'] at b
    change net C D p x ≤ net C D p ⊤
    linarith only [b, pay C D (show p ≤ fun _ => s from hp) (show x ≤ ⊤ from le_top)]
  rw [e,net,C.charge_top,Finset.sum_sub_distrib]
  simp only [mul_comm (p _),piece,Degree.total_slice]
  rw [C.sum_sub (fun x => (D x).toReal),D.bot,EReal.toReal_zero,sub_zero]
