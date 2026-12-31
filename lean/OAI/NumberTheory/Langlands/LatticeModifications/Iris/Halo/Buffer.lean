module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo.Rival

/-! # Lane buffer

A windowed neutral mask, peeled within a paid lane, pays an earlier
flag from aperture slightly inside. This uses a pointwise same-depth
inequality and payment across depths. Also works under spectators.
-/

set_option backward.isDefEq.lazyProjDelta false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
open Filter
open scoped Ac Topology

variable {I : Type} {d : Desk I}
variable {Z M : Type} (g : Country Z M)

def first (h : Fee Z) : Fee (Z × Z) := h ∘ Prod.fst

theorem fair_first {h : Fee Z} (hh : Fair h) : Fair (first h) := fair_pre hh _

theorem fair_mark (c : M) {u t} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    Fair (g.mark c u t) := fair_badge (mul_nonneg hu ht) _

theorem fair_flag {h} (hh : Fair h) (c : M) {u t} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    Fair (g.flag h c u t) := fair_add (fair_first hh) (fair_mark g c hu ht)

variable {g} {X : Cord d} [Rich X] {p : Tariff (Z × Z) X}
variable {h : Fee Z} {H u v t N z W : ℝ}

theorem reserve (hp : p.Good) (hh : Fair h) (c : M)
    (hu : 0 ≤ u) (ht : 0 ≤ t) :
    lag (u*t) (buy p (first h)) ≤ buy p (g.flag h c u t) := by
  have pr := mul_nonneg hu ht
  rw [←dearer hp (fair_first hh) pr]
  apply dear hp (fair_flag g hh c hu ht) (fair_plus (fair_first hh) pr)
  intro j
  apply add_le_add le_rfl
  unfold Country.mark badge
  split <;> first | exact le_rfl | exact pr


theorem buffer (hp : p.Good) (hh : Fair h) (cap : ∀ j, h j ≤ H)
    (c : M) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : 0 ≤ t) (hN : 0 ≤ N)
    (hz : 0 ≤ z) (hw : 0 ≤ W) (hw' : z+H+u*t ≤ W) (deep : z+H ≤ (v-u)*N)
    (falls : buy p (g.flag h c u N) ≤ buy p (g.flag h c u t)) :
    (buy p (g.mark c v N) ⊔ lag W ⊤) ⊓ lag z (buy p (first h)) ≤
      lag z (buy p (g.flag h c u t)) := by
  have base : lag W ⊤ ≤ lag z (buy p (first h)) := by
    rw [←bought hp,←dearer hp fair_zero hw, ←dearer hp (fair_first hh) hz]
    apply dear hp (fair_plus (fair_first hh) hz) (fair_plus fair_zero hw)
    intro j
    simp only [plus,first,Function.comp_apply,Pi.zero_apply,zero_add]
    linarith only [cap j.1, mul_nonneg hu ht, hw']
  rw [sup_comm]
  apply (IsModularLattice.sup_inf_le_assoc_of_le _ base).trans
  apply sup_le
  · rw [←bought hp, ←dearer hp fair_zero hw,
      ←dearer hp (fair_flag g hh c hu ht) hz]
    apply dear hp (fair_plus (fair_flag g hh c hu ht) hz) (fair_plus fair_zero hw)
    intro j
    simp only [plus,Pi.zero_apply,zero_add,Country.flag,Country.mark,badge]
    split <;> linarith only [cap j.1, mul_nonneg hu ht, hw']
  · apply le_trans _ (lag_le falls)
    rw [←dearer hp (fair_first hh) hz,←dearer hp (fair_flag g hh c hu hN) hz,
      ←expensive hp (fair_mark g c hv hN) (fair_plus (fair_first hh) hz)]
    apply dear hp (fair_plus (fair_flag g hh c hu hN) hz)
      (fair_max (fair_mark g c hv hN) (fair_plus (fair_first hh) hz))
    intro j
    simp only [plus,first,Function.comp_apply,Pi.sup_apply, Country.flag,Country.mark,badge]
    split
    · exact le_sup_of_le_left (by linarith only [cap j.1, deep])
    · rw [add_zero]
      exact le_sup_right

variable [GeneralizedBooleanAlgebra M]

/-- The joint earlier charge, if paying cell by cell (and the lane). -/
theorem collect (hp : p.Good) (hh : Fair h)
    {K : ℝ} (hg : g.Sunny K)
    (hu : 0 ≤ u) (ht : 0 ≤ t) {Ω : M} (π : Finpartition Ω) :
    buy p (first h) ⊓ (π.parts.inf fun c => buy p (g.flag h c u t)) =
      buy p (g.flag h Ω u t) := by
  classical
  have bot : g.flag h ⊥ u t = first h := by
    ext j
    simp [Country.flag,Country.mark,badge,hg.hit_bot, first]
  have add (c d) : g.flag h (c ⊔ d) u t = g.flag h c u t ⊔ g.flag h d u t := by
    ext j
    simp only [Country.flag,Country.mark,badge,hg.hit_sup,Pi.sup_apply]
    have e : h j.1 + 0 ≤ h j.1 + u*t := add_le_add le_rfl (mul_nonneg hu ht)
    by_cases k : g.hit c t j <;> by_cases l : g.hit d t j <;>
      simp only [k,l] <;> simp [mul_nonneg hu ht]
  suffices ∀ s : Finset M,
      buy p (first h) ⊓ (s.inf fun c => buy p (g.flag h c u t)) =
        buy p (g.flag h (s.sup id) u t) by rw [this, π.sup_parts]
  intro s
  induction s using Finset.induction_on with
  | empty => simp [bot]
  | insert i s h ih =>
    rw [Finset.inf_insert,inf_left_comm,ih,Finset.sup_insert,add,
      expensive hp (fair_flag g hh _ hu ht) (fair_flag g hh _ hu ht)]
    rfl


theorem Thick.wall {a : Patch X} (ha : Thick a) (F : Cord d) [Rich F] :
    Thick (wall F a) := by
  obtain ⟨b,hb,h⟩ := ha
  exact ⟨b,hb,by simpa only [wall_lag,wall_top] using wall_le F h⟩

/-- Test on an arbitrary spectator. -/
theorem battery_buffer (hp : p.Good) (hh : Fair h) (cap : ∀ j, h j ≤ H)
    {K} (hg : g.Sunny K) {Ω} (π : Finpartition Ω)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 ≤ t) (hN : 0 ≤ N)
    (hz : 0 ≤ z) (hw : 0 ≤ W) (hw' : z+H+u*t ≤ W) (deep : z+H ≤ (v-u)*N)
    (falls : ∀ c, buy p (g.flag h c u N) ≤ buy p (g.flag h c u t))
    {F : Cord d} [Rich F] {a : Patch (X*F)}
    (lane : a ≤ wall F (buy p (first h)))
    (masks : lag z a ≤ wall F (π.parts.inf fun c => buy p (g.mark c v N) ⊔ lag W ⊤)) :
    a ≤ wall F (buy p (g.flag h Ω u t)) := by
  rw [←collect hp hh hg hu ht π,wall_inf,wall_many]
  apply le_inf lane (Finset.le_inf _)
  intro c hc
  apply ((rich_fee hp (fair_flag g hh c hu ht)).wall F).reflect hz
  rw [←wall_lag]
  apply le_trans _ (wall_le _ (buffer hp hh cap c hu hv ht hN hz hw hw' deep (falls c)))
  rw [wall_inf,wall_lag]
  exact le_inf (masks.trans (wall_le _ (Finset.inf_le hc))) (lag_le lane)


/-- Pay `f`. A depth-`W` payment over it is also found in a depth-`b`
payment over `h`; this may force a higher payment `k` from a max inequality
(the screen on a sensor). -/
theorem screen {t : Tariff Z X} (ht : t.Good) {b} (hb : 0 ≤ b) (hw : 0 ≤ W)
    {f h k} (hf : Fair f) (hh : Fair h) (hk : Fair k)
    (le : plus k W ≤ plus f W ⊔ plus h b)
    {F : Cord d} [Rich F] {a : Patch (X*F)}
    (af : a ≤ wall F (buy t f)) (lagged : lag W a ≤ lag b (wall F (buy t h))) :
    a ≤ wall F (buy t k) := by
  apply ((rich_fee ht hk).wall F).reflect hw
  rw [←wall_lag, ←dearer ht hk hw]
  apply le_trans _ (wall_le _ (dear ht (fair_plus hk hw)
    (fair_max (fair_plus hf hw) (fair_plus hh hb)) le))
  rw [expensive ht (fair_plus hf hw) (fair_plus hh hb),dearer ht hf hw,
    dearer ht hh hb,wall_inf,wall_lag,wall_lag]
  exact le_inf (lag_le af) lagged

end OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
