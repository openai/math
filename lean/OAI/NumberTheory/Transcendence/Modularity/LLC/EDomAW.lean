module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.CDom


public section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

variable {q : Nat.Primes} {m n : Lvl} {g : GLAd}

namespace Lvl.Safe

lemma setDepth_zero (hm : Safe q m) : hm.setDepth 0 = hm.away := by
  ext
  simp [setDepth]

lemma depth_away (hm : Safe q m) (r) :
    hm.away.depth r = if r = q then 0 else m.depth r := by
  rw [← hm.setDepth_zero, hm.depth_setDepth]

lemma setDepth_dvd (hm : Safe q m) {i j} (h : i ≤ j) : hm.setDepth i ≤ hm.setDepth j := by
  rw [le_iff_depth]
  intro r
  simp only [depth_setDepth]
  split
  · exact h
  · exact le_rfl

lemma setDepth_self (hm : Safe q m) : hm.setDepth (m.depth q) = m :=
  Lvl.ext hm.away_mul

lemma le_setDepth (hm : Safe q m) (i) : m ≤ hm.setDepth i ↔ m.depth q ≤ i :=
  ⟨fun h => (depth_mono q h).trans_eq (hm.depth_setDepth_self _),
   fun h => hm.setDepth_self.ge.trans (hm.setDepth_dvd h)⟩

lemma away_mono (hm : Safe q m) (hn : Safe q n) (h : m ≤ n) : hm.away ≤ hn.away := by
  rw [le_iff_depth]
  intro r
  simp only [depth_away]
  split
  · exact le_rfl
  · exact depth_mono r h

end Lvl.Safe

lemma Dom.setDepth (h : Dom m n g) (hm : Safe q m) (hn : Safe q n)
    (hg : g q ∈ GLq.K q) (d) :
    Dom (hm.setDepth d) (hn.setDepth d) g := by
  rw [dom_iff_condNum]
  intro r
  rw [hm.depth_setDepth, hn.depth_setDepth]
  split
  · subst r; rw [GLq.condNum_of_mem_K _ hg, one_mul]
  · exact dom_iff_condNum.mp h r

lemma Dom.away (h : Dom m n g) (hm : Safe q m) (hn : Safe q n)
    (hg : g q ∈ GLq.K q) :
    Dom hm.away hn.away g := by
  rw [← hm.setDepth_zero, ← hn.setDepth_zero]
  exact h.setDepth hm hn hg 0

lemma Scaled.single_inv (h : m ≤ n) (hd : m.depth q < n.depth q) {x : GLq q}
    (hx : GLq.sm q x ≤ 1) (hdx : GLq.r q ≤ ‖x.det.val‖) :
    Scaled m n (GLAd.single q x⁻¹) := by
  refine ⟨h, fun r => ?_, ?_⟩
  · rw [sm_central_mul]
    by_cases he : r = q
    · subst r
      have hd' : GLq.r q ^ n.depth q / GLq.r q ^ m.depth q ≤ GLq.r q := by
        rw [div_le_iff₀ (pow_pos (GLq.r_pos _) _), ← pow_succ']
        exact (pow_right_strictAnti₀ (GLq.r_pos _) (GLq.r_lt _)).antitone hd
      rw [Lvl.ratio_norm, show GLAd.single q x⁻¹ q = x⁻¹ by simp [GLAd.single]]
      refine (mul_le_mul_of_nonneg_right (hd'.trans hdx) (GLq.sm_pos ..).le).trans ?_
      rw [GLq.sm_inv, mul_inv_cancel_left₀ (ne_of_gt ((GLq.r_pos _).trans_le hdx))]
      exact hx
    · rw [show GLAd.single q x⁻¹ r = 1 by simp [GLAd.single, he], GLq.sm_one, mul_one]
      rw [Lvl.ratio_cast h, Rat.cast_natCast]
      exact GLq.norm_nat ..
  · rw [← map_inv, inv_inv]
    intro r
    by_cases he : r = q
    · subst r; simpa [GLAd.single] using hx
    · simp [GLAd.single, he]

lemma Scaled.single_fricke (h : m ≤ n) (hd : m.depth q < n.depth q) :
    Scaled m n (GLAd.single q (GLq.W q)⁻¹) := by
  refine .single_inv h hd ?_ ?_
  · rw [GLq.sm_le_iff]
    simp [Fin.forall_fin_two, -Padic.norm_p, GLq.norm_q, (GLq.r_lt q).le]
  · rw [GLq.det_W]
    simp [-Padic.norm_p, GLq.norm_q]

lemma Scaled.single_a (h : m ≤ n) (hd : m.depth q < n.depth q) :
    Scaled m n (GLAd.single q (GLq.a q (GLq.πq q)⁻¹)) := by
  rw [map_inv]
  refine .single_inv h hd ?_ ?_
  · rw [GLq.sm_le_iff]
    simp [Fin.forall_fin_two, -Padic.norm_p, GLq.norm_q, (GLq.r_lt q).le]
  · rw [G2.det_a]
    simp [-Padic.norm_p, GLq.norm_q]

lemma Dom.single_fricke (h : m ≤ n) (hd : m.depth q < n.depth q) :
    Dom m n (GLAd.single q (GLq.W q)) := by
  rw [← dom_inv, ← map_inv]
  exact (Scaled.single_fricke h hd).dom

lemma Dom.single_a (h : m ≤ n) (hd : m.depth q < n.depth q) :
    Dom m n (GLAd.single q (GLq.a q (GLq.πq q))) := by
  rw [← dom_inv, ← map_inv, ← map_inv]
  exact (Scaled.single_a h hd).dom

lemma Dom.single_I (m) {k : GLq q} (hk : k ∈ GLq.I q) : Dom m m (GLAd.single q k) :=
  .k _ ((GLAd.single_mem_K _ _).mpr (GLq.K0_le q 1 hk))

end OAI.NumberTheory.Transcendence.Modularity.LLC

@[expose] section
namespace OAI.NumberTheory.Transcendence.Modularity.LLC

open Filter

/-- Safe levels of fixed depth. -/
@[ext]
structure DLvl (q : Nat.Primes) (d : ℕ) where
  lvl : Lvl
  safe : Safe q lvl
  depth : lvl.depth q = d
deriving DecidableEq

namespace DLvl

variable {q : Nat.Primes} {d : ℕ}

instance : CoeOut (DLvl q d) Lvl := ⟨lvl⟩

lemma lvl_injective : Function.Injective (lvl : DLvl q d → Lvl) :=
  fun _ _ h => DLvl.ext h

instance : SemilatticeSup (DLvl q d) where
  le m n := m.lvl ≤ n.lvl
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h h' := lvl_injective (le_antisymm h h')
  sup m n := ⟨m.lvl ⊔ n.lvl, m.safe.mono le_sup_left, by simp [m.depth, n.depth]⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le

instance : DecidableLE (DLvl q d) :=
  fun m n => inferInstanceAs (Decidable (m.lvl ≤ n.lvl))

lemma lvl_le {m n : DLvl q d} : m.lvl ≤ n.lvl ↔ m ≤ n := Iff.rfl
lemma lvl_mono : Monotone (lvl : DLvl q d → Lvl) := fun _ _ h => h

lemma lvl_sup (m n : DLvl q d) : (m ⊔ n).lvl = m.lvl ⊔ n.lvl := rfl

attribute [simp] depth

def _root_.OAI.NumberTheory.Transcendence.Modularity.LLC.Lvl.Safe.dlvl {m : Lvl} (hm : Safe q m) (e : ℕ) :
    DLvl q e :=
  ⟨_, hm.setDepth_safe _, hm.depth_setDepth_self _⟩

instance : Inhabited (DLvl q d) := ⟨(Lvl.safe_twenty q).dlvl d⟩

def setDepth (m : DLvl q d) (e : ℕ) : DLvl q e := m.safe.dlvl e

lemma lvl_setDepth (m : DLvl q d) (e) : (m.setDepth e).lvl = m.safe.setDepth e := rfl

lemma le_setDepth (m : DLvl q d) {e} (h : d ≤ e) : m.lvl ≤ (m.setDepth e).lvl :=
  (m.safe.le_setDepth _).mpr (m.depth.le.trans h)

lemma eventually_dom (m : DLvl q d) {g : GLAd} (hg : g q ∈ GLq.K q) :
    ∀ᶠ n : DLvl q d in atTop, Dom m n g := by
  obtain ⟨n, hn, hs, hd⟩ := exists_dom_depth m q hg
  filter_upwards [eventually_ge_atTop (⟨n, hs, hd.trans m.depth⟩ : DLvl q d)] with _ he
  exact hn.mono_right he

lemma setDepth_mono (e : ℕ) : Monotone (fun m : DLvl q d => m.setDepth e) :=
  fun m n h => ((Dom.one h).setDepth m.safe n.safe (one_mem _) e).le

lemma setDepth_same (m : DLvl q d) : m.setDepth d = m :=
  DLvl.ext ((congrArg m.safe.setDepth m.depth.symm).trans m.safe.setDepth_self)

lemma ext_depth {m n : DLvl q d} (h : ∀ r ≠ q, m.lvl.depth r = n.lvl.depth r) : m = n := by
  have e (r) : m.lvl.depth r = n.lvl.depth r := by
    rcases eq_or_ne r q with rfl|hn
    · simp
    · exact h r hn
  exact DLvl.ext (le_antisymm (Lvl.le_iff_depth.mpr fun r => (e r).le)
    (Lvl.le_iff_depth.mpr fun r => (e r).ge))

lemma setDepth_setDepth (m : DLvl q d) (e e') :
    (m.setDepth e).setDepth e' = m.setDepth e' := by
  refine ext_depth fun r hr => ?_
  simp only [lvl_setDepth, Lvl.Safe.depth_setDepth, hr, ite_false]

def depthIso (d e) : DLvl q d ≃o DLvl q e where
  toFun m := m.setDepth e
  invFun m := m.setDepth d
  left_inv m := (setDepth_setDepth ..).trans (setDepth_same _)
  right_inv m := (setDepth_setDepth ..).trans (setDepth_same _)
  map_rel_iff' := by
    intro x y
    refine ⟨fun h => ?_, fun h => setDepth_mono e h⟩
    change x.setDepth e ≤ y.setDepth e at h
    simpa only [setDepth_setDepth, setDepth_same] using setDepth_mono d h

/-- Lower level (definitionally `m.safe.away`). -/
def low (m : DLvl q d) : DLvl q 0 :=
  ⟨m.safe.away, m.safe.away_safe, by simp [Lvl.Safe.depth_away]⟩

lemma low_lvl (m : DLvl q d) : m.low.lvl = m.safe.away := rfl

lemma low_le (m : DLvl q d) : m.low.lvl ≤ m.lvl := m.safe.away_le

lemma setDepth_zero (m : DLvl q d) : m.setDepth 0 = m.low :=
  DLvl.ext m.safe.setDepth_zero

lemma low_mono : Monotone (low : DLvl q d → DLvl q 0) :=
  fun m n h => m.safe.away_mono n.safe h

lemma low_setDepth (m : DLvl q d) (e : ℕ) : (m.setDepth e).low = m.low := by
  simp only [← setDepth_zero, setDepth_setDepth]

lemma dom_fricke (m : DLvl q d) {e : ℕ} (h : d < e) :
    Dom m (m.setDepth e) (GLAd.single q (GLq.W q)) :=
  .single_fricke (m.le_setDepth h.le) (by simpa)

end DLvl

lemma Dom.low {q : Nat.Primes} {a b : ℕ} {m : DLvl q a} {n : DLvl q b} {g : GLAd}
    (h : Dom m n g) (hg : g q ∈ GLq.K q) : Dom m.low n.low g :=
  h.away m.safe n.safe hg

end OAI.NumberTheory.Transcendence.Modularity.LLC

end
