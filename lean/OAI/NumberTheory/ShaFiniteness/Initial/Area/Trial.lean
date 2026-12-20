module

public import OAI.NumberTheory.ShaFiniteness.Initial.Show
public import OAI.NumberTheory.ShaFiniteness.FS.PassEv
public import OAI.NumberTheory.RankCircuits.Analytic.PNT

/-!
# Comparing two section profiles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Area

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Filter Topology
variable {D : Script} {S : Square D} [TapeTheory]

open Stage.Obj

theorem len_ev_sat_le (B : S.tape.Hist) (X : S.tape.Cut) (s : S.menu)
    {w v : ℝ} (hv : w+B.cost ≤ v) :
    len ((S.ev s w).map (S.tape.sat X w)) ≤
      len ((S.ev s v).map (S.tape.sec B X v)) := by
  obtain ⟨f,hf,hs,hn,hc,h⟩ := S.tape.clearing B
  have hc' : w + f.cost D.n ≤ v := by linarith
  have hi := ((S.slot s).vert_scalar_bijective hf.rat hs hn).1
  rw [← Hom.len_map_of_injective hi, ← Hom.comp_map, ← S.ev_send s hf hc', Hom.comp_map]
  exact len_mono ((S.ev s v).map_mono (le_inf
    (((S.send f w v).map_le_range _).trans (h hv))
    (S.tape.module_sat X hf hs hc')))

theorem ev_sol_top (B : S.tape.Hist) (s : S.menu) {w : ℝ}
    (hw : s.val.width+B.cost ≤ w) :
    (S.ev s w).map (S.tape.sol B w) = ⊤ := by
  apply eq_of_len_eq le_top
  have h := len_ev_sat_le B ⊤ s hw
  rw [S.tape.sat_top,Pi.top_apply,Hom.map_top,
      Hom.range_eq_top.mpr (S.ev_bijective s).2,S.tape.sec_top] at h
  exact le_antisymm (len_mono le_top) h

structure Trial (S : Square D) [TapeTheory] where
  pnt : PNT.Basic
  showData : S.Show
  good : S.tape.Cut → Prop
  view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut
  B : S.tape.Hist
  test : S.menu
  ready : S.Ready good view B

namespace Trial
variable (T : Trial S)

abbrev mu : ℝ := T.test.val.width

abbrev solutions : S.Sections := S.tape.sol T.B

def zeroes : S.Sections :=
  T.solutions ⊓ (fun w => (S.ev T.test w).ker)

abbrev charged (s : S.menu) (w : ℝ) :=
  S.chargedWith T.view T.B s w

lemma sigma_module : S.Module T.solutions := S.tape.module_sol _

lemma sigma_prefix : S.PrefixClosed T.solutions := S.tape.prefixClosed_sol _

lemma zeroes_le_sol (w) : T.zeroes w ≤ T.solutions w := inf_le_left

lemma zeroes_le_ker (w) : T.zeroes w ≤ (S.ev T.test w).ker := inf_le_right

lemma zeroes_good (w) : (S.V w).Good (T.zeroes w) :=
  (S.tape.neutral_sol T.B w).good.inf (S.integral_ev T.test w).rational.ker

lemma zeroes_module : S.Module T.zeroes := by
  refine T.sigma_module.inf ?_
  intro f hf _ w w' hw
  rw [Hom.map_le]
  intro x hx
  rw [Hom.mem_ker,S.ev_send_apply T.test hf hw,Hom.mem_ker.mp hx,map_zero]

lemma zeroes_prefix : S.PrefixClosed T.zeroes := by
  refine T.sigma_prefix.inf ?_
  intro w w' hw
  change ((S.ev T.test w').comp _).ker = _
  rw [S.ev_send_one T.test hw]

/-- Our analogue of G + G⁰ in each large width. Use generation by
all affordable scalars. -/
def pool (t : ℝ) : S.Sections :=
  S.gen T.solutions t ⊔ S.gen T.zeroes (t+T.mu)

abbrev bank (t : ℝ) := S.tape.span T.solutions t ⊔ S.tape.span T.zeroes (t+T.mu)

lemma tendsto_bank (t : ℝ) :
    Tendsto (fun W => len (T.pool t W) / W) atTop (𝓝 (len (T.bank t))) := by
  unfold bank Tape.span
  rw [← S.tape.generic_sup]
  exact S.tape.tendsto_generic ((S.module_gen ..).sup (S.module_gen ..))

lemma pool_final {t W : ℝ} (ht : t ≤ W) (s : S.menu) (hs : s.val.width+T.B.cost ≤ t) :
    (S.ev s W).map (T.pool t W) = ⊤ := by
  have k : (S.send 1 t W).map (T.solutions t) ≤ T.pool t W :=
    (S.map_le_gen _ Op.good_one Op.scalar_one' (D.wc_one ht)).trans le_sup_left
  have h := (S.ev s W).map_mono k
  rw [← Hom.comp_map,S.ev_send_one s ht,ev_sol_top T.B s hs] at h
  exact top_le_iff.mp h

end Trial
end OAI.NumberTheory.ShaFiniteness.Area
