module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

public import OAI.Optimization.Langlands.Thermal.Transport
public import OAI.Probability.Langlands.CallSquare

/-!
# Rebasing and integrating calls
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators
universe u

namespace OAI.Optimization.Langlands.Thermal

open NumberTheory.Langlands Probability.Langlands

variable {C : Climate}
variable {P : Probe C} {W : Lens C} {c d : ℝ} {T T' : Score P.L}

def Pays (f : ℝ → ℝ) (x : ℝ) : Prop := Integrable f ∧ (∫ z, f z) = x

namespace Pays

variable {f g : ℝ → ℝ} {x y : ℝ}

theorem mono (hf : Pays f x) (hg : Pays g y) (e : ∀ z, f z ≤ g z) : x ≤ y := by
  rw [← hf.2, ← hg.2]
  exact integral_mono hf.1 hg.1 e

theorem add (hf : Pays f x) (hg : Pays g y) : Pays (fun z => f z + g z) (x+y) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

theorem sub (hf : Pays f x) (hg : Pays g y) : Pays (fun z => f z - g z) (x-y) :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2]⟩

theorem mul (hf : Pays f x) (t : ℝ) : Pays (fun z => t * f z) (t * x) :=
  ⟨hf.1.const_mul _, by rw [integral_const_mul, hf.2]⟩

theorem av {ι : Type*} [Fintype ι] (v : Votes ι)
    {F : ι → ℝ → ℝ} {X} (h : ∀ i, Pays (F i) (X i)) :
    Pays (fun z => v.av (F · z)) (v.av X) :=
  ⟨v.integrable (fun i => (h i).1), by
    rw [v.integral (fun i => (h i).1)]
    exact v.congr (fun i => (h i).2)⟩

end Pays

theorem Pays.comp {f x} (h : Pays f x) {a : ℝ} (ha : a ≠ 0) :
    Pays (fun z => f (a*z)) (x / |a|) := by
  refine ⟨h.1.comp_mul_left' ha, ?_⟩
  rw [Measure.integral_comp_mul_left, abs_inv, smul_eq_mul, h.2]
  ring

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] {F G : Score L}

/-- Rebased call (on mean-zero unit mass laws). -/
def cash (F : Score L) (z : ℝ) := callPayoff F.law z + min z 0

structure Center (F : Score L) : Prop where
  norm : rk (⊤ : L) = 1
  mean : F.mean = 0
  l1 : F.L1

structure Mint (F : Score L) : Prop where
  norm : rk (⊤ : L) = 1
  mean : F.mean = 0
  l2 : F.L2

omit [CutOK L] in
theorem Mint.center (h : Mint F) : Center F := ⟨h.norm, h.mean, h.l2.l1⟩

theorem Center.down (h : Center F) {z} (hz : z ≤ 0) :
    cash F z = callPayoff (F.law.map Neg.neg) (-z) := by
  have m : (∫ x, x ∂F.law) = 0 := h.mean
  have r := callPayoff_sub_reflect h.l1 z
  rw [m, Score.law_real_univ, h.norm] at r
  rw [cash, min_eq_left hz]
  linarith

theorem Center.nn (h : Center F) (z) : 0 ≤ cash F z := by
  rcases le_total z 0 with h0|h0
  · rw [h.down h0]
    exact callPayoff_nonneg ..
  · simpa [cash, h0] using callPayoff_nonneg F.law z

theorem Mint.pays (h : Mint F) : Pays (cash F) (F.pair F / 2) := by
  classical
  have l : MemLp id 2 F.law := (memLp_two_iff_integrable_sq (by fun_prop)).mpr h.l2
  let u := callPayoff F.law
  let d := callPayoff (F.law.map Neg.neg)
  have eu : Pays ((Set.Ioi 0).indicator u) (∫ z in Set.Ioi 0, u z) :=
    ⟨(integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_callPayoff l 0),
      integral_indicator measurableSet_Ioi⟩
  have ed : Pays ((Set.Ici 0).indicator d) (∫ z in Set.Ioi 0, d z) := by
    constructor
    · rw [integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
      exact integrableOn_callPayoff (memLp_id_map_neg l) 0
    · rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have eq : cash F = fun z => (Set.Ioi 0).indicator u z + (Set.Ici 0).indicator d (-z) := by
    ext z
    rcases le_or_gt z 0 with hz|hz
    · simp [h.center.down hz, d, hz]
    · simp [cash, u, hz, hz.le, not_le.mpr hz]
  rw [eq, Score.pair_self_eq_integral, integral_sq_eq_callPayoff l]
  simpa using eu.add (ed.comp (show (-1:ℝ) ≠ 0 by norm_num))

theorem Center.mint (h : Center F) {g} (ig : Integrable g) (b : ∀ z, cash F z ≤ g z) :
    Mint F := by
  have con : Continuous (cash F) := (continuous_callPayoff h.l1).add
    (continuous_id.min continuous_const)
  have i : Integrable (cash F) :=
    ig.mono' con.aestronglyMeasurable (.of_forall fun z => by
      rw [Real.norm_of_nonneg (h.nn z)]
      exact b z)
  refine ⟨h.norm, h.mean, ?_⟩
  apply (memLp_two_iff_integrable_sq (f := id) (by fun_prop)).mp
  refine memLp_two_of_callPayoff h.l1 ?_ ?_
  · refine i.integrableOn.congr_fun (fun z hz => ?_) measurableSet_Ioi
    simp [cash, (show 0 < z from hz).le]
  · refine (i.comp_mul_left' (R := -1) (by norm_num)).integrableOn.congr_fun
      (fun z hz => ?_) measurableSet_Ioi
    dsimp only
    rw [neg_one_mul, h.down (neg_nonpos.mpr (show 0 < z from hz).le), neg_neg]

theorem Mint.layer (h : Mint F) (k : Mint G) :
    Pays (fun z => F.pair (.ind (G.ge z))) (F.pair G) := by
  have e : (fun z => F.pair (.ind (G.ge z))) = F.pairLayer G := by
    ext; simp [Score.pairLayer, h.mean]
  rw [e]
  exact ⟨(h.l2.pair_by_layer k.l2).1, (h.l2.pair_by_layer k.l2).2.symm⟩

theorem Probe.mint (P : Probe C) : Mint P.root :=
  ⟨P.norm, P.centered _, (P.bounded _).l2⟩

namespace Tail

variable (B : Tail P)

theorem mint (i) : Mint (B.B i) := ⟨P.norm, B.mean i, (B.range i).l2⟩

def energy (W : Lens C) := W.v.av (fun i => (B.B i).pair (B.B i))

def pile (W : Lens C) (z) := W.v.av (fun i => cash (B.B i) z)

theorem pile_eq (W : Lens C) (z) : B.pile W z = B.call W z + min z 0 := by
  simp [pile, cash, Votes.add, Votes.const, call]

theorem nn (W : Lens C) (z) : 0 ≤ B.pile W z :=
  W.v.ge fun i => (B.mint i).center.nn z

theorem pays (W : Lens C) : Pays (B.pile W) (B.energy W / 2) := by
  unfold energy
  rw [← Votes.div]
  exact Pays.av W.v (fun i => (B.mint i).pays)

end Tail

namespace Pulse

variable (s : Pulse P W)

theorem save (hc : 0 < c) (B z) : cash (s.read c B) z ≤ B.inwards.pile W z := by
  rw [Tail.pile_eq]
  exact add_le_add (s.call_le hc B z) le_rfl

theorem mint (hc : 0 < c) (B) : Mint (s.read c B) :=
  Center.mint ⟨W.norm, s.read_mean hc B, (s.D c B.legs).hn_l1⟩
    (B.inwards.pays W).1 (s.save hc B)

theorem energy (hc : 0 < c) (B) :
    (s.read c B).pair (s.read c B) ≤ B.inwards.energy W := by
  linarith [(s.mint hc B).pays.mono (B.inwards.pays W) (s.save hc B)]

theorem good_box (g : s.Good) (hc : 0 < c) :
    W.v₂ P ≤ 2 * (∫ z in P.box, cash (s.read c P.tail) z) + C.r * C.θ * (1 + 2*C.ε) := by
  simpa only [read, Tail.legs_base, cash, Degree.profit_eq_callPayoff] using g c hc

theorem return_energy (g : s.Good) (hc : 0 < c) :
    W.v₂ P ≤ (s.read c P.tail).pair (s.read c P.tail) + C.r * C.θ * (1 + 2*C.ε) := by
  have k := s.mint hc P.tail
  have l : (∫ z in P.box, cash (s.read c P.tail) z) ≤
      (s.read c P.tail).pair (s.read c P.tail) / 2 :=
    (setIntegral_le_integral k.pays.1 (.of_forall k.center.nn)).trans_eq k.pays.2
  linarith [s.good_box g hc]

end Pulse
end OAI.Optimization.Langlands.Thermal

