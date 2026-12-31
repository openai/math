module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Harbor.WaveClaim
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.LitBeacon
import OAI.NumberTheory.Langlands.Degree.DegreeProfit

/-!
# Maximizers through relaxed interval
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
attribute [local instance_reducible] Sheet.col
open Entangle Filter Topology
variable {I : Type} {U : UFrame I} {Λ : Type} {H : S.Horizons}

variable {w : Tree} {J : Type} [Fintype J]

variable {D : Ac.{0}} [Abel D] [Measured D] [Tensor D]
namespace Camera.Harbor
variable {a : Camera U Λ H} {Z : D} (p : a.Harbor Z)
variable [U.CI] [LengthComplete D] [Axial S] [EnergyTheory.{0}] [LimAPI.{0,0,0}]
variable {c : Col}

variable {t : Angle M U w} {x : w.channel → ℝ}
variable {b : a.latticeCosts w c} {d : Studio.cut Z w c → EReal}
variable {u v r : a.cord w c}

def Return (d : Studio.cut Z w c → EReal) (z : ℝ) (K) := d K - ↑(z * rk K)

structure Strict {L : Type} [Preorder L] (A B K : L) (D : L → EReal) : Prop where
  box : K ∈ Set.Icc A B
  max : ∀ X ∈ Set.Icc A B, X ≠ K → D X < D K

variable {p}

lemma Listening.strict (s : Song t x b) (h : p.Listening b d)
    (hu : p.Flash u) (hv : p.Flash v)
    {K z} (hk : Strict (p.q u) (p.q v) K (Return d z))
    (high : ∀ i, Peak (u i) (v i) (sheetCost b i) z (r i)) :
    p.q r = K := by
  choose lim bound conv using h.upper
  let n w := lim w - (↑(z * rk (p.q w)) : EReal)
  have cap w : n w ≤ Return d z (p.q w) := add_le_add (bound w) le_rfl
  have ne w : n w ≠ ⊤ := by
    refine ((cap w).trans_lt ?_).ne
    rw [Return,sub_eq_add_neg]
    exact EReal.add_lt_top ((h.nonpos s _).trans_lt (by simp)).ne (by simp [-EReal.coe_mul])
  have net w : Tendsto (fun i => (sheetCost b i).net z (w i)) U.f (𝓝 (n w)) :=
    Tendsto.comp (EReal.continuousAt_add (.inr (by simp [-EReal.coe_mul])) (.inr (by simp [-EReal.coe_mul]))) ((conv w).prodMk_nhds
      (((continuous_coe_real_ereal.tendsto _).comp ((p.rank w).const_mul z)).neg))
  have pair j k : Tendsto (fun i => (sheetCost b i).net z (j i) + (sheetCost b i).net z (k i))
      U.f (𝓝 (n j + n k)) := Tendsto.comp
        (EReal.continuousAt_add (.inl (ne j)) (.inr (ne k))) ((net j).prodMk_nhds (net k))
  have supmod : Supermodular n := fun j k => le_of_tendsto_of_tendsto (pair _ _) (pair _ _)
    (Eventually.of_forall fun i => (sheetCost b i).net_supermod ..)
  have ep {j} (f : p.Flash j) : Return d z (p.q j) = n j ∧ AddLECancellable (n j) := by
    rw [Return, h.realize s f.reg]
    unfold n
    rw [tendsto_nhds_unique (conv j) (f.sold s)]
    exact ⟨rfl, by rw [← EReal.coe_sub]; exact EReal.addLECancellable_coe _⟩
  have lo : u ≤ r := fun i => (high i).box.1
  have hi : r ≤ v := fun i => (high i).box.2
  by_contra k
  refine (hk.max _ ⟨p.q_mono lo,p.q_mono hi⟩ k).not_ge (le_trans ?_ (cap _))
  by_cases e : d K = ⊥
  · simp [Return,e]
  obtain ⟨j,rfl,f⟩ := h.attain K e
  have eq : Return d z (p.q j) = n j :=
    congrArg (· - _) (tendsto_nhds_unique f (conv j))
  calc
    _ = n j := eq
    _ ≤ n (j ⊔ u) := (ep hu).2.add_le_add_iff_right.mp ((supmod j u).trans
      (add_le_add le_rfl ((cap _).trans_eq (by
        rw [p.q_inf,inf_eq_right.mpr hk.box.1,(ep hu).1]))))
    _ ≤ n ((j ⊔ u) ⊓ v) := (ep hv).2.add_le_add_iff_right.mp ((supmod _ v).trans
      ((add_le_add ((cap _).trans_eq (by
        rw [p.q_sup,p.q_sup,sup_eq_left.mpr hk.box.1,sup_eq_right.mpr hk.box.2,
          (ep hv).1])) le_rfl).trans_eq (add_comm ..)))
    _ ≤ _ := le_of_tendsto_of_tendsto (net _) (net _) (Eventually.of_forall fun i =>
      (high i).max _ ⟨le_inf le_sup_right ((lo i).trans (hi i)),inf_le_right⟩)

end Camera.Harbor

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
