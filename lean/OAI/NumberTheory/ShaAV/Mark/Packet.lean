module

public import OAI.NumberTheory.ShaAV.Mark.Good
public import OAI.NumberTheory.ShaAV.Mark.Columns
public import OAI.NumberTheory.ShaAV.Mark.JetCore
public import OAI.NumberTheory.ShaAV.Mark.Slope
public import OAI.NumberTheory.ShaAV.Taylor.PacketKit

/-! ## Packet maps as integral linear systems -/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace SAV.Mark

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC MvPowerSeries

variable [NNData]

/-- Setup for packet interpolation and marking. Includes degree slack also
paying for first-order interpolation at an additional point. -/
structure Setup (X : AV) {p : Nat.Primes} (e : Pad p) (K : Amb)
    (m L : ℕ) {ι : Type} [Fintype ι] (z : ι → X) (i : ι → X.ι) : Prop where
  good : Good X e
  defined : X.Defined K
  rat : ∀ a, X.Rat K (z a)
  peak : ∀ a, X.Peak (.fin e) (z a) (i a)
  sep : Pairwise fun a b => 1 ≤ X.chord (.fin e) (z a) (z b)
  degree : m + X.jetSlack + 2 +
    (Fintype.card ι - 1) * (m * X.e + 1) + (X.e + 1) ≤ L

variable {X : AV} {ι : Type}

def packet (X : AV) (m : ℕ) (b : ι → MvPowerSeries (Fin X.g) ℂ) :
    ι → {d : Fin X.g →₀ ℕ // Finsupp.weight X.wt d ≤ m * X.e} → ℂ :=
  fun a d => coeff d.val (b a)

namespace Setup

variable {p : Nat.Primes} {e : Pad p} {K : Amb} {m L : ℕ} [Fintype ι]
variable {z : ι → X} {i : ι → X.ι} (S : Setup X e K m L z i)

local notation "w" => World.fin e

/-- Linear map from rows of coefficients to packets of Taylor coefficients. -/
def system :
    Row X L →ₗ[ℂ] ι → {d : Fin X.g →₀ ℕ // Finsupp.weight X.wt d ≤ m * X.e} → ℂ :=
  LinearMap.pi fun a => LinearMap.pi fun d =>
    (coeff d.val).comp ((jetLM (S.peak a).ne L).comp (rowForm X L))

lemma system_eq {r : Row X L} {b : ι → MvPowerSeries (Fin X.g) ℂ} :
    S.system r = packet X m b ↔
      ∀ a d, Finsupp.weight X.wt d ≤ m * X.e →
        coeff d (jet X (z a) (i a) L (rowForm X L r).val) = coeff d (b a) :=
  ⟨fun h a d hd => congrFun (congrFun h a) ⟨d, hd⟩,
    fun h => funext fun a => funext fun d => h a d.val d.property⟩

variable [PacketKit] [X.Standard] [X.Algebraic]

lemma solve {b : ι → MvPowerSeries (Fin X.g) ℂ} (hb : ∀ a d, (w).v (coeff d (b a)) ≤ 1) :
    ∃ r, S.system r = packet X m b ∧ ∀ k, (w).v (r k) ≤ 1 := by
  obtain ⟨f,hf,hi,hm⟩ := PacketKit.interpolate X e S.good.slack S.good.disc S.good.jet
    z i S.peak S.sep m (le_trans (Nat.le_add_right ..) S.degree) b hb
  obtain ⟨r,hr,he⟩ := rowForm_ev hf hi
  refine ⟨r, S.system_eq.mpr fun a d hd => ?_, hr⟩
  rw [he, jet_ev (S.peak a).ne hf]
  exact hm a d hd

/-- Off the marked disks, the kernel controls value and any derivative. -/
lemma controls {x : X} (hx : ∀ a, 1 ≤ X.chord w (z a) x)
    {j : X.ι} (hj : X.Peak w x j) {h} (hh : (w).sup h = 1)
    {u v} (hu : (w).v u ≤ 1) (hv : (w).v v ≤ 1) :
    ∃ r, (∀ k, (w).v (r k) ≤ 1) ∧ S.system r = 0 ∧
      constantCoeff (jet X x j L (rowForm X L r).val) = u ∧
      slope h (jet X x j L (rowForm X L r).val) = v := by
  obtain ⟨A,hA,rfl,rfl⟩ := slope_realize w hh hu hv
  obtain ⟨f,hf,hi,hm,hx'⟩ := PacketKit.mix X e S.good.slack S.good.disc S.good.jet
    z i S.peak S.sep x j hj hx m S.degree 0 (by simp) A hA
  obtain ⟨r,hr,he⟩ := rowForm_ev hf hi
  refine ⟨r,hr,?_,?_⟩
  · rw [show (0 : _) = packet X m (0 : ι → _) by funext; simp [packet], S.system_eq]
    intro a d hd
    rw [he, jet_ev (S.peak a).ne hf]
    exact hm a d hd
  rw [he, jet_ev hj.ne hf]
  constructor
  · simpa using hx' 0 (by simp)
  rw [slope_apply,slope_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hx' _ (by simpa [Finsupp.weight_single] using X.wt_le k)]

end Setup
end SAV.Mark
