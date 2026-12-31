module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Altitude
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.API
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Mist
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.Tools
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.WindowOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Tower

/-!
# Budgets for the distant frame and probe tests
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Excursion
open scoped _root_.OAI.Analysis.Langlands
open ArithmeticGeometry.Langlands
open Literal Logic.Langlands.Pulse Real


structure Ridge [Scope] [Clock] {M : Mission} (L : ∀ [Tick], Stage M)
    (P T S prec cost amp : ∀ [Tick], ℝ) (W : ∀ [Tick], Pack.Box ℝ) (k : ℝ)
    {σ : ∀ [Tick], Sheet M} {V B : ∀ [Tick], Alphabet}
    (u : ∀ [Tick], V → ℝ) (low cash : ℝ) (a : ∀ [Tick], Setup σ V B) : Prop where
  trip : Distant L P T S prec cost amp W
  stake : Stake M amp W u low cash
  alt : Altitude T S
  paper : Paper k L P W prec σ
  law : Law M M.d k
  same [Tick] : a.amp = amp

namespace Ridge

open Analysis.Langlands

variable [Scope] [Clock] {M : Mission} {L : ∀ [Tick], Stage M}
  {P T S prec cost amp : ∀ [Tick], ℝ}
  {W : ∀ [Tick], Pack.Box ℝ} {k : ℝ}
  {σ : ∀ [Tick], Sheet M} {V B : ∀ [Tick], Alphabet}
  {u : ∀ [Tick], V → ℝ} {low cash : ℝ}
  {a : ∀ [Tick], Setup σ V B}

variable (h : Ridge L P T S prec cost amp W k u low cash a)
include h

lemma small : Infinitesimal (glim (amp^2)) := by
  apply h.trip.time.mono; apply leO_of_le
  · pulse; positivity
  pulse [limited_one.lt h.trip.far] with p
  exact le_mul_of_one_le_right (sq_nonneg _) p.le

lemma bonus : Limited (glim (amp^2 * log (Nat.card V))) := by
  apply (limited_std cash).of_le
  · pulse [h.stake.prize] with g; exact h.stake.pos.le.trans g
  pulse [h.stake.budget,h.trip.many.pos] with b g
  exact le_trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (by positivity)) (sq_nonneg _)) b

lemma tune : Tune prec a where
  amp := by pulse [h.trip.grid] with g; rw [h.same]; exact g.2.2.2
  size := by
    rw [h.alt.base_eq]
    convert h.trip.fine.add h.small.limited.moderate using 1
    pulse; rw [h.same]; ring
  prize := by
    convert h.bonus.moderate using 1
    pulse; rw [← h.same]; rfl

lemma data : Outcomes M.d k L P W prec a :=
  h.law.outcomes h.paper h.tune

lemma floor : uf.std low ≤ mist (ink a.prize) := by
  rw [mist_ink,← mist_std low]
  apply mist_mono
  pulse [h.stake.prize] with g
  rw [← h.same] at g; exact g

lemma budget : mist (ink a.D.l) ≤ uf.std cash := by
  have d := (limited_std (M.r+1)).mul_infinitesimal h.small
  have le : glim a.D.l ≤ uf.std cash + uf.std (M.r+1:ℝ) * glim (amp^2) := by
    pulse [h.paper.valid,h.stake.budget] with v b
    refine (a.l_le v).trans ?_
    change _ + a.amp^2 * log (Nat.card V) ≤ _
    rw [h.same]
    linarith
  apply mist_mono at le
  rw [mist_ink]
  rwa [map_add,mist_zero.mpr d,add_zero,mist_std] at le

lemma unit : Infinitesimal (ink (a.amp^2 * k)) := by
  rw [infinitesimal_ink]
  convert h.small.mul_limited (limited_std k) using 1
  pulse; rw [h.same]

lemma gap : base.log ≺ₙ glim S := by rw [h.alt.base_eq,log_ex]; exact h.alt.room

/-- Common fee unit, covering calibration and all probe test edges. -/
def price (_h : Ridge L P T S prec cost amp W k u low cash a) [Tick] :=
  W.err + 2*(M.constant M.d + M.d*S) + S + |cost|

def ε (_h : Ridge L P T S prec cost amp W k u low cash a) := fee k a _h.price

private lemma kpos : 0 ≤ k := by linarith [h.law.two]

lemma pays :
    fee k a (M.load M.d (summit S) + S) ≤ h.ε := by
  apply ink_le
  pulse [h.alt.placed.load M M.d,h.trip.far.pos,h.paper.valid] with b f v
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) h.kpos)
  unfold price
  linarith [v.box.slack,M.one_le_constant M.d, abs_nonneg cost,show 0 ≤ (M.d:ℝ)*S by positivity]

lemma tiny : Infinitesimal h.ε := by
  have x := h.small.mul_limited (limited_std (2*M.constant M.d))
  have y := h.trip.time.mul_limited (limited_std (2*M.d+1:ℝ))
  rw [ε,fee, infinitesimal_ink]
  convert (((h.trip.err.add x).add y).add h.trip.loss.abs).mul_limited
    (limited_std k) using 1
  pulse
  rw [abs_mul, abs_of_nonneg (sq_nonneg amp), h.same]; unfold price; ring

lemma down {c : ∀ [Tick], Band} (hc : Neighbor T c) :
    Route L.toMill .high (summit S) c (fun p => ∀ i : ∀ [Tick], Row,
      Often (ProbeTest M M.d W prec c ((summit S).cell i) u p h.price)) := by
  have x := h.alt.locally hc
  have y := h.alt.placed
  have t := h.alt.tunnel hc
  refine ⟨h.paper.world.link t y.toWindow x.toWindow,∅,?_,?_⟩
  · simp [Rare,glim_zero,negligible_zero]
  intro p hz _ i
  have good := h.paper.world.good_zone (t.gap y.toWindow x.toWindow)
  pulse [good,hz,h.alt.primes hc,h.trip.small,h.stake.shifts,x.load M M.d,
    (y.row i).load M M.d,h.trip.far.pos,h.paper.valid] with g z b r m x y s v
  refine ⟨g _ z, W.carrier,m,|cost|,abs_nonneg _, .inl ⟨fun a => v.box.bound _ (m a),?_⟩,?_⟩
  · unfold price; linarith
  · obtain ⟨F,e,d⟩ := r _ (b _ z)
    exact ⟨F,e.trans (exp_le_exp.mpr (by gcongr; exact le_abs_self _)),d⟩

end Ridge
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Excursion
