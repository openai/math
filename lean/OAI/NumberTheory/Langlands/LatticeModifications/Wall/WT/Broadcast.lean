module

public import OAI.NumberTheory.Langlands.LatticeModifications.Telecast
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Playbill
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Compact.Zephyr

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.WT
open Lab Film AG Space _root_.Filter Euler Ordnance ChartBook
open scoped CoeffNorm
variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
  {σ τ : Type} [Finite σ] [Finite τ]
  {d : Dial S σ} {b : B.ChartBook τ} {f : Chord A σ B τ}
  [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  [ReelBase R] [ReelLegend R]
  {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ}
  [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
  {p : Freight (A.alcove d) b f} {C : Canvas A.D}
  {F : Matinee b}

def Signal (p : Freight (A.alcove d) b f) (i : R.I) (j : ℕ) (e : (S.profile i).Aux → ℕ)
    (C : Canvas A.D) (v : F.Valid) (x l)
    (g : MarkCH C.rep (S.profile i).word →ₗ[ℂ] ℂ) :=
  ∀ {a : ℕ} (w : Input S i a),
    let out := fun z => g (MarkCH.inject C.rep w z)
    Continuous out ∧
    (∀ z, out (C.embark z) = runeAt x l (v.redeem
      (shipped p i j e (MarkCH.inject A.D.stepRep w z)))) ∧
    ∀ (u : Plan A d i j e w) {t : RateTag} {r K}, t.j = j → 0 < r →
      u.offer.Rate (A.alcove d) t r K →
      ∀ {z m s}, Box (orthant τ) (rx f.width 1) r z x l m s →
      ∀ y, ‖out y‖ ≤ K * (rateCap t l.length F.dim r m s * F.mass z) * ‖y‖

def receiver (p : Freight (A.alcove d) b f) (i : R.I) (j : ℕ) (e : (S.profile i).Aux → ℕ)
    (C : Canvas A.D) (v : F.Valid) (x l) :=
  Classical.epsilon (Signal p i j e C v x l)

/-- Horizontal shipment on all continuous weights. -/
def broadcast (p : Freight (A.alcove d) b f) (i : R.I) (j : ℕ) (e : (S.profile i).Aux → ℕ)
    (C : Canvas A.D) (v : F.Valid) :
    MarkCH C.rep (S.profile i).word →ₗ[ℂ] MvPolynomial τ ℂ :=
  (spool F.dim).toLinearMap ∘ₗ LinearMap.pi (receiver p i j e C v 0)

lemma broadcast_degree (p : Freight (A.alcove d) b f) (i : R.I) (j : ℕ) (e : (S.profile i).Aux → ℕ)
    (C : Canvas A.D) (v : F.Valid) (z) :
    (broadcast p i j e C v z).totalDegree ≤ F.dim := degree ..

structure Channel (p : Freight (A.alcove d) b f) (i : R.I) (j : ℕ) (e : (S.profile i).Aux → ℕ) : Prop where
  compact : Compact A d i j e
  sa : (A.alcove d).Scaffold
  sb : b.Scaffold
  pg : p.Good

namespace Channel
variable (h : Channel p i j e)
include h

lemma safe : (Route.ofRat f.width).Safe (orthant σ) (orthant τ) := by
  let := h.sa.ample
  let := h.sb.ample
  obtain ⟨_,x⟩ := h.sa.active.exists
  obtain ⟨_,y,n⟩ := (h.sb.active.and (h.pg.launch x)).exists
  obtain ⟨i,_⟩ := n y
  rw [← i.base]
  exact i.good.safe_base

variable [ChowPointAPI R.k] [ProperCancel (Space R.k)]
    (C) (v : F.Valid)

lemma sent (z) : shipped p i j e z ∈ b.purse :=
  (h.compact.shipped h.sa h.pg z).purse h.pg h.sa (h.compact.purse z)

lemma signal (x l) : Signal p i j e C v x l (receiver p i j e C v x l) := by
  obtain ⟨U,hi,g⟩ := v.trail h.sb x l
  have n : (orthant τ).NN (rx f.width 1) :=
    h.safe.nn (orthant_pos.mpr (fun _ => (zero_lt_one' ℝ))).nn
  have capped {r z m s} (bx : Box (orthant τ) (rx f.width 1) r z x l m s) (t) :
      ∀ᶠ q in (U : Filter b.Spot), q.meter.CapAt (rx f.width 1) t r
        (rateCap t l.length F.dim r m s * F.mass z) := by
    filter_upwards [g] with q d
    rw [d]
    exact v.cap_at _ n bx t
  obtain ⟨u,k⟩ := h.compact.delivery h.sa h.pg C hi (by
    intro t _ r _
    obtain ⟨_,_,_,bx⟩ := box_for (orthant τ) (rx f.width 1) r x l
    exact ⟨_,capped bx t⟩)
  refine @Classical.epsilon_spec _ ( Signal p i j e C v x l) ⟨u,?_⟩
  intro a w
  exact ⟨(k w).1,fun z => ((k w).2.1 z).unique
    (v.on_trail h.sb hi g (h.sent _)),
    fun u _ _ _ jt hr rt _ _ _ bx => (k w).2.2 u jt hr rt _ (capped bx _)⟩

variable {a : ℕ} (w : Input S i a)

lemma continuous :
    Continuous (fun z => broadcast p i j e C v (MarkCH.inject C.rep w z)) :=
  (spool F.dim).continuous.comp (continuous_pi (fun l => (h.signal C v 0 l w).1))

lemma step (z) :
    broadcast p i j e C v (MarkCH.inject C.rep w (C.embark z)) =
      v.redeem (shipped p i j e (MarkCH.inject A.D.stepRep w z)) := by
  apply Eq.trans _ (runes (v.redeem_degree h.sb (h.sent _)))
  exact congrArg _ (funext fun l => (h.signal C v 0 l w).2.1 z)

lemma continuous_rune (x l) :
    Continuous (fun z => runeAt x l (broadcast p i j e C v (MarkCH.inject C.rep w z))) :=
  continuous_iff_continuousAt.mpr fun z =>
    tendsto_linear_degree (A := runeAt x l) (L := fun _ => runeAt x l)
      (.of_forall fun _ => broadcast_degree ..)
      ((h.continuous C v w).tendsto z) (fun _ => tendsto_const_nhds)

theorem estimate (u : Plan A d i j e w) {t : RateTag} {r K}
    (jt : t.j = j) (hr : 0 < r) (rate : u.offer.Rate (A.alcove d) t r K)
    {z x l m s} (bx : Box (orthant τ) (rx f.width 1) r z x l m s)
    (y) :
    ‖runeAt x l (broadcast p i j e C v (MarkCH.inject C.rep w y))‖ ≤
      K * (rateCap t l.length F.dim r m s * F.mass z) * ‖y‖ := by
  refine C.embark_dense.induction_on y (isClosed_le (h.continuous_rune C v w x l).norm
    (continuous_const.mul continuous_norm)) ?_
  intro z
  rw [h.step,← (h.signal C v x l w).2.1]
  exact (h.signal C v x l w).2.2 u jt hr rate bx _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Channel
