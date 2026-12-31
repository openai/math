module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Ensemble
public import OAI.NumberTheory.Langlands.LatticeModifications.ScaleAudit

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Wall.WT.Ensemble
/-!
# Invoices for arbitrary combined measurements

For any recipe for the sum (as in Subpacket), get invoices, and
they even carry over to invoices of any shipment (e.g. when giving
a measurement identity across an exchange).
-/

open Lab Film AG Space _root_.Filter Ordnance ChartBook Lamp Mint

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
  {σ τ : Type} [Finite σ] [Finite τ]
  [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  [ReelBase R] [ReelLegend R]
  [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
  {d : Dial S σ} {i : R.I} {a j : ℕ} {ι : Type}
  {q : Years S a A.floor} {v : (daily A d i q).cells}
  {P : A.D.Batch}
  {e : ι → (S.profile i).Aux → ℕ} {x : ι → Input S i a} {t : Finset ι}

variable (A d j e x t) in
private def due (P : A.D.Batch) : (P.I → ℂ) →ₗ[ℂ] (A.alcove d).Prices where
  toFun w := amount A d j e x t (P.stepLinear w)
  map_add' _ _ := by simp [amount,Finset.sum_add_distrib]
  map_smul' _ _ := by simp [amount,Finset.smul_sum]

variable (ok : ∀ b, Compact A d i j b)


include ok
lemma amount_mem (w) : amount A d j e x t w ∈ (A.alcove d).purse :=
  Submodule.sum_mem _ fun _ _ => (ok _).purse_inject _ _

variable {α} {r : (daily A d i q).Recipe j α v}
  (h : Paid r (amount A d j e x t))

include h

private lemma record_due {k w} (m : r.offer.Menu P k w) :
    ∀ᶠ Z : A.Rig in atTop, ∀ c,
      ∀ {z : (A.alcove d).shelf.Active Z} (l : r.offer.House P k w _ z),
        record z (due A d j e x t P c) = Offer.ticketPrice l c := by
  apply extend_high
  · intro c
    filter_upwards [h.reads m c (recorded (amount_mem ok _))] with Z g z l
    exact funext fun M => (g l M).trans (Offer.tickets_apply ..).symm
  intro Z _ _ eq _ _ l
  simp only [map_sum,map_smul,eq _ l]

/-- Every such recipe bills the sum of measurements by an invoice.
The allowance (for order j) depends only on the recipe billing
setup, not the menu or any refinement. -/
theorem Paid.audit (g : (A.alcove d).Scaffold) :
    ∃ u : Allowance j, ∀ {P k w}, r.offer.Menu P k w →
      ∀ᶠ Z : A.Rig in atTop, ∀ {z : (A.alcove d).shelf.Active Z}
        (l : r.offer.House P k w _ z),
        Invoice P k u z 1 (fun c => amount A d j e x t (P.step c)) (fun n => (l n).load) := by
  obtain ⟨tag,b,K,jt,hb,hK,rate⟩ := h.rate
  obtain ⟨s,f,js,cheap⟩ := r.issued 1 (orthant_pos.mpr fun _ => zero_lt_one)
  let u : Allowance j :=
    { tag := ⟨j, max tag.c s.c, max tag.dep s.dep⟩
      r := min b f
      K := K
      order := rfl
      pos := lt_min hb cheap.pos
      nonneg := hK }
  refine ⟨u,?_⟩
  intro P k w m
  filter_upwards [record_due ok h m,
    roll_ripe g (due A d j e x t P) (fun _ => amount_mem ok _),
    rate m] with Z eq hr bd z l
  refine ⟨orthant_nn.mpr fun _ => zero_le_one,?_,fun c => hr c z,fun c => eq c l,?_⟩
  · intro n
    have k := cheap.pass_old (l n).leg.pass
    have eq : rx (Chord.refl A σ).width 1 = 1 := Counter.Map.wd_id (P := r.offer.q) _
    simp [eq] at k
    exact k.moreCost js (le_max_right ..) (le_max_right ..) u.pos (min_le_right ..)
  · intro M C cap c
    change ‖record z (due A d j e x t P c) M‖ ≤ _
    rw [eq c l]
    change ‖Offer.tickets l c M‖ ≤ _
    rw [Offer.tickets_apply]
    exact bd l M C (fun _ h => cap _ (h.moreCost jt (le_max_left ..)
      (le_max_left ..) u.pos (min_le_left ..))) c


omit ok h
variable [ChowPointAPI R.k] [ProperCancel (Space R.k)]
  {b : B.ChartBook τ}
  {f : Chord A σ B τ} {p : Freight (A.alcove d) b f}

/-- The amount after shipping (sum of individual shipped measurements). -/
def amountSent (p : Freight (A.alcove d) b f) (j : ℕ) (e : ι → (S.profile i).Aux → ℕ)
    (x : ι → Input S i a) (t : Finset ι) (w : A.D.plaques.simple) : b.Prices :=
  ∑ i' ∈ t, shipped p i j (e i') (MarkCH.inject A.D.stepRep (x i') w)

variable (ch : ∀ e, Channel p i j e)
include ch

lemma carries (w) :
    p.Carries (amount A d j e x t w) (amountSent p j e x t w) := by
  classical
  unfold amount amountSent
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Freight.carries_zero
  | @insert i' t k ih =>
    rw [Finset.sum_insert k,Finset.sum_insert k]
    have h := ch (e i')
    exact (h.compact.shipped h.sa h.pg _).add ih

variable (P e x t)

/-- Invoices ship for this sum too, retaining allowance and charging
even in the earlier width variables. -/
theorem reaudit :
    ∀ᶠ z : A.Rig × B.Rig in atTop ×ˢ atTop,
      ∀ {x' : (A.alcove d).shelf.Active z.1} {y : b.shelf.Active z.2}
        (w : Freighter f x' y), p.ships w →
        ∀ {k j'} {l : Allowance j'} {m s},
          Invoice P k l x' m (fun c => amount A d j e x t (P.step c)) s →
          Invoice P k l y (rx f.width m) (fun c => amountSent p j e x t (P.step c))
            (w.hom.script ∘ s) := by
  let more : (P.I → ℂ) →ₗ[ℂ] b.Prices :=
    { toFun := fun c => amountSent p j e x t (P.stepLinear c)
      map_add' := by intros; simp [amountSent,Finset.sum_add_distrib]
      map_smul' := by intros; simp [amountSent,Finset.smul_sum] }
  have h := ch 0
  filter_upwards [tendsto_snd.eventually (roll_ripe h.sb more fun _ =>
    Submodule.sum_mem _ fun _ _ => (ch _).sent _),
    roll_more h.sa h.pg (due A d j e x t P) more
      (fun _ => amount_mem (fun _ => (ch _).compact) _) (fun _ => carries ch _)]
    with z ripe eq x' y w g _ _ _ _ _ inv
  exact inv.onward w (fun c => ripe c y) (fun c => eq c w g)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Ensemble
