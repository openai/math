module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Loss
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Almanac

/-!
# Enlargement of price directions

When a joint high rig has more width directions than one chamber,
retaining its polarization prices, we always have a compatible
meter for that chamber. Thus its measurements can be taken whole.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG AG.Space Ordnance Plaques Filter

variable {R : Roster} {S : Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ] {d : Dial S σ} {i : R.I}
    {τ : Type} [Finite τ]
    {f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)}

namespace Ordnance.Edition.Into
variable [PlateauAPI R] {E : A.Edition τ} (b : A.Body) (hd : d.Valid)
    (w : (A.chamber d).Into E f)

def atLeg {Y} (g : E.chart.shelf.Active Y) :
    ((A.alcove d).quote Y (chamber_active b hd Y)).Leg (E.chart.quote Y g) Eq f :=
  w.leg b (chamber_valid b hd) _ _ (.refl _)

include b hd w

lemma atLeg_fee {Y} (g : E.chart.shelf.Active Y) :
    (w.atLeg b hd g).map.fee = LinearMap.id := by
  change (Rig.Arrow.refl Y).transplant.fee = _
  erw [Rig.Arrow.transplant_refl]
  rfl

/-- Same rig, meter restricting via the geometric change supplying
extra price directions. -/
def trim (s : E.chart.Spot) : (A.alcove d).Spot :=
  ⟨s.rig,chamber_active b hd _,(w.atLeg b hd s.active).meter s.meter⟩

lemma takes {Y} (g : E.chart.shelf.Active Y)
    {l : A.Leaf σ} (u : l.book.Unique)
    (j : l.Home (A.alcove d) (chamber_active b hd Y))
    (a : Dock l (.plain A f) E.chart g) :
    (w.atLeg b hd g).hom.script j.load = a.load := by
  have ef := u (Dock.booked True.intro j) (Dock.booked True.intro a)
  let k := (w.atLeg b hd g).after j.leg
  have eq : k.map = a.leg.map := by
    refine Counter.Map.ext (k.base.trans a.leg.base.symm) ?_
    change (w.atLeg b hd g).map.fee.comp j.leg.map.fee = _
    rw [atLeg_fee]
    exact ef
  have lq : k = a.leg := by
    generalize a.leg = m at eq ⊢
    generalize k = n at eq ⊢
    obtain ⟨_,_⟩ := m
    obtain ⟨_,_⟩ := n
    cases eq
    rfl
  exact ((w.atLeg b hd g).script_after j.leg _).symm.trans
    (congrArg (·.hom.script l.script) lq)

lemma trim_brings (s : E.chart.Spot) :
    Brings (.plain A f) (w.trim b hd s) s :=
  fun _ u j a => congrArg s.meter.eval (w.takes b hd _ u j a)

variable {ι : Type*} {l : Filter ι}

def trimTour (p : Tour l E.chart) : Tour l (A.alcove d) :=
  ⟨w.trim b hd ∘ p.spot,tendsto_comap_iff.mpr (by have h := ChartBook.high.comp p.high; exact h)⟩

lemma trimTour_to (p : Tour l E.chart) : (w.trimTour b hd p).To p (.plain A f) :=
  Eventually.of_forall fun _ => w.trim_brings b hd _

def enlarge : (A.alcove d).Prices →ₗ[ℂ] E.chart.Prices :=
  (w.trimTour b hd (.id _)).take

end Ordnance.Edition.Into

namespace WT
variable [ChowBM R.k] [Biv (Space R.k)] {a : ℕ}
    {p : Prescription A σ i} {j : ℕ} {e : (S.profile i).Aux → ℕ}
variable [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
    [ChowPointAPI R.k] [ProperCancel (Space R.k)]
    [PlateauAPI R] {P : Almanac R}

def addWidths (b : A.Body) {D : Dial S τ} (hd : d.Valid) (w : d.Includes D f) :
    (A.alcove d).Prices →ₗ[ℂ] (A.alcove D).Prices :=
  (chamber_into A w).enlarge b hd

theorem Almanac.Good.tally_dial (H : P.Good A) (b : A.Body) (a : A.Armed)
    {D : Dial S τ} (hd : d.Valid) (hD : D.Valid) (w : d.Includes D f)
    (i : R.I) (j : ℕ) (e) :
    addWidths b hd w ∘ₗ tally d (P.sign A d i j e) =
      tally D (P.sign A D i j e) := by
  apply MarkCH.inject_ext
  intro _ x z
  have r := H.room d hd i j e
  have t := H.room D hD i j e
  have s := scaffold b a hd
  have S := scaffold b a hD
  obtain ⟨u,hu,-⟩ := r.supply x
  obtain ⟨v,hv,-⟩ := t.supply x
  rw [LinearMap.comp_apply,r.tallies s x hu,t.tallies S x hv]
  have p := (H.dial d D hd hD f w i j e x hu hv).loss S s S
    (r.valid x _ hu) (t.valid x _ hv) (r.fine hu) (t.fine hv)
    ((chamber_into A w).trimTour_to b hd (.id (A.alcove D))) (Tour.to_self _) z
  rw [Tour.id_take, Tour.loss_bot _ _ (by simp), Submodule.mem_bot,
    Interval.ratio, one_smul, sub_eq_zero] at p
  exact p

end WT
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
