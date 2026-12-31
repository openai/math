module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Serve
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Compare
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Table

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Ordnance.Dessert

open _root_.CategoryTheory AG Space Mint

variable {R : Roster} {S T : Shape R}

open WT Lamp Canal Setting

variable {A : Ordnance S} {B : Ordnance T}
  {σ τ : Type} [Finite σ] [Finite τ] {E : A.Edition τ}
  [ReelBase R]
  [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  {i : R.I} {j a : ℕ}
  {Y : A.Rig}

/-- WK representative for the recipe, meeting exactly the witness hypotheses
in Voucher. -/
def Witness {q : Years S a A.floor} {d : Dial S σ} {α}
    {x : (daily A d i q).cells} (r : (daily A d i q).Recipe j α x) k :=
  r.frame.Matches r.script j k ∧ EO.part j (EO.charge k) = EO.part j α

variable (s : Serving E i j Y)

section Left
variable {l : Years T a B.floor} {d : Dial T σ}
    {x : (daily (mate A B) d i l).cells} {α}
    (r : (daily (mate A B) d i l).Recipe j α x) (k : (l.2.1.node i Unit).K)
    {P : A.D.Batch} {K : Finset ℤ} (t : ℤ) (n : P.I × K)
    {m u : ℕ} {M : Model (.plain S m) A.T} {U : Space R.k} {src : U ⟶ M.space}
    (lens : Arch M (.plain T u) B.T src) (dot : Bows S T) (c : Current S T)
    (f : Chord (mate A B) σ A τ)

/-- Left pullback through Journey (exchange):

* actual WK from the visit on the left rig by the actual portico;
* script obtained from that very term by the actual leg.
-/
def Left : Prop := ∀ ⦃Z : (mate A B).Rig⦄,
  (∀ {w : r.place.Arrow Z.cell},
    Turns (r.scan (n.2.val+t) (P.plaque n.1)) w →
    ∀ {V} {v : V ⟶ Y.M.space} {Q : Portico Y.M Z.M v} {b},
      Helm lens Q b dot Y.r.scan Z.r.scan →
      Carries Q.spMap ((r.visit w).gaze.kPull k)
        ((s.win.view.fromRestrict (Y.M.gate v)).kPull (s.win.gaze.kPull s.x.k))) ∧
  (∀ {z : ((mate A B).alcove d).shelf.Active Z} {y : E.chart.shelf.Active Y}
    (l : r.offer.House P K t _ z)
    {w : Sail f z y}, Meridian c w →
      w.hom.script (l n).load = s.x.script)
end Left

section Right
variable {l : Years S a A.floor} {d : Dial S σ}
    {x : (daily A d i l).cells} {α}
    (r : (daily A d i l).Recipe j α x) (k : (l.2.1.node i Unit).K)
    {P : A.D.Batch} {K : Finset ℤ} (t : ℤ) (n : P.I × K)
    (g : (σ → ℚ) →ₗ[ℚ] (τ → ℚ))

def Right : Prop := ∀ ⦃Z : A.Rig⦄ (b : Z.Arrow Y),
  (∀ {w : r.place.Arrow Z.cell},
    Turns (r.scan (n.2.val+t) (P.plaque n.1)) w →
    Carries b.cell.special.gdMap ((r.visit w).gaze.kPull k) (s.win.gaze.kPull s.y.k)) ∧
  (∀ {z : (A.alcove d).shelf.Active Z} {y : E.chart.shelf.Active Y}
    (l : r.offer.House P K t _ z)
    {rel} {w : ((A.alcove d).quote Z z).Leg (E.chart.quote Y y) rel g},
      w.map.fee = b.transplant.fee →
      w.hom.script (l n).load = s.y.script)
end Right


end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert
