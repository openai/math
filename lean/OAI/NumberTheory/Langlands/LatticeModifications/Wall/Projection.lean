module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Harbor
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Playbill
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.QuayGood

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Lab Film _root_.Filter _root_.Topology Euler Wall Wall.Ordnance
open scoped CoeffNorm

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]
    {b : A.ChartBook σ} {d : B.ChartBook τ}
    {f : Chord A σ B τ}
    {X : A.Rig} {Y : B.Rig}
    {x : b.shelf.Active X} {y : d.shelf.Active Y}

namespace Wall.Ordnance.ChartBook

def ScreensAs (u : b.Prices) (x : b.shelf.Active X) (r : Meter (b.q X) → ℂ) :=
  r ∈ boxOffice (b.q X) ∧
    ∀ {F : Matinee b} (v : F.Valid), v.redeem u = v.kiosk x r

/-- The bought prices of two screenings: represented by
one pair of measurements, discrepancy in loss, simultaneously
for all matinees. -/
def Montage (b : A.ChartBook σ) (I : Interval) (u z : b.Prices) :=
  ∀ᶠ X : A.Rig in atTop, ∀ x : b.shelf.Active X,
    ∃ r t, ScreensAs u x r ∧ ScreensAs z x t ∧
      r - I.ratio • t ∈ I.loss (b.q X)

lemma Close.montage (sb : b.Scaffold) {I u z} (h : b.Close I u z)
    (hu : u ∈ b.purse) (hz : z ∈ b.purse) : b.Montage I u z := by
  induction u using Germ.inductionOn with | _ s =>
  induction z using Germ.inductionOn with | _ t =>
  filter_upwards [redemption sb s hu,redemption sb t hz,h.rig,
    hu.1 s rfl,hz.1 t rfl] with X g k e i l x
    using ⟨_,_,⟨i x,g x⟩,⟨l x,k x⟩,e x⟩

end Wall.Ordnance.ChartBook

end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Lab Film _root_.Filter _root_.Topology Euler Wall Wall.Ordnance
open scoped CoeffNorm
namespace Wall.WT

open AG _root_.Filter Lab Setting Lamp Mint Ordnance

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ ρ : Type} [Finite σ] [Finite τ] [Finite ρ]
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [ReelBase R] [ReelLegend R]
    {a b : ℕ} {d : Dial S σ} {d' : Dial T τ}
    {i : R.I}
    {E : B.Edition ρ}
    {f : Chord (A.usingLabels B.D) σ B ρ} {g : (τ → ℚ) →ₗ[ℚ] (ρ → ℚ)}
    {p : Freight ((A.usingLabels B.D).alcove d) E.chart f}
    {j : ℕ} {e : (S.profile i).Aux → ℕ} {e' : (T.profile i).Aux → ℕ}
    {I : Interval} {r : ℕ → ℕ} {L : ∀ {a}, Input S i a → Input T i (r a)}

open AG.Space
variable [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
    [PlateauAPI R]


namespace Accord
variable {M : MarkCH B.D.stepRep (S.profile i).word →ₗ[ℂ] MarkCH B.D.stepRep (T.profile i).word}
    (h : Accord A B d' i g p I j e e' M)

def imported := h.w.enlarge h.b0.body h.hd' ∘ₗ measure B d' i j e'

variable [ChowPointAPI R.k] [ProperCancel (Space R.k)]

theorem montage (armed : B.Armed) (z) :
    E.chart.Montage I (WT.shipped p i j e z) (h.imported (M z)) :=
  (h.paid z).montage h.gc
    ((h.shipped z).purse h.freight h.ga (h.left.purse z))
    ((h.w.carries h.b0.body h.hd' h.gb (h.right.stable (M z))).purse
      (h.w.widen_good armed h.b0.body (chamber_valid h.b0.body h.hd'))
      h.gb (h.right.purse (M z)))

variable {G : ℕ → Matinee E.chart} (w : ∀ n, (G n).Valid) {k : ℝ}

include h
theorem pan_left {F : Matinee ((A.usingLabels B.D).alcove d)}
    (v : F.Valid) (pan : Matinee.Pan f.call f.width k F G) (z) :
    Tendsto (fun n => watch (.ofRat f.width) ((w n).redeem (WT.shipped p i j e z)))
      UFrame.omega.f (𝓝 ((k : ℂ) • v.redeem (measure (A.usingLabels B.D) d i j e z))) :=
  pan.redeem v w h.ga h.gc h.freight (h.left.purse z) (h.shipped z)

theorem pan_right (armed : B.Armed) {F : Matinee (B.alcove d')}
    (v : F.Valid) (pan : Matinee.Pan Eq g k F G) (z) :
    Tendsto (fun n => watch (.ofRat g) ((w n).redeem (h.imported z)))
      UFrame.omega.f (𝓝 ((k : ℂ) • v.redeem (measure B d' i j e' z))) :=
  pan.redeem v w h.gb h.gc
    (h.w.widen_good armed h.b0.body (chamber_valid h.b0.body h.hd'))
    (h.right.purse z) (h.w.carries h.b0.body h.hd' h.gb (h.right.stable z))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Accord
