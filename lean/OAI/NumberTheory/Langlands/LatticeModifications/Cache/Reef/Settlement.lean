module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare.BareDock
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Camp
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.SampleBase
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Digest
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.Float
import OAI.NumberTheory.Langlands.LatticeModifications.AssemblyTower
import OAI.NumberTheory.Langlands.CatClimb
import OAI.NumberTheory.Langlands.ULPlan.Complete

/-!
# Settlement at sampled crossings

For any joint Swell at matched widths, contact fees give receipt
credit, and applying the receipt lemma settles the entire assembly
across rows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
open Supply PIT Emission Cuisine Stereo DG _root_.CategoryTheory Seawall Filter Topology

set_option autoImplicit false

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {t : Twin} {m : S.Records}
variable {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
variable {M : Type} [GeneralizedBooleanAlgebra M]
variable (π : (W.bind Z).Reindex U) (h : Perch x U t.fx t.fy m)
  (p : x.Buttons) (s : ℕ → ℕ) (σ : Tide.Strait t)
  (r : Recipe U (x.lamp m) M)
  (rs : ∀ i, Recipe (Z i) (Tide.rowLamp π x m i) M)
  (Ω : M)

open Stand

variable {π h p s σ r rs Ω}
variable {a : Batch (x.machine m).N} {ℓ : Qty} {ℓs : L → Qty}
variable {y : I → Qty} {n : I → Marker} {c : ℝ}

private theorem ci (j : h.Listed p s σ r) : U.CI := by
  obtain ⟨_,g,-⟩ := j.age
  obtain ⟨_,hw⟩ := g.decks.nonempty
  exact (g.decks.valid.tempo _ hw).ci

theorem complete (j : h.Listed p s σ r) :
    LengthComplete (coeff x U m).C := by
  have := ci j
  exact inferInstanceAs (LengthComplete (Heart.plan U (pigment x m)).cat)

private theorem credit (j : h.Listed p s σ r) {f}
    (good : r.Good (m.station U t.face) σ.Wide f)
    (w : σ.Wide ℓ)
    (sw : Swell (x.machine m) (m.station U t.face) ℓ a y n c) :
    Credit (coeff x U m) Ω (due x U m r Ω ℓ a) (r.k ℓ a)
      (fun z => c * f ℓ z) := by
  have := ci j
  have := complete j
  have rev := good.earns w sw
  exact ⟨complete j, rev, collect_spec ((rev.captures Ω).exists_assembly
    (U.ranked_climb _) (fun _ => trivial))⟩

theorem due_asm (j : h.Listed p s σ r)
    (w : σ.Wide ℓ)
    (sw : Swell (x.machine m) (m.station U t.face) ℓ a y n c) :
    (due x U m r Ω ℓ a).Assembled Ω := by
  obtain ⟨_,good,-⟩ := j.live
  exact ⟨_,_,(credit j good w sw).asm⟩

private theorem salable [Bare.Hand] (j : h.Listed p s σ r)
    (sw : Swell (x.machine m) (m.station U t.face) ℓ a y n c) :
    Salable x U m a := by
  obtain ⟨_,_,_,g⟩ := j.age
  exact Bare.Hand.bounded g.dock (sw.swarm g.dock.aboard.pad)

variable (q : Tracer x π m)
variable (d : Ink x π m)

def Tints : Prop :=
  ∀ X (k : (Heart.plan U (pigment x m)).ok X),
  ∀ S Ss, Tide.Settles (pigment x m) π X S Ss →
    q.E.atSub (q.clasp X k).iso S =
      (Heart.plan W (fun i => coeff (yr x π i) (Z i) (mr π m i))).sub
        (q.clasp X k).obj Ss

/-- At a matched Swell, receipt comparison with the annual anchor. -/
theorem Border.paid [Bare.Hand]
    (b : Border π h p s σ r rs Ω)
    (tint : Tints q)
    (sw : Swell (x.machine m) (m.station U t.face) ℓ a y n c)
    (step : Step W σ ℓ ℓs)
    (app : ∀ᶠ i in W.f, Approaches (Z i) t.face (fun j => y (π.piece i j)) (ℓs i)) :
    PaidUp Ω r ℓ a q d rs ℓs := by
  obtain ⟨f,fs,good,good',fee⟩ := b.fee
  obtain ⟨cs,lim,swell⟩ := Tide.sampleSwell π sw
  have := b.ci
  have k := salable b.listed sw
  refine ⟨k, Credit.buoyed
    (G := coeff x U m)
    (H := fun i => coeff (yr x π i) (Z i) (mr π m i))
    (E := q.E) (r := due x U m r Ω ℓ a)
    (rs := fun i => due (yr x π i) (Z i) (mr π m i) (rs i) Ω (ℓs i) (a.retake (π.piece i)))
    (ks := fun i => (rs i).k (ℓs i) (a.retake (π.piece i)))
    (ν := fun i z => cs i * fs i (ℓs i) z)
    (q.clasp _ k) ?wet
    (credit b.listed good step.1 sw) (lim.mul (fee _ _ step))
    q.scales (fun z => tint _ k _ _ (b.cross step sw app z)) d⟩
  filter_upwards [b.rows,good',step.2.1,app,swell] with i j gi wi ai si
  exact credit j gi wi (si wi.1 ai)

omit [Serre.Available] in
private theorem warmer {F : Face} {bay : Tide.Bay F} {x z : Qty} {xs : L → Qty}
    (h : Open bay (x + z)) (a : Approaches W F xs x) :
    ∀ᶠ i in W.f, Open bay (xs i + z) := by
  filter_upwards [a.current,a.le] with i si le
  obtain ⟨⟨⟨s,n,p⟩,e⟩,b⟩ := h
  have l : x + z ≤ xs i + z := add_le_add_left le z
  refine ⟨⟨⟨?_,n.trans l,?_⟩,e.trans_le (Rat.cast_le.mpr (l _))⟩,
    fun c hc => (b c hc).trans_le (l _)⟩
  · intro c hc
    simpa [a.supports c hc,si c hc] using s c hc
  · intro r hr
    obtain ⟨j,hj⟩ := p r hr
    exact ⟨j,hj.trans_le (l _)⟩

omit [GeneralizedBooleanAlgebra M] in
theorem shell_steady (l : Aglet I) (v : Nut π h) (u : h.tX.Packet)
    (hot : (h.cart σ r Ω l).HotX (nut v) u) :
    ∀ᶠ i in W.f, ∀ a e, (carts π h σ rs Ω l i).HotX (nuts v i a) (retick u i e) := by
  have step : Approaches W t.fx v.width v.grain.width :=
    Tide.sampleApproaches π v.grown.width
      (v.eligible.mono fun _ g => g.width)
  exact (warmer hot step).mono fun _ hi _ _ => hi

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
