module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Veil
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty.Glow
import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial.Ascend
import OAI.NumberTheory.Langlands.LatticeModifications.FilmCollect

/-! # Grip on a chest receipt -/

@[expose] public section

noncomputable section
open Set Filter Topology

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

open PIT LongBridge
open scoped Ac
variable {I : Type} [Serre.Available.{0}] {B : Machine I} {p : Lamps B}
  {U : UFrame I} {d : WheelDial U p} {A : Type} [GeneralizedBooleanAlgebra A]
  {a : Batch B.N} {x y : Chest A d a} {Ω : A} {j : ℚ}

structure Ticket (x : Chest A d a) (y : Chest A d a) (f : Tape B a a) : Prop where
  live : y.Live
  id : wireMap U p f = aid _
  earn : y.Earns x f

abbrev segment (x y : Chest A d a) (f : Tape B a a) (Ω : A) (j : ℚ) (c : A) :=
  (y.map x f ≫ₐ x.beta Ω j c).range

variable {S : Type*}

structure Grip (x : Chest A d a) (j : ℚ) (μ) (c : Pane.Law)
    (D : Duty S A (BL (d.roll x.prism.X))) : Prop where
  live : x.Live
  pos : 0 < (j : ℝ)
  ok : c.ok j
  law : D.Law
  bare : D.Royal 0 x.prism.M x.prism.film.L μ c

variable {μ : A → ℝ} {c : Pane.Law} {D : Duty S A (BL (d.roll x.prism.X))}
  (h : Grip x j μ c D) {f : Tape B a a} (t : Ticket x y f)
  {G : Sb (x.delta Ω j)} {g : S → ℝ}
include h t

lemma Grip.transfer (w : x.Receipt Ω j) (hp : D.pay g ≤ y.captured x) (m)
    (paid : segment x y f Ω j m ≤ G) :
    Duty.splash (M := x.prism.M) (x.legD Ω j m) (D.pay g) ≤ veil w G :=
  le_trans ((x.legD Ω j m).push_mono (Sash.cut_mono _ hp))
    ((veil_captured w G h.live t.live t.id t.earn m).mpr paid)

variable [U.CI]

omit t in
private lemma Grip.assembly (Ω) :
    ∃ ν, Assembly Ω (x.prism.film.cut j d.W) ν (x.legD Ω j) := by
  let : (wheel U p).U.CI := ‹U.CI›
  exact ⟨_,collectsFilms (d.climb h.live.flat.valid) x.prism.film _ _ h.bare.view Ω _ h.ok d.W⟩

theorem Grip.generate (path : D.Glow Ω j μ c g) (hp : D.pay g ≤ y.captured x)
    (diag : (x.beta Ω j Ω).range ≤ G)
    (paid : ∀ m ≤ Ω, segment x y f Ω j m ≤ G) : G = ⊤ := by
  obtain ⟨w⟩ := h.live.receipt Ω j
  obtain ⟨_,asm⟩ := h.assembly Ω
  exact (veil_top w G).mp (h.bare.generate h.law h.ok h.live.flat.valid.pos.le asm h.pos path
    ((veil_leg w G Ω).mpr diag) (fun m hm ↦ h.transfer t w hp m (paid m hm)))

theorem Grip.exchange (eg : D.Eligible g μ c) (ng : 0 ≤ g)
    (hp : D.pay g ≤ y.captured x) {Z}
    (paid : ∀ m ≤ Z, segment x y f Ω j m ≤ G)
    {y' : Chest A d a} {f'} (t' : Ticket x y' f')
    {g'} (hg' : Flat g') (ng' : 0 ≤ g') (he : y'.captured x = D.pay g')
    (funds : Funds D g g' j Z) :
    segment x y' f' Ω j Z ≤ G := by
  obtain ⟨w⟩ := h.live.receipt Ω j
  obtain ⟨_,asm⟩ := h.assembly Ω
  apply (veil_captured w G h.live t'.live t'.id t'.earn Z).mp
  rw [he]
  exact h.bare.spray h.law h.ok h.live.flat.valid.pos.le asm.toContrib h.pos eg ng hg' ng' funds
    (fun m hm ↦ h.transfer t w hp m (paid m hm))

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
