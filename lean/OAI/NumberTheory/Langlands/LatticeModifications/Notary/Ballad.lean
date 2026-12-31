module

public import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Beat

/-!
# A single claimant's ballad

Self request: same claim on both sides, same site, same calendar.
Requires a beacon on prescribed mask. Importantly, a hub must match
the speed **on legs only**, and only **up to a positive factor**.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Notary
open _root_.Filter Supply _root_.Topology Terrain

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
  {I : Type} {T : I → WireSys B.N} [GenericKit.{0}] [VelocityKit.{0}]

namespace Claim

variable (p : Claim S T) (U : UFrame I)
  (A : Badges) (b : Col) (f : Face) {t : Tuner} (φ : ∀ i, Broadcast S B (T i) f t)

structure Soloist (factor : ℝ) : Prop where
  shaft : insert b A.face ⊆ f
  slot : b.1 = p.j
  hub (a) : S.clock.speed (p.limit.colors b) (.inl a) = factor * p.fleck.blot.w (.inl a)
  climate : Climate (p.run.during U) (insert b A.face) p.run.site p.limit
  beat : ∃ (δ : p.run.Log → Offset S.n F) (h : p.j ∈ f.slots) (w : ℝ),
    Tendsto δ (p.run.during U).f (𝓝 1) ∧
    ∀ᶠ i in U.f, ∃ c : (p.run i).Seat f, (φ i).Screen (p.run i) c w ∧
      ∀ᶠ j in (p.run i).U.f, p.fleck.AtBeat ⟨i,j⟩ (δ ⟨i,j⟩) (c j ⟨p.j,h⟩)

end Claim


def Cantabile (D : Daylight S) (good : ∀ o : Outpost B, S.Scope o.p → Prop) (factor : ℝ) :
    Prop :=
  ∀ {I : Type} {U : UFrame I} {T : I → WireSys B.N}
    [∀ i, (T i).Attained] [∀ i, (T i).Independent]
    {z} {A} {b} {f : Face} {t : Tuner} {φ : ∀ i, Broadcast S B (T i) f t}
    {p : Claim S T},
    good p.o p.l → p.Glow D U z A → p.Soloist U A b f φ factor →
      p.Shares U A b p → p.Leads U z A p


/-! Variant: a linked pair. This time require a tie of panelwise
ratios of claim speed over column speed. Thus for common auxiliary speeds,
the auxiliary colors of the hub ought to be the same. -/

variable (D : Daylight S) (U : UFrame I)
  (z : I → Badge → ℕ) (A : Badges)
  (b : Col) (f : Face) {t : Tuner}
  (φ : ∀ i, Broadcast S B (T i) f t)
  (factor : ℝ) (p q : Claim S T)


structure Duet : Prop where
  fst : p.Glow D U z A
  snd : q.Glow D U z A
  first : p.Soloist U A b f φ factor
  second : q.Soloist U A b f φ factor
  spans (i) :
    p.fleck.blot.w i / S.clock.speed (p.limit.colors b) i =
    q.fleck.blot.w i / S.clock.speed (q.limit.colors b) i
  mask : p.fleck.blot.mask = q.fleck.blot.mask
  yaw : p.u = q.u
  shares : p.Shares U A b q


def DuetLaw (D : Daylight S) (good : ∀ o : Outpost B, S.Scope o.p → Prop) (factor : ℝ) :
    Prop :=
  ∀ {I : Type} {U : UFrame I} {T : I → WireSys B.N}
    [∀ i, (T i).Attained] [∀ i, (T i).Independent]
    {z} {A} {b} {f : Face} {t : Tuner} {φ : ∀ i, Broadcast S B (T i) f t}
    {p q : Claim S T},
    good p.o p.l → good q.o q.l →
    Duet D U z A b f φ factor p q → p.Leads U z A q


variable {D U z A b f φ factor p q}
  {good : ∀ o : Outpost B, S.Scope o.p → Prop}

lemma Duet.symm (h : Duet D U z A b f φ factor p q) :
    Duet D U z A b f φ factor q p where
  fst := h.snd
  snd := h.fst
  first := h.second
  second := h.first
  spans i := (h.spans i).symm
  mask := h.mask.symm
  yaw := h.yaw.symm
  shares C w s m a := (h.shares C w s m a).imp fun _ => And.symm

lemma DuetLaw.cantabile (h : DuetLaw D good factor) : Cantabile D good factor := by
  intro I U T _ _ z A b f t φ p hp glow solo shares
  exact h (b := b) (φ := φ) hp hp ⟨glow, glow, solo, solo, fun _ => rfl, rfl, rfl, shares⟩

lemma DuetLaw.peer [∀ i, (T i).Attained] [∀ i, (T i).Independent] [Serre.Available.{0}]
    (h : DuetLaw D good factor) (t : Treaty D good) (gp : good p.o p.l) (gq : good q.o q.l)
    (duet : Duet D U z A b f φ factor p q) :
    p.Peer U z A q :=
  ⟨t.valid gp duet.fst, t.valid gq duet.snd, h gp gq duet, h gq gp duet.symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Notary
