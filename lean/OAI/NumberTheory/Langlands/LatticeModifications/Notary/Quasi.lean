module

public import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Beat
public import OAI.NumberTheory.Langlands.LatticeModifications.Prism

/-!
# Sensor interface for the enlargement argument

We build a pilot mask even with a slightly relaxed hub hypothesis.
The actual beacon speed must match on all legs; on the auxiliaries it
is enough that the ratio (native time divided by beacon speed) match
across both players. This lets the same theorem cover the self-pair,
without requiring the native speed on an auxiliary to be achievable as
a beacon speed.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Notary

open _root_.Filter Supply _root_.Topology Terrain

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} {I : Type} {T : I → WireSys B.N}
  [GenericKit.{0}] [VelocityKit.{0}]

namespace Claim

variable (p : Claim S T) (U : UFrame I) (A : Badges)
  (b : Col) (f : Face) {t : Tuner}
  (φ : ∀ i, Broadcast S B (T i) f t)

structure Vibrato : Prop where
  shaft : insert b A.face ⊆ f
  slot : b.1 = p.j
  hub (i) : S.clock.speed (p.limit.colors b) (.inl i) = p.fleck.blot.w (.inl i)
  climate : Climate (p.run.during U) (insert b A.face) p.run.site p.limit
  beat : ∃ (δ : p.run.Log → Offset S.n F) (h : p.j ∈ f.slots) (w : ℝ),
    Tendsto δ (p.run.during U).f (𝓝 1) ∧
    ∀ᶠ i in U.f, ∃ c : (p.run i).Seat f, (φ i).Screen (p.run i) c w ∧
      ∀ᶠ j in (p.run i).U.f, p.fleck.AtBeat ⟨i,j⟩ (δ ⟨i,j⟩) (c j ⟨p.j,h⟩)

def span (b : Col) (i : S.clock.Panel) :=
  p.fleck.blot.w i / S.clock.speed (p.limit.colors b) i

variable {p U A b f φ}

lemma Vibrates.vibrato (h : p.Vibrates U A b f φ) :
    p.Vibrato U A b f φ :=
  ⟨h.shaft,h.slot,fun i => congrFun h.hub (.inl i),h.climate,h.beat⟩

lemma Vibrates.span (h : p.Vibrates U A b f φ) : p.span b = 1 := by
  funext i
  unfold Claim.span
  rw [← congrFun h.hub]
  exact div_self (inv_pos.mpr (Real.exp_pos _)).ne'

omit [VelocityKit] in
lemma Glow.zoom {D : Daylight S} {z z' : I → Badge → ℕ}
    (h : p.Glow D U z A) (e : Aligned A z z') :
    p.Glow D U z' A :=
  let ⟨_,d,k⟩ := h.dawn
  let e' : Aligned A (p.run.zoom z) (p.run.zoom z') := fun i => e i.1
  ⟨h.works,e.flight h.year,⟨_,e'.morn d,k⟩,h.fits⟩

end Claim

variable (D : Daylight S) (U : UFrame I)
  (z : I → Badge → ℕ) (A : Badges)
  (b : Col) (f : Face) {t : Tuner}
  (φ : ∀ i, Broadcast S B (T i) f t)
  (p q : Claim S T)

structure QuasiDouble : Prop where
  fst : p.Glow D U z A
  snd : q.Glow D U z A
  first : p.Vibrato U A b f φ
  second : q.Vibrato U A b f φ
  mask : p.fleck.blot.mask = q.fleck.blot.mask
  yaw : p.u = q.u
  span : p.span b = q.span b
  shares : p.Shares U A b q

variable {D U z A b f φ p q}

lemma Double.quasi (h : Double D U z A b f φ p q) :
    QuasiDouble D U z A b f φ p q :=
  ⟨h.fst,h.snd,h.first.vibrato,h.second.vibrato,h.mask,h.yaw,
    h.first.span.trans h.second.span.symm,h.shares⟩

lemma QuasiDouble.zoom {z'} (h : QuasiDouble D U z A b f φ p q) (e : Aligned A z z') :
    QuasiDouble D U z' A b f φ p q :=
  { h with fst := h.fst.zoom e, snd := h.snd.zoom e }

variable [Serre.Available.{0}]

def YellowLaw (D : Daylight S) (good : ∀ o : Outpost B, S.Scope o.p → Prop) : Prop :=
  ∀ {I : Type} {U : UFrame I} {T : I → WireSys B.N}
    {z} {A} {b} {f : Face} {t : Tuner} {φ : ∀ i, Broadcast S B (T i) f t}
    {p q : Claim S T},
    good p.o p.l → good q.o q.l →
    QuasiDouble D U z A b f φ p q → Normalized U z A → Claim.Yellow U z A p q

lemma YellowLaw.daisy {good : ∀ o : Outpost B, S.Scope o.p → Prop}
    (y : YellowLaw D good) (gp : good p.o p.l) (gq : good q.o q.l)
    (h : QuasiDouble D U z A b f φ p q)
    (win : ∀ z, QuasiDouble D U z A b f φ p q → Claim.Yellow U z A p q →
      Claim.Daisy U z A p q) :
    Claim.Daisy U z A p q := by
  obtain ⟨_,m,_⟩ := h.fst.dawn
  obtain ⟨_,e,k⟩ := normalize h.fst.year m.slots
  exact (win _ (h.zoom e) (y gp gq (h.zoom e) k)).zoom e.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Notary
