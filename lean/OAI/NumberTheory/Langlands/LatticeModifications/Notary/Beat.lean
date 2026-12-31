module

public import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Stamper
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting
public import OAI.NumberTheory.Langlands.LatticeModifications.Broadcast
public import OAI.NumberTheory.Langlands.LatticeModifications.Morn
public import OAI.NumberTheory.Langlands.WireSys.Attained

/-!
# Pair criterion on missions

Two runs over the same year system are redeemable peers under
the following conditions:
* Both actual sites have eligibility and first light.
* They are screening the **same** broadcasts at seats matching
  the respective book centers.
* The mask and the yaw are common; a common color attains
  the book speed at each.
* There are shared winners of ordinary prizes (a demand made
  for all speeds set year by year).

Everything here is at the era filter in question (also usable
e.g. at epochs of a larger era). This file sets up the target predicate.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Notary

open _root_.Filter Supply _root_.Topology Terrain

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} {I : Type} {T : I → WireSys B.N}
  [GenericKit.{0}] [VelocityKit.{0}]

namespace Claim

variable (p : Claim S T) (D : Daylight S) (U : UFrame I)
  (z : I → Badge → ℕ) (A : Badges)
  (b : Col) (f : Face) {t : Tuner}
  (φ : ∀ i, Broadcast S B (T i) f t)

structure Glow : Prop where
  works : p.run.Works U
  year : Flight U A Badge.chip (fun i => (lens (z i)).micro)
  dawn : ∃ a, D.Morn (p.run.during U) p.run.site p.limit
    (p.run.zoom z) A p.fleck a ∧ p.u ∈ Set.Ioo 0 a
  fits : Terrain.Fits A.face p.limit

structure Vibrates : Prop where
  shaft : insert b A.face ⊆ f
  slot : b.1 = p.j
  hub : p.fleck.blot.Hub b p.limit
  climate : Climate (p.run.during U) (insert b A.face) p.run.site p.limit
  beat : ∃ (δ : p.run.Log → Offset S.n F) (h : p.j ∈ f.slots) (w : ℝ),
    Tendsto δ (p.run.during U).f (𝓝 1) ∧
    ∀ᶠ i in U.f, ∃ c : (p.run i).Seat f, (φ i).Screen (p.run i) c w ∧
      ∀ᶠ j in (p.run i).U.f, p.fleck.AtBeat ⟨i,j⟩ (δ ⟨i,j⟩) (c j ⟨p.j,h⟩)

def Shares (q : Claim S T) : Prop :=
  ∀ (C : Badges) w, C.slots = {b.1} → (∀ c ∈ C, c.exp < 1) →
    On U (insert b A.face) C w →
      ∃ x, p.run.Wins U p.limit w C x ∧ q.run.Wins U q.limit w C x

end Claim

variable (D : Daylight S) (U : UFrame I)
  (z : I → Badge → ℕ) (A : Badges)
  (b : Col) (f : Face) {t : Tuner}
  (φ : ∀ i, Broadcast S B (T i) f t)
  (p q : Claim S T)

structure Double : Prop where
  fst : p.Glow D U z A
  snd : q.Glow D U z A
  first : p.Vibrates U A b f φ
  second : q.Vibrates U A b f φ
  mask : p.fleck.blot.mask = q.fleck.blot.mask
  yaw : p.u = q.u
  shares : p.Shares U A b q


variable {D U z A b f φ p q}

lemma Double.symm (h : Double D U z A b f φ p q) : Double D U z A b f φ q p where
  fst := h.snd
  snd := h.fst
  first := h.second
  second := h.first
  mask := h.mask.symm
  yaw := h.yaw.symm
  shares C w s m a := (h.shares C w s m a).imp fun _ => And.symm

omit [VelocityKit] in
lemma Claim.Glow.nonempty (h : p.Glow D U z A) : A.Nonempty :=
  let ⟨_,m,_⟩ := h.dawn; m.nonempty

omit [VelocityKit] in
lemma Claim.Glow.ci (h : p.Glow D U z A) : U.CI :=
  ⟨_, h.year.serial h.nonempty⟩

omit [VelocityKit] in
lemma Claim.Glow.live (h : p.Glow D U z A) : p.run.Live U p.limit z A :=
  let ⟨_,m,_⟩ := h.dawn
  ⟨h.works, m.valid⟩

variable (D) [Serre.Available.{0}]

/-- Campaign target for eligible outposts. -/
structure Treaty (good : ∀ o : Outpost B, S.Scope o.p → Prop) : Prop where
  settles {I : Type} {U : UFrame I} {o : Outpost B} {l : S.Scope o.p}
    {y} {T : I → Terrain l y} {v} {z} {A : Badges} {j}
    {f : Fleck (fun i => (T i).venue) j} {a} :
    good o l → Terrain.Fits A.face v → D.Morn U T v z A f a →
    ∃ hc : (cap o T v z A).Valid U, (lease o T v z A f).Settled hc a
  leads {I : Type} {U : UFrame I} {T : I → WireSys B.N}
    [∀i, (T i).Attained] [∀i, (T i).Independent]
    {z} {A} {b} {f : Face} {t : Tuner} {φ : ∀ i, Broadcast S B (T i) f t}
    {p q : Claim S T} :
    good p.o p.l → good q.o q.l → Double D U z A b f φ p q → p.Leads U z A q


variable {D}
  {good : ∀ o : Outpost B, S.Scope o.p → Prop}

lemma Treaty.valid (t : Treaty D good) (gp : good p.o p.l)
    (h : p.Glow D U z A) :
    p.Valid U z A := by
  let : (p.run.during U).CI :=
    letI := h.ci
    (p.run.down U).ci
  obtain ⟨a,m,k⟩ := h.dawn
  obtain ⟨_,s⟩ := t.settles gp h.fits m
  exact ⟨h.live, s.redeemable k⟩

variable [∀ i, (T i).Attained] [∀ i, (T i).Independent]

lemma Treaty.peer (t : Treaty D good) (gp : good p.o p.l) (gq : good q.o q.l)
    (h : Double D U z A b f φ p q) :
    p.Peer U z A q :=
  ⟨t.valid gp h.fst, t.valid gq h.snd, t.leads gp gq h, t.leads gq gp h.symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Notary
