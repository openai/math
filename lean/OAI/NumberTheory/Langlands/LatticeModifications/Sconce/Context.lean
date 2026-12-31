module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.WageShelfLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Census
public import OAI.NumberTheory.Langlands.LatticeModifications.Rise.Guard

/-!
# Unary pressure notation

A near-fixed configuration for the shelf law. One slot in the hall,
with the pressure station and the choice of arithmetic voices.
The geometric era if present gives a day.
This file is notation/bundling, always in the width-one case.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sconce

open CategoryTheory.Langlands

open scoped Ac

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}

structure Fixture (f : Fleet R p) where
  I : Type
  U : UFrame I
  [ci : U.CI]
  C : I → Ac.{0}
  [abel : ∀ i, Abel (C i)]
  [depth : ∀ i, TauDepth (C i)]
  [measured : ∀ i, Measured (C i)]
  [length : ∀ i, LengthComplete (C i)]
  [core : ∀ i, LocalCore (C i)]
  [semi : ∀ i, SemTensor (C i)]
  [tail : ∀ i, TailTensor (C i)]
  [star : ∀ i, StarTensor (C i)]
  [window : ∀ i, WindowTensor (C i)]
  V : ∀ i, Vocalist R p (C i)
  member (i) : f.Member (V i)
  v : Viewport U
  width (i) : v.width i = 1

attribute [scoped instance] Fixture.ci Fixture.abel Fixture.depth Fixture.measured Fixture.length
  Fixture.core Fixture.semi Fixture.tail Fixture.star Fixture.window

variable {f : Fleet R p}

abbrev Fixture.vox (u : Fixture f) (i : u.I) := (u.V i).vox

lemma Fixture.has (u : Fixture f) (i) : f.has (u.vox i) :=
  (u.member i).has

structure Hall (u : Fixture f) (l : S.Scope p) where
  y : ℕ → S.QuakeShape
  j : ℕ
  r : Station u.I l y
  A : Badges
  slots : A.slots = {j}
  valid : r.Valid u.U A
  cap (P : Reserve) : (r.capsule u.vox (f.gears S.chassis) P A).Valid u.U

namespace Hall

variable {u : Fixture f} {l : S.Scope p} (h : Hall u l)

lemma mem : h.j ∈ h.A.slots := by
  rw [h.slots]; simp

lemma here {b : Badge} (hb : b ∈ h.A) : b.slot = h.j :=
  Finset.mem_singleton.mp (h.slots ▸ Finset.mem_image_of_mem Badge.slot hb)

abbrev seat : h.A.slots := ⟨h.j,h.mem⟩

lemma atSlot : h.A.atSlot h.j = h.A := by
  ext b
  rw [Badges.mem_atSlot]
  exact and_iff_left_of_imp (h.here ·)

abbrev q := h.r.v0.quake h.j
abbrev venue (i) := (h.r.v i).quake h.j

lemma legal : h.q.Legal := h.valid.legal h.j h.mem
lemma standard : h.q.Standard := h.valid.standard h.j h.mem

abbrev pose := h.r.poses h.A
abbrev sky := u.U.Sky h.pose
abbrev home := h.r.Home u.U h.A

abbrev pair {i} (x : h.pose i) : (h.venue i).Pair := x.pair h.seat

abbrev g : Rise l Unit := .single (h.y h.j) h.legal.neutral

abbrev G : h.g.Guard h.y h.A.slots where
  index := {
    toFun _ := h.seat
    invFun _ := ()
    left_inv _ := rfl
    right_inv i := Subtype.ext (Finset.mem_singleton.mp (h.slots ▸ i.property)).symm
  }
  eq _ := rfl

abbrev z := h.G.tags h.r.v0

lemma sites {i} (x : h.pose i) :
    h.G.sites (Finset.Subset.refl _) x = fun _ => h.pair x := rfl

abbrev σ := h.r.s0.sigma h.A

lemma sigma_pos : 0 < h.σ := h.r.s0.sigma_pos _

abbrev wage (P) := h.r.s0.wage h.r.x P h.A
abbrev capsule (P) := h.r.capsule u.vox (f.gears S.chassis) P h.A
abbrev book (P) := (h.capsule P).book (h.cap P) u.v

structure Day where
  D : Diadem h.g
  k : Crown D
  fits : D.Fits h.z

variable [Serre.Available.{0}]

abbrev tone (P) := (h.capsule P).dialTone (h.cap P) u.v

def Shelf (P : Reserve) : Prop := (h.tone P).Shelf h.home (h.wage P)

end Hall
end OAI.NumberTheory.Langlands.LatticeModifications.Sconce
