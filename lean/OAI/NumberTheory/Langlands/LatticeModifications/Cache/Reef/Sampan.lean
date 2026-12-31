module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Border
public import OAI.NumberTheory.Langlands.BUP.Inlet

/-!
# Positive-lease sampling law

This presents a lease receipt on flat years, and each row, at
literal retakes of the static test and moon, as an arrow across the
sample tank. In addition to a tank object joining the targets, we
recover every cash arrow under a single identification of sources.
The sources (payloads) are held through a sparse lift of the whole
clip representation, so Shoot maps are calibrated too.

Here for use in JP we give a form with leases on every row and
literal widths. In the proof of `ReefLaw` a sparser and
variable-width version occurs.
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

/-- Sparse lift of Y generators. -/
abbrev RiverY :=
  (tankY π h).Inlet ((h.ey.clips π t.fy m).lift t.fy.plainHead.eff)
    (h.ey.clipRows π t.fy m .direct)
    (((gen h.ey U t.fy m).pre
      ((h.ey.clips π t.fy m).forget t.fy.plainHead.eff)).post (fy π h).h)

variable {π h} {σ r rs Ω}

/-- A positive lease (static X-test). -/
structure Coin (l : Aglet I) (v : h.seed) (q : h.tX.Packet)
    (σ : Tide.Strait t) (r : Recipe U (x.lamp m) M) (Ω : M) where
  row : Row M h.Y.Obj
  lease : (h.cart σ r Ω l).LeaseY v q row

abbrev Coin.send {l : Aglet I} {v : h.seed} {q : h.tX.Packet}
    (c : Coin l v q σ r Ω) (μ : M) :=
  c.lease.iso.inv ≫ c.row.cash μ

variable (π)
variable (l : Aglet I) (v : h.seed) (q : h.tX.Packet)
/-- Literal retaking is possible at this test, seed and moon. -/
structure Washed : Prop where
  moon (i) : (slice π h i).Moon (replay π l i)
  seed (i) : (slice π h i).hedgeX.Grown (v.grain.retake (π.piece i) v.grain.width)
  pkt (i) : (slice π h i).program.ok
    ⟨q.val.box.retake (π.piece i), q.val.tag.retake (π.piece i)⟩

variable {π l v q} (g : Washed π l v q)

abbrev Washed.seedAt (i : L) : (slice π h i).seed := ⟨_,g.seed i⟩

abbrev Washed.packet (i : L) : (slice π h i).tX.Packet := ⟨_,g.pkt i⟩

variable (c : Coin l v q σ r Ω)
  (cs : ∀ i, Coin (replay π l i) (g.seedAt i) (g.packet i) σ (rs i) Ω)

/-- Y clip vertex: loaded moon retakes literally and is thus
given grown on every row by the row leases. -/
abbrev loaded : (h.ey.clips π t.fy m).Clip :=
  ⟨_,c.lease.here,fun _ => l.width, .of_forall fun i => (cs i).lease.here⟩

/-- Arms lifted through the prescribed sparse chart. -/
def Crossed (e : RiverY π h) : Prop :=
  ∃ n : (tankY π h).Moor (fun _ => True) (fun i _ => (cs i).row.tgt) ((fy π h).obj c.row.tgt),
    ∀ μ, ∃ f : (e.moor (loaded g c cs,0)).Haul n ((fy π h).h.map (c.send μ)),
      ∀ᶠ i in W.f, ∀ s, f.sees i s trivial = (cs i).send μ

structure Sampan : Prop where
  carry
      {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
      {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I} {t : Twin} {m : S.Records}
      {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
      {M : Type} [GeneralizedBooleanAlgebra M]
      {π : (W.bind Z).Reindex U} {h : Perch x U t.fx t.fy m}
      {p : x.Buttons} {s : ℕ → ℕ} {σ : Tide.Strait t} {r : Recipe U (x.lamp m) M}
      {rs : ∀ i, Recipe (Z i) (Tide.rowLamp π x m i) M} {Ω : M}
      (b : Border π h p s σ r rs Ω) :
    ∃ e : RiverY π h,
      ∀ (l) (v : h.seed) (q : h.tX.Packet)
        (g : Washed π l v q) (c : Coin l v q σ r Ω)
        (cs : ∀ i, Coin (replay π l i) (g.seedAt i) (g.packet i) σ (rs i) Ω),
      h.Moon l → (h.cart σ r Ω l).HotX v q → Crossed g c cs e

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
