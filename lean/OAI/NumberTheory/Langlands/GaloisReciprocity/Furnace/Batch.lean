module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Lower
public import OAI.NumberTheory.Langlands.GaloisReciprocity.FurnaceAPI.FurnaceAPI

/-!
# Shot batches in height inequalities

P8 A5. A batch has (source to target) hits, with many shots i (distinct
primes), each with apart source shapes. Hits are on a cut y **minus**
hits on y₀ (often ⊥). When radices import sources into V while V ∧
read y = read y₀, camera gathering gives an immediate coupon.

For the negative-charge case, it suffices to import all source cuts
into j(t,W) as W → ∞.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace

open OrderDual ArithmeticIntersections _root_.MeasureTheory Set

variable {K : Sky} {S : Static} {R : Arith} {k : Seat R K} {b : MountOp S R}
variable {F : Surface K S} {D : Deck k b F} {A : Alphabet}
variable {L X : Shape K}


open Filter

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {d : ι → Shot} {Y : ι → κ → Shape K}

/-- A batch of source cuts to one target. -/
structure Batch (d : ι → Shot) (X : Shape K)
    (z : ∀ i j, (F.slot (Y i j)).Cut A) : Prop where
  spray : Shot.Spray d K
  short : X.Short
  reg : X.Regular
  source_short (i j) : (Y i j).Short
  source_reg (i j) : (Y i j).Regular
  apart (i) : Pairwise fun j j' => (Y i j).Apart (Y i j')
  bill (i j) : (F.fee (Y i j)).bill (z i j) ≠ ⊤

def hits (d : ι → Shot) (z : ∀ i j, (F.slot (Y i j)).Cut A)
    (y : (F.slot X).Cut A) : ℝ :=
  ∑ i, ∑ j, F.hit (d i) (z i j) y

variable {z : ∀ i j, (F.slot (Y i j)).Cut A}

theorem hits_bot :
    hits d z (⊥ : (F.slot X).Cut A) = 0 := by simp [hits, Surface.hit]

theorem Batch.coupon (bch : Batch d X z)
    {s : Side} (hg : (D s).Gathers)
    (y y₀ : (F.slot X).Cut A)
    {w} (hw : s.mass X.thick < w) (V : k.Ecut (b.r.tile A) w)
    (hm : V ⊓ (D s).read y w = (D s).read y₀ w)
    (hin : ∀ i j, ∀ᶠ W in atTop, ∀ q,
      k.rad (b.r.tile A) q w W ((D s).read (z i j) W) ≤ V) :
    Coupon V ((D s).read y w) (hits d z y - hits d z y₀) := by
  unfold Coupon
  rw [hm]
  have hall := eventually_all.mpr fun i => eventually_all.mpr (hin i)
  have got := hg bch.short bch.reg d bch.spray.valid bch.spray.inj Y
    bch.source_short bch.source_reg bch.apart y y₀ z bch.bill (fit hw) V hm
    (hall.mono fun _ h => Eventually.of_forall fun q _ i j => h i j q)
  simpa only [hits, Finset.sum_sub_distrib] using got

variable {x : (F.slot L).Cut A} {N : D.Negative x} {ε t σ : ℝ}

theorem Slice.batch (h : Slice N ε t σ X) (hg : (D L.side).Gathers)
    (bch : Batch d X z)
    (hin : ∀ i j, ∀ᶠ W in atTop, (D L.side).read (z i j) W ≤ N.j t W) :
    Redeemed N X t (hits d z (⊤ : (F.slot X).Cut A)
      - hits d z ((F.reply X x).ge t)) := by
  refine bch.coupon hg _ _ h.broad _ h.meet fun i j => ?_
  filter_upwards [eventually_ge_atTop (breadth L X t), hin i j] with W hW hw q
  exact (rad_mono _ _ q _ _ hw).trans (N.j_rad q h.mem le_breadth hW)

theorem Burn.batch [R.Coherent] (h : Burn D x ε) (hg : (D X.side).Gathers)
    (hu : k.t.uses = Set.univ) (bch : Batch d X z) (hs : X.side = L.side.flip)
    (ha : L.Apart X)
    (hin : ∀ i j, ∀ᶠ W in atTop, (D X.side).read (z i j) W ≤ (D X.side).read x W)
    (y : (F.slot X).Cut A) :
    (↑(hits d z y - (L.mass * X.mass * (F.reply X x).pair (Score2.ind y)
        + ε + (X.mass + L.otherMass) * X.otherMass)) : EReal)
      ≤ (F.fee X).bill y := by
  refine h.lower bch.reg hs ha y _ fun w hw => ?_
  have hwX := (le_add_of_nonneg_right L.otherMass_nonneg).trans_lt hw
  have e : X.side.mass L.thick = L.otherMass := by rw [hs]; rfl
  have hwL : X.side.mass L.thick < w := e.trans_lt
    ((le_add_of_nonneg_left X.mass_nonneg).trans_lt hw)
  have hw' : X.side.mass L.thick + X.side.mass X.thick < w := by
    rw [e, add_comm]
    exact hw
  have g := h.good X.side
  rw [← sub_zero (hits d z y), ← hits_bot (X := X) (z := z) (d := d)]
  refine bch.coupon hg y ⊥ hwX _ ?_ fun i j => ?_
  · rw [apart_read h.toFurnaceData ha X.side x y hw', g.read_bot]
    rfl
  filter_upwards [eventually_ge_atTop w, hin i j] with W hW hx q
  exact (rad_mono _ _ q _ _ hx).trans_eq
    ((g.normal x).read.rad (by simp [hu]) (fit hwL) hW)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
