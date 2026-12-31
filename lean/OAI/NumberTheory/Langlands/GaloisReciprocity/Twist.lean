module

public import OAI.NumberTheory.Langlands.TensionAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Premium
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowArrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PlacesGap

/-!
# Twisted premium payment

The specialization premium at a station is unchanged by the
twist of coefficient lattice: this is the purpose of `SameAt`.
Hence the twisted heights pay the specialization premiums on the
original lens windows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections Arith WeightMonodromy.ASC OrderDual
open scoped Ac

variable {R : Arith} {K : Sky} {k : Seat R K} {w : ℝ}

namespace Seat.Station

variable {p : Nat.Primes} (st : k.Station p)
include st

/-- Compare two window intersections through whiskering
by a coefficient arrow which is epic on the window.
Pulling back specializes exactly: a priori inclusion,
then rank forces equality. -/
private theorem transport (a b : ℝ) {C D : R.Bundle}
    (f : Mor C.obj D.obj)
    (i : Mor C.gen D.gen) (hi : C.map D f = i)
    (hf : (((k.P.place p).reduce a b).map f).IsIso)
    (x y : k.Ecut D w) :
    let pull (z : k.Ecut D w) : k.Ecut C w :=
      toDual (((k.t.T w).gen ◁ₐ i).pull z.ofDual)
    rk (k.sp C w p a b (pull x) ⊓ k.sp C w p a b (pull y)) =
      rk (k.sp D w p a b x ⊓ k.sp D w p a b y) := by
  intro pull
  let u := (k.t.T w).obj ◁ₐ f
  let g := (k.t.T w).gen ◁ₐ i
  let v := k.P.place p
  let l (z : k.Acut D w p a b) : k.Acut C w p a b :=
    toDual (((v.reduce a b).map u).pull z.ofDual)
  have gen : (k.ET C w).map (k.ET D w) u = g := by
    unfold ET u g
    rw [Bundle.map_tensor, Bundle.map_aid, hi]
  have win : ((v.reduce a b).map u).IsIso := by
    rw [← v.rgtMap_reduce a b (k.t.T w) C D f]
    exact v.rgtMap_iso _ _ _ hf
  have fast : Ferry.Fast l _ ⊤ := Ferry.via_epic win.epic ⊤
  have eq (z : k.Ecut D w) :
      l (k.sp D w p a b z) = k.sp C w p a b (pull z) := by
    apply eq_of_le_of_rk_ge
    · refine Mor.push_le_iff.mp
        (st.places.push_sp_le (Set.mem_singleton _) _ _
          (A := k.ET C w) (B := k.ET D w) (X := (pull z).ofDual) (Y := z.ofDual)
          u ?_)
      rw [gen]
      exact Mor.push_le_iff.mpr le_rfl
    · rw [fast.rank_eq le_top, st.rk_sp, st.rk_sp]
      refine mul_le_mul_of_nonneg_left ?_ (show 0 ≤ width a b from le_max_right _ _)
      have h := g.gap_pull ⊤ z.ofDual
      rw [Mor.pull_top, gap, gap, top_inf_eq, top_inf_eq] at h
      rw [show pull z = toDual (g.pull z.ofDual) from rfl]
      conv_rhs => rw [← toDual_ofDual z]
      simpa only [rk_toDual, Ranked.dualOffset_eq, Sb.rk_bot, zero_add] using h
  rw [← eq, ← eq, ← fast.inf le_top le_top, fast.rank_eq le_top]

theorem premium_same {C : R.Bundle} {T : Frame C.gen}
    (away : SameAt (k.P.place p) C T.bundle (.refl _))
    (t : ℝ) (x y : k.Ecut C w) :
    k.premium p t x y = k.premium (C := T.bundle) p t x y := by
  obtain ⟨S, f, g, -, -, eq, hf, hg⟩ := away
  have hi : S.map T.bundle g = S.map C f := by
    calc
      _ = _ := eq.symm
      _ = _ := Mor.seq_aid _
  rw [premium, premium, st.rk_sp, st.rk_sp]
  exact congrArg₂ (· - ·)
    ((st.transport _ _ f _ rfl (hf ..) x y).symm.trans
      (st.transport _ _ g _ hi (hg ..) x y))
    rfl

end Seat.Station

namespace SideDeck

variable {S : Static} {b : MountOp S R} {F : Surface K S}
  {D : LowDeck k b F} {A : Alphabet} {T : Frame (b.r.tile A).gen}

/-- Standing assumptions through our proof. -/
structure Coil (D : LowDeck k b F) (T : Frame (b.r.tile A).gen) : Prop where
  laws : k.Laws
  slot : F.SlotLaw
  lens : F.LensLaw
  deck : D.Good
  exp : D.Exposed
  neutral : T.bundle.Neutral
  away (p) (good : K.good p) :
    SameAt (k.P.place p) (b.r.tile A) T.bundle (.refl _)

theorem twist_rank (T : Frame (b.r.tile A).gen) : T.bundle.rank = 1 :=
  b.r.rank_tile A

open _root_.MeasureTheory

namespace Coil

variable (c : D.Coil T) {X : Shape K}
include c

theorem read (x : (F.slot X).Cut A) :
    k.Read T.bundle X.thick (D.read x) :=
  let r := (c.deck.normal x).read
  ⟨r.le_slot, r.rad, r.split⟩

theorem occ (x : (F.slot X).Cut A) :
    k.occ T.bundle X.thick (D.read x) =ᵐ[K.κ] F.occ x :=
  c.deck.occ_read x

theorem station {d : Shot} {Y : Shape K} (h : d.On X Y) : k.Station d.p :=
  c.laws.station (c.laws.retained h.valid.1)

theorem pays {ι : Type} [Fintype ι] {d : ι → Shot} {Y : ι → Shape K} (h : Shot.Star d X Y)
    (t : ℝ) (x y : k.Ecut (b.r.tile A) w) (e : ι → ℝ)
    (he : ∀ i, e i ≤ k.premium (d i).p t x y) :
    k.ht T.bundle w (x ⊔ y) + k.ht T.bundle w (x ⊓ y) + ↑(∑ i, e i : ℝ) ≤
      k.ht T.bundle w x + k.ht T.bundle w y :=
  c.laws.pays (C := T.bundle) _ (fun i => c.laws.retained (h.on i).valid.1) h.inj t x y e fun i =>
    (he i).trans_eq ((c.station (h.on i)).premium_same (c.away _ (h.on i).valid.1) t x y)

end Coil
end SideDeck
end OAI.NumberTheory.Langlands.GaloisReciprocity
