module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Imprint
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Match
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Woven

/-!
# Gaps of imprints
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  [A.Valid] (r : Reed A) {X : B.R.N}

open Filter

variable [HaveDiagLength] [B.Valid] [T.Valid] [SecondCountableTopology T.K] [r.Match]

theorem eventually_rk_imprint (s : Motif T X) :
    ∀ᶠ w : NNReal in atTop, rk (r.imprint w s) = w * (duo T).mass X - (r.pan s).colen := by
  filter_upwards [Match.eventual_rank (r := r) s, r.imprint_eventually s] with w h e
  rwa [e]

theorem eventually_gap_imprint (s t : Motif T X) :
    ∀ᶠ w : NNReal in atTop, gap (r.imprint w s) (r.imprint w t) = gap (r.pan s) (r.pan t) := by
  filter_upwards [r.eventually_rk_imprint s, r.eventually_rk_imprint (s.meet t)] with w h k
  rw [gap, gap, ← r.imprint_meet, h, k, pan_meet]
  simp only [Arith.Bundle.Panel.colen]
  ring

theorem gap_imprint_le (w : NNReal) (s t : Motif T X) :
    gap (r.imprint w s) (r.imprint w t) ≤ gap (r.pan s) (r.pan t) := by
  obtain ⟨v,h,e⟩ := ((eventually_ge_atTop w).and (r.eventually_gap_imprint s t)).exists
  let i := Classical.arbitrary Nat.Primes
  rw [← r.rad_imprint h i s, ← r.rad_imprint h i t, ← e]
  exact (duo T).gap_pre ..

theorem dist_imprint_le (w : NNReal) (s t : Motif T X) :
    dist (r.imprint w s) (r.imprint w t) ≤ dist (r.pan s) (r.pan t) := by
  rw [dist_eq_rdist, dist_eq_rdist]
  exact add_le_add (r.gap_imprint_le ..) (r.gap_imprint_le ..)

theorem imprint_mono (w : NNReal) {s t : Motif T X} (h : r.pan s ≤ r.pan t) :
    r.imprint w s ≤ r.imprint w t :=
  gap_nonpos.mp ((r.gap_imprint_le ..).trans (gap_nonpos.mpr h))

variable [r.M.R.IsDense] {p : Profile T.K} {w : NNReal} {s t : Motif T X}

theorem den_le_imprint (h : p.mass ≤ w) (hs : r.slot p X ≤ r.pan s) :
    r.den w p X ≤ r.imprint w s := by
  rw [← r.image_bot h, ← pattern_red, ← r.imprint_broad (s := .red p (⊥ : (duo T).pred X)) h]
  exact r.imprint_mono w (by rw [pan_red, red_bot]; exact hs)

theorem gap_imprint (h : p.mass ≤ w)
    (hs : r.slot p X ≤ r.pan s) (ht : r.slot p X ≤ r.pan t) :
    gap (r.imprint w s) (r.imprint w t) = gap (r.pan s) (r.pan t) := by
  obtain ⟨v,k,e⟩ := ((eventually_ge_atTop w).and (r.eventually_gap_imprint s t)).exists
  let i := Classical.arbitrary Nat.Primes
  rw [← r.rad_imprint k i s, ← r.rad_imprint k i t, ← e]
  exact (r.rad_filled h k i X).gap_pre (r.den_le_imprint (h.trans k) hs)
    (r.den_le_imprint (h.trans k) ht)

theorem rk_imprint [A.Unit] (h : p.mass ≤ w) (hs : r.slot p X ≤ r.pan s) :
    rk (r.imprint w s) = w * (duo T).mass X - (r.pan s).colen := by
  have ht : r.slot p X ≤ r.pan (.red p ⊤) := by rw [pan_red, red_top]; exact le_top
  have e := r.gap_imprint h ht hs
  have m : (duo T).mass (A.tapeWire w) = w := by
    have a := (r.ready h).mass
    rw [arc, r.laws.mult, A.mult, one_mul] at a
    exact a
  rw [pan_red, red_top,
    r.imprint_broad (s := .red p (⊤ : (duo T).pred X)) h, pattern_red, r.image_top h,
    ← Arith.Bundle.Panel.colen_eq, gap, top_inf_eq, WireSys.rk_top, WireSys.mass_tensor, m] at e
  rw [← e, sub_sub_cancel]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
