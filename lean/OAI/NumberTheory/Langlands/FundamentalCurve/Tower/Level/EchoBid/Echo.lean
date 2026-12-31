module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Cabin
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool.Toll
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool.Send

/-!
# Frozen quotations
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith HeckeLFunctions Align
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] {L : T.Level}
variable [L.BenchKit] [L.Running]
open scoped BenchKit
variable {H : Harmonic L.ground.K} {w : Bay L.ground}
variable {X : L.Spool}

open Wires.Denoms CompactlySupported

@[expose] public section

/-- Fee at a reference pose. -/
structure EchoBid (w : Bay L.ground) where
  f : L.Z
  off : f ∉ w.S
  note : w.Disc → C_c(L.CompactPt, ℝ)
  fit (a) : tsupport (note a) ⊆ (w.C : Set _)
  eqn (a x) : ((note a x : ℝ) : EReal) = L.ground.D a.face f 1 x

end

variable [B.R.Spot]
namespace EchoBid

variable (r : EchoBid (L := L) w)

omit [L.Running] in
lemma forward {a : w.Disc} {d} (t : X.Tests X a.face d) :
    L.Trail X.h X.h (r.note a) (d r.f) :=
  let s := t.crafted.strict r.f
  ⟨s.rat,fun x _ => (X.strictAt_send X _ _).mp ((t.1.strict r.f).strictAt x), fun x => by
    rw [r.eqn, ← X.depth_send]
    have h := t.1.ext_one r.f
    have k := (t.2 r.f 1).depth x
    rw [h] at k
    exact k⟩

omit [L.Running] in
lemma reverse {b : w.Disc} {F d} (t : X.Stamp F b.face d)
    (i : IsoA X.gen X.gen) (hi : i.hom = d r.f) :
    L.Trail X.h X.h (-(r.note b)) i.inv := by
  obtain ⟨e,h,p⟩ := t.trim.shield r.f 1 (by rw [div_one]; exact b.off r.off)

  obtain rfl : e = X.sendIso X i := by
    apply IsoA.ext
    rw [h,t.trim.sends.ext_one]
    exact congrArg (X.send X) hi.symm
  refine ⟨(X.rat_send X _).mp p.rat, ?_, ?_⟩
  · intro x hx
    rw [← X.strictAt_send]
    apply p.wandering
    rintro ⟨⟨v,hv⟩,rfl⟩
    exact hx hv
  · intro x
    rw [← X.depth_send]
    change ((-(r.note b x) : ℝ) : EReal) ≤ _
    rw [EReal.coe_neg,r.eqn]
    exact p.depth x

omit [L.BenchKit] [B.R.Spot] [L.Running] in
public lemma mono {a b : w.Disc} (e : a.Inside b) : r.note a ≤ r.note b := by
  intro x
  rw [← EReal.coe_le_coe_iff,r.eqn,r.eqn]
  exact_mod_cast Ground.D_mono e.le r.f 1 x

variable [L.WindowDepth]
variable {δ : C_c(L.CompactPt, ℝ)} (hδ : Gap w.C 0 δ)
variable (buy : (yVent w 1).Supplies (cabin H w).m w.C (w.unary 1).toAddMonoidHom)
  (hm : (cabin H w).m.Valid)


section

omit [L.BenchKit] [B.R.Spot] [L.Running] [L.WindowDepth]

include hδ in
public lemma disc_gap {p q : C_c(L.CompactPt, ℝ)}
    (hp : tsupport p ⊆ (w.C : Set _)) (hq : tsupport q ⊆ (w.C : Set _))
    (e : p ≤ q) : Gap w.C (p - δ) q where
  left := (tsupport_sub _ _).trans (Set.union_subset hp hδ.right)
  right := hq
  lt x hx := (sub_lt_self _ (hδ.lt x hx)).trans_le (e x)

end

include hm hδ buy

public lemma lower {p q a b : w.Disc} {d} (hp : p.Inside a) (hq : b.Inside q)
    (hx : X.Pos) (s : X.Stamp a.face b.face d)
    (u : (Op ↑(w.Sᶜ) X)ˣ) (e : u.val = X.tap (fun _ => r.f) d) :
    (cabin H w).m.Lower u.val (w.unary 1 (r.note p - δ)) ∧
    (cabin H w).m.Lower (u⁻¹).val (w.unary 1 (-r.note q - δ)) := by
  constructor
  · rw [e]
    exact buy.lower hm hx _ (disc_gap hδ (r.fit p) (r.fit a) (r.mono hp))
      (r.forward s.tests)
  · let j : ↑(w.Sᶜ) := ⟨r.f,r.off⟩
    let v : X.Endˣ := unitAt u j
    have k : v.val = d r.f := congrFun e j
    have ueq : u = Units.map ((yVent w 1).blow X) v := by
      ext i
      exact congrFun e i |>.trans k.symm
    rw [ueq]
    have f (z) : tsupport (-r.note z) ⊆ (w.C : Set _) := by
      change tsupport (-((r.note z) : L.CompactPt → ℝ)) ⊆ _
      rw [tsupport_neg]
      exact r.fit z
    exact buy.lower hm hx (v⁻¹).val (disc_gap hδ (f q) (f b) (neg_le_neg (r.mono hq)))
      (r.reverse s (KEnd.iso v) k)

end EchoBid

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
