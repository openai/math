module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Hops
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Redeem
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacitySb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityShift

/-! # Transporting views of recovered cuts -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Voucher

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.Ambient]
variable {l : t.Label G} {m : PrimeMotion P G}
local notation "S" => m.D.sub.stage false
local notation "J" => m.atSlot false l

open Filter Topology
variable {I : Type} {U : UFrame I} {T : Arith} {a : Passage U (fun _ => R) T}
namespace Depot
open Filter Topology
variable {k : Kit l m} {d : Depot a k} {X Y Z V : d.Coach}
variable {u w : ℝ} {f g : Profile G} {p : Nat.Primes}

private lemma cap_sat (D : Arith) (A : D.Bundle) (j : AddMap D R)
    (x : A.Cut) (hx : A.Rational x) (w) :
    R.capacity w ((j.bundle A).sat (j.g.sub x)).obj =
      R.capacity w (j.c (A.sat x).obj) := by
  rw [(j.sub_isSat hx.isSat).sat_eq]
  exact R.capacity_range_of_monic _ (j.exactC.map_monic (A.sat x).incl_monic)

private lemma cap (d : Depot a k) (i w) (V) :
    R.capacity w ((d.ground i).c V) = R.capacity (w + d.c i) ((down m).c V) := by
  change R.capacity w (d.v.shift (d.c i / d.v.weight) _) = _
  rw [d.v.capacity_shift, mul_div_cancel₀ _ d.v.weight_pos.ne']

namespace On

variable (t : On X w)

lemma rank : t.tape.rank = T.capacity w X.core.obj := by
  symm
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique ((X.base.tendsto_capacity w).sub t.bridge.tendsto_rank) ?_
  refine squeeze_zero' ((d.wide w).mono fun i hi => ?_) ((d.wide w).mono fun i hi => ?_) (X.err w)
  all_goals
    rw [show (Post.bundles d.ground X.body i).obj = (d.ground i).c (X.body i).obj from rfl, cap,
      show (down m).c (X.body i).obj = ((down m).bundle (X.body i)).obj from rfl,
      Bundle.capacity_eq_dPlus]
  · exact ((X.q i).paper_estimate hi).1
  · exact ((X.q i).paper_estimate hi).2

lemma neutral : t.tape.Neutral :=
  t.bridge.neutral ((d.wide w).mono fun i hi => (X.q i).neutral_paper hi)

end On

abbrev Coach.window (X : d.Coach) (w) (x : ∀ i, (X.body i).Cut) (i) :=
  (X.q i).view (w + d.c i) (x i)

variable {x : ∀ i, (X.body i).Cut} {y : X.core.Cut}

lemma capacity [RelAPI]
    (h : X.base.Recover (fun i => (d.ground i).g.sub (x i)) y) (w) :
    Tendsto (fun i => rk (X.window w x i)) U.f (𝓝 (T.capacity w (X.core.sat y).obj)) := by
  let c (i) := R.capacity w (((d.ground i).bundle (X.body i)).sat ((d.ground i).g.sub (x i))).obj
  have bound : ∀ᶠ i in U.f, c i - rk (X.window w x i) ∈ Set.Icc 0 ((X.q i).err (w+d.c i)) := by
    filter_upwards [d.wide w, h.eventual] with i hi hxi
    have r : (X.body i).Rational (x i) :=
      m.D.twist_reflectsRat _ d.v (d.c i) (cutExact k) _ _ hxi
    dsimp only [c]
    rw [cap_sat _ _ _ _ r, cap, ← cap_sat _ _ _ _ r,
      ((down m).sub_isSat r.isSat).rational.capacity_sat]
    exact (X.q i).view_estimate hi r
  have s := squeeze_zero' (bound.mono fun _ hi => hi.1) (bound.mono fun _ hi => hi.2) (X.err w)
  have r : Tendsto c U.f _ := h.tendsto_capacity w
  simpa using r.sub s

lemma On.trace (t : On X w) (x : ∀ i, (X.body i).Cut) :
    ∃ z, t.bridge.Cut (X.window w x) z ∧ 0 ≤ t.tape.d z := by
  have h : ∀ᶠ i in U.f, (0 : ℝ) ≤ (X.paper w i).d (X.window w x i) :=
    (d.wide w).mono fun i hi => by
      rw [EReal.coe_zero]
      exact ((X.q i).clear_view hi _).ge
  obtain ⟨z,hz⟩ := t.bridge.exists_Cut_of_tight (tight_of_bdd _ _ h)
  exact ⟨z,hz,by simpa using hz.le_d h⟩

lemma On.touch {t : On X w} {z} (hz : t.bridge.Cut (X.window w x) z)
    (hf : l.SlotOK 0 f) {v}
    (h : (X.pay w hf).Cut (fun i => (d.mail w f i).g.sub (x i)) v) :
    (t.tape.map _ (t.ev hf)).push z ≤ v :=
  ((t.bridge.GenMor_mor (X.pay w hf) (fun i => (X.q i).ev _ _)).push hz).mono h
    ((d.wide w).mono fun i hi => (X.q i).ev_view (hf.all_width _) hi _)

end Depot
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
