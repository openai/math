module

public import OAI.NumberTheory.Langlands.AR.Room.Prism
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Prism
public import OAI.NumberTheory.Langlands.Prism.PrismBill
public import OAI.NumberTheory.Langlands.Resonant
import OAI.NumberTheory.Langlands.AR.ARBill
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.ArithBill
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Posting and prism specialization

A bounded nonnegative flag sent through either prism is represented in
a sufficiently wide window by exactly the posting of that flag. Hence
the two notions of bill agree.
-/

namespace OAI.NumberTheory.Langlands

private theorem send_eq
    {X : Type} [Lattice X] [Ranked X] [BT X] [RankCC X] {o : X}
    {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    (R : Prism L o) {x : Score L} {H : ℝ} (hx : x.InRange 0 H)
    {W : Type} [CompleteLattice W] (lift : W → X)
    (lo : ∀ w, o ≤ lift w)
    (le : ∀ a b, lift a ≤ lift b ↔ a ≤ b)
    (exists_eq : ∀ y, o ≤ y → y ≤ shift o H → ∃ w, lift w = y)
    (g : ℝ → W)
    (hg : ∀ t, 0 ≤ t → t ≤ H → lift (g t) = R.strip 0 t (x.ge t)) :
    R.send x = lift (⨆ t ∈ Set.Ioc 0 H, g t) := by
  have hs := R.sends_bounded hx.bounded
  obtain ⟨w, hw⟩ := exists_eq (R.send x) (by simpa using (hs.bounds hx).1) (hs.bounds hx).2
  have hub := hs 0
  rw [sup_eq_left.mpr (hs.bounds hx).1] at hub
  apply le_antisymm
  · apply hub.2
    rintro _ ⟨t,rfl⟩
    dsimp only
    rcases le_or_gt t 0 with ht|ht
    · rw [R.strip_le_case ht, shift_zero]
      exact lo _
    rcases le_or_gt t H with h|h
    · rw [← hg t ht.le h, le]
      exact le_iSup₂_of_le t ⟨ht,h⟩ le_rfl
    rw [hx.ge_eq_bot h, R.strip_bot, shift_zero]
    exact lo _
  · rw [← hw, le]
    refine iSup₂_le fun t ht => (le _ _).mp ?_
    rw [hw, hg t ht.1.le ht.2]
    exact hub.1 (Set.mem_range_self t)

namespace AR.Room

variable {I : Type} {n : I → ℝ} {R : AR n} {S : R.Stationary}
    {v : I} {X : R.C} (Q : R.Room S v X) {x : Score (Sb (R.gen X))}

public theorem prism_send {H : ℝ} (_hH : 0 ≤ H) (hx : x.InRange 0 H) :
    Q.prism.send x = Q.lift (R.post v X H x) := by
  have lo {t} (u : Sb (R.win v X 0 t)) : 0 ≤ Q.lift u := by
    simpa using Q.shift_le_lift u
  refine send_eq _ hx Q.lift lo (fun _ _ => Q.lift_le)
    (fun y hl hu => ⟨Q.cut 0 H y, Q.lift_cut_of_mem (by simpa using hl) hu⟩)
    _ fun t _ h => ?_
  rw [Q.lift_push le_rfl h, prism_strip, shift_zero, sup_eq_left.mpr (lo _)]

public theorem prism_bill (hx : x.Bounded) (hn : 0 ≤ x) (u) :
    Q.prism.bill x u = R.bill v X x u := by
  obtain ⟨H,hH,_,hu⟩ := hx.exists_inRange
  rw [Q.prism.bill_eq hH ⟨hn,hu⟩, Q.prism_send hH ⟨hn,hu⟩, Q.prism_strip, ← Q.lift_inf,
    Q.rk_lift, Q.rk_zero, mul_zero, zero_add, sub_zero, R.bill_eq _ _ hH hu]

end AR.Room

namespace ArithmeticIntersections.Arith.Specialization

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

variable {R : Arith} {v : R.Place}

private theorem extend {a b c : ℝ} (hab : a ≤ b) (h : b ≤ c) {Y : R.Bundle}
    (z : Sb (v.reduce a b Y.obj)) :
    v.grow a c Y ((v.slide a b a c _).push z) = v.grow a b Y z := by
  have hlo := v.grow_lower a b Y z
  rw [min_eq_left hab] at hlo
  have hhi := v.grow_upper a b Y z
  have e : (v.slide a b a c _).push z =
      (v.proj a c Y.obj).push ((v.grow a b Y z).part c) := by
    rw [← Lat.trans_push_part h hhi, v.part_grow, ← Mor.seq_push,
      ← v.proj_slide le_rfl h, Mor.seq_push, (v.proj_epic _ _ _).push_pull]
  rw [e, v.grow_push_part _ _ _ _ (hhi.trans (Lat.scalar_mono h)),
    min_eq_left (hab.trans h), sup_eq_left.mpr hlo]

variable [Coherent R] [Complete R] (s : Specialization v) [s.Good]
    (Y : R.Bundle) [RankCC (v.Lat Y)] {x : Score Y.Cut}

public theorem prism_send {H : ℝ} (hH : 0 ≤ H) (hx : x.InRange 0 H) :
    (s.prism Y).send x = v.grow 0 H Y (s.post Y H x) := by
  have low : v.scalarLat Y (min 0 H) = 0 := by
    rw [min_eq_left hH, Lat.scalarLat_eq, shift_zero]
  refine send_eq _ hx (v.grow 0 H Y) (fun z => low ▸ v.grow_lower 0 H Y z)
    (v.grow_le_grow 0 H Y) (fun y hl hu => ?_) _ fun t ht h => ?_
  · exact ⟨_, (v.grow_push_part 0 H Y y (by rwa [Lat.scalarLat_eq])).trans
      (sup_eq_left.mpr (by rwa [low]))⟩
  · rw [extend ht h, s.strip_prism Y ht]
    rfl

public theorem prism_bill (hx : x.Bounded) (hn : 0 ≤ x) (u) :
    (s.prism Y).bill x u = s.bill Y x u := by
  obtain ⟨H,hH,_,hu⟩ := hx.exists_inRange
  rw [(s.prism Y).bill_eq hH ⟨hn,hu⟩, s.prism_send Y hH ⟨hn,hu⟩,
    s.strip_prism Y hH, strip, ← v.grow_inf, v.rank_grow, Lat.rank_zero,
    min_eq_left hH, mul_zero, zero_add, sub_zero, s.bill_eq Y hH hu]
  rfl

end ArithmeticIntersections.Arith.Specialization

namespace ArithmeticIntersections.ScorePair

public theorem Resonant.prism_bills {R : Arith} [Arith.Coherent R] [Arith.Complete R]
    {K : GField} {A : Palette R K} {w : FinPlace K → ℝ}
    {S : AR w} {X : S.C} {Y : R.Bundle}
    {P : ScorePair (Sb (S.gen X)) Y.Cut} (h : P.Resonant S X A Y)
    (v : FinPlace K) [(A.spec v).Good] [RankCC ((A.place v).Lat Y)]
    {s : S.Stationary} (Q : S.Room s v X) :
    P.Bills Q.prism.bill ((A.spec v).prism Y).bill := by
  intro x y u u' hxy hx hu
  rw [Q.prism_bill hxy.bounded.1 hx,
    (A.spec v).prism_bill Y hxy.bounded.2 ((P.zero.le hxy).mp hx)]
  exact h.bills v hxy hx hu

end ArithmeticIntersections.ScorePair
end OAI.NumberTheory.Langlands
