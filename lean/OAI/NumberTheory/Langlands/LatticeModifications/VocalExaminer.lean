module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.Feedback
public import OAI.NumberTheory.Langlands.LatticeModifications.VocalLaws
public import OAI.NumberTheory.Langlands.LatticeModifications.Examiner

/-! # Scanner stamp -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands
open scoped Ac
open EN

variable [GenericKit.{0}] [VelocityKit.{0}] [BT.AptAPI.{0}] {K : LabelKit}
  {R : RateAtlas K} {p : Nat.Primes}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
  {q : Vocalist R p C}
  {Leg : Type} [Fintype Leg] {c : ClockData Leg} {h : Chassis c}
  {x : Chip} {m : Micro}

private theorem tensor_examiner (v : q.Valid) {A B : Lab K} (a : RayBeam (State q.geo A))
    (ha : m.peak ≤ a.variance) (hb : a.variance ≤ m.peak ^ 2) :
    ∃ e : Examiner m (q.vox.wire (A.prod B)),
      (∃ A, e.A = q.vox.wire A) ∧
      ∀ b : RayBeam (State q.geo B),
      (a.tens b).variance = m.peak ^ 2 →
      e.Stamp (fun s => (q.vox.score (a.tens b)).ge (m.peak ^ 2 + s)) := by
  let := v.scalar
  have rl : q.vox.RankLaw := v.vocal.rankLaw _ _
  have ha0 : 0 ≤ a.variance := by rw [← a.speed]; positivity
  let e : Examiner m (q.vox.wire (A.prod B)) := {
    A := q.vox.wire A, B := q.vox.wire B
    iso := (q.rep.tensIso A B).symm
    a := a.variance.toNNReal, b := (m.peak ^ 2 - a.variance).toNNReal
    anchor := q.vox.score a
    law := by
      rw [← a.speed]
      exact v.vocal.law a.dir
    large := by rwa [Real.coe_toNNReal _ ha0]
    split := by
      rw [Real.coe_toNNReal _ ha0, Real.coe_toNNReal _ (sub_nonneg.mpr hb)]
      ring
  }
  refine ⟨e, ⟨A, rfl⟩, fun b vb => ⟨{
    rem := fun s => (q.vox.score b).ge (m.peak ^ 2 + s)
    anti := fun _ _ h => (q.vox.score b).ge_antitone (by gcongr)
    incl := ?_
    wt := 1
    nonneg := zero_le_one
    full := fun s => ?_
    part := fun s => ?_
  }⟩⟩
  · intro s y
    change _ ≤ ((gen C).iso (q.rep.tensIso A B)).inv.push _
    rw [← IsoA.pull_eq_push]
    change _ ≤ ((gen C).iso (q.rep.tensIso A B)).sub.symm
      ((q.vocal.score (a.tens b).dir).ge _)
    rw [v.vocal.score_tens, KitRep.fiber_tensIso, OrderIso.symm_apply_apply]
    have h := FG.tensor_le_ge (q.vocal.score a.dir) (q.vocal.score b.dir) y (m.peak ^ 2 + (s-y))
    rwa [show y + (m.peak ^ 2 + (s-y)) = m.peak ^ 2 + s by ring] at h
  · have h := (rl.score (a.tens b)).2 (m.peak ^ 2 + s)
    rw [vb] at h
    rw [one_mul]
    exact h.symm
  · have h : b.variance.toNNReal = e.b := by
      change _ = (m.peak ^ 2 - a.variance).toNNReal
      change a.variance + b.variance = _ at vb
      rw [← vb, add_sub_cancel_left]
    rw [one_mul, ← h]
    exact ((rl.score b).2 _).symm

omit [GenericKit] [VelocityKit] [BT.AptAPI] in
private theorem beam_eq {X : Type*} [MetricSpace X] [Zero X] {a b : RayBeam X}
    (e : a.point = b.point) : a = b := by
  have h : a.variance = b.variance := by rw [a.variance_eq, b.variance_eq, e]
  cases a; cases b
  cases e
  cases h
  rfl

private theorem leaf_examiner (v : q.Valid) (air : q.vox.OnAir h x m) (hm : 2 ≤ m.lg)
    {l : m.Leaf} {S₀ : h.Songs p m l} (hs : S₀.Clear) :
    ∃ e : Examiner m (q.vox.wire (h.leafLab R x m l)),
      (∃ A, e.A = q.vox.wire A) ∧
      ∀ S : h.Songs p m l, S.Clear → e.Stamp (q.vox.leaf x S) := by
  let z := q.vox.vibe S₀
  let a := (z.pilotBeam x).scale (m.M ^ 2)
  let b (S : h.Songs p m l) := ((q.vox.vibe S).rowPart x).scale (m.M ^ 2)
  have eq (S : h.Songs p m l) (g : S.Clear) :
      (q.vox.vibe S).voltage x = a.tens (b S) := by
    have he : (q.vox.vibe S).pilotBeam x = z.pilotBeam x := by
      unfold Vibe.pilotBeam
      rw [Vibe.pilot_eq (air.caliber g hs).same]
    unfold Vibe.voltage Vibe.leaf
    rw [he]
    exact beam_eq rfl
  have ve (S : h.Songs p m l) (g : S.Clear) :
      a.variance + (b S).variance = m.peak ^ 2 := by
    change (a.tens (b S)).variance = _
    rw [← eq S g]
    exact (air.caliber g hs).taut.voltage
  have hi : a.variance ≤ m.peak ^ 2 := by
    rw [← ve S₀ hs]
    exact le_add_of_nonneg_right (b S₀).variance_nonneg
  have lo : m.peak ≤ a.variance := by
    have j : (b S₀).variance ≤ 2⁻¹ * m.peak ^ 2 := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le (by norm_num) hm |>.trans (one_div _).le) (sq_nonneg _))
      rw [one_div]
      change (m.M^2)^2 * (z.rowPart x).variance ≤ _
      rw [Vibe.rowPart_variance, Finset.mul_sum]
      exact (air.caliber hs hs).small
    have hp : 2 ≤ m.peak :=
      (le_trans (by simpa [one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)) m.gt.le).trans
        (le_mul_of_one_le_right m.M_pos.le (one_le_pow₀ m.lg_gt.le))
    nlinarith [ve S₀ hs]
  obtain ⟨e, heA, he⟩ := tensor_examiner (B := Lab.pack (h.rowLab R x m l)) v a lo hi
  refine ⟨e, heA, fun S g => ?_⟩
  have h : q.vox.leaf x S = (fun t => (q.vox.score (a.tens (b S))).ge (m.peak ^ 2 + t)) := by
    funext t
    rw [q.vox.leaf_eq x (air.caliber g hs).taut, ← eq S g]
    rfl
  rw [h]
  exact he (b S) (ve S g)

omit [BT.AptAPI] in
private theorem stamp_act {A B : Lab K} {e : Examiner m (q.vox.wire A)}
    {F : ℝ → q.vox.cuts A} (g : Lab.Gate A B) (h : e.Stamp F) :
    (e.push (q.rep.gate g)).Stamp (fun s => q.vox.weave.act g (F s)) := by
  change Examiner.Stamp _ (fun s => (q.rep.fiber.gate g).sub (F s))
  rw [KitRep.fiber_gate]
  exact h.push _

omit [BT.AptAPI] in
private theorem stamp_mul [Subsingleton (Eval C)] {A B : Lab K}
    {e : Examiner m (q.vox.wire A)}
    {F : ℝ → q.vox.cuts A} (G : q.vox.cuts B) (h : e.Stamp F) :
    ((e.tensor (q.vox.wire B)).push (q.rep.tensIso A B)).Stamp
      (fun s => q.vox.weave.mul (F s) G) := by
  change Examiner.Stamp _ (fun s =>
    (q.rep.fiber.tensIso A B).sub ((F s).tensor G))
  rw [KitRep.fiber_tensIso]
  exact (h.tensor G).push _

open Lab

/-- As `examiner`, additionally recording that the pilot itself is on a wire.
Useful for amplified comparisons (see ScoreSpan). -/
theorem Vocalist.Valid.examiner_on_wire (v : q.Valid) (air : q.vox.OnAir h x m) (hm : 2 ≤ m.lg)
    {t : TrimBits} (ht : t.scan = true) {S₀ : h.Songs p m none} (hs : S₀.Clear) :
    ∃ e : Examiner m (q.vox.wire (h.keptLab R x m t)),
      (∃ A, e.A = q.vox.wire A) ∧
      ∀ S : ∀ l, h.Songs p m l, (S none).Clear → e.Stamp (q.vox.chip x t S) := by
  let := v.scalar
  obtain ⟨e, heA, he⟩ := leaf_examiner v air hm hs
  let B := (t.leaves m).erase none
  have j : CatWords {none} B (t.leaves m) := ⟨by simp [B], by
    simp [B, Finset.insert_erase ((t.scanner m).mpr ht)]⟩
  let f := h.leafLab R x m
  let i := (stack.single f none).symm
  let w := stack.merge f j
  refine ⟨((((e.push (q.rep.gate i)).tensor (q.vox.wire (stack f B))).push
    (q.rep.tensIso _ _)).push (q.rep.gate w)), heA, fun S g => ?_⟩
  let L := q.vox.leaf x (S none)
  let z (s) (l) := q.vox.leaf x (S l) (m.fee s l)
  let G := q.vox.weave.tuck (z 0) B
  have eq : q.vox.chip x t S = fun s =>
      q.vox.weave.act w (q.vox.weave.mul (q.vox.weave.act i (L s)) G) := by
    funext s
    change q.vox.weave.tuck (z s) (t.leaves m) = _
    have hz : q.vox.weave.tuck (z s) B = G := by
      apply Weaver.tuck_congr
      intro l hm
      cases l with
      | none => simp [B] at hm
      | some => rfl
    rw [← Weaver.tuck_merge _ _ j, hz, Weaver.tuck_single]
    rfl
  rw [eq]
  exact stamp_act w (stamp_mul G (stamp_act i (he _ g)))

theorem Vocalist.Valid.examiner (v : q.Valid) (air : q.vox.OnAir h x m) (hm : 2 ≤ m.lg)
    {t : TrimBits} (ht : t.scan = true) {S₀ : h.Songs p m none} (hs : S₀.Clear) :
    ∃ e : Examiner m (q.vox.wire (h.keptLab R x m t)),
      ∀ S : ∀ l, h.Songs p m l, (S none).Clear → e.Stamp (q.vox.chip x t S) := by
  obtain ⟨e, _, h⟩ := v.examiner_on_wire air hm ht hs
  exact ⟨e, h⟩

end OAI.NumberTheory.Langlands.LatticeModifications
