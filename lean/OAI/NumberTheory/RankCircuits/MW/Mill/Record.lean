/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Mill.Length

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj
set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {G : Scale}
open Tally Book Book.Label IPred
variable {κC : HX.Sig G} {C : HX G κC} {B : Book C} {X : C.Obj}

namespace Mill

open scoped Bounds
set_option linter.unusedSectionVars false

variable (z : Mill B X)

/-- Contribution per ordered pair to half the quadratic, using a schedule. -/
def pairPart (i k : z.I) :=
  z.pastCharge i k * B.kol (z.refCut k) (z.refCut i)
@[legal] theorem legal_pairPart : Legal z.pairPart := by unfold pairPart; legal

/-- Record interaction minus cost. -/
def chi :=
  z.M * avg (fun i => z.a.d (z.A i)) +
    z.M^2 / 2 * avg (fun i => avg (fun k => z.pair i k * B.kol (z.refCut i) (z.refCut k)))

variable [z.Good]

theorem chi_size : z.chi ≺ₐ[z.b] z.p := by
  have b : avg (fun i => avg (fun k => z.pair i k * B.kol (z.refCut i) (z.refCut k))) ≼ₐ[z.b] 1 :=
    avg_grow (fun i => avg_grow (fun k => by trop [z.kol_bounds (z.refCut i) (z.refCut k)]))
  unfold chi
  trop only [avg_much (fun i : z.I => Good.A_cost i), b]

theorem parts (i k) :
    z.pairPart i k + z.pairPart k i = z.pair i k * B.kol (z.refCut i) (z.refCut k) := by
  classical
  unfold pairPart pastCharge kol
  rw [Good.pair_symm k i, sup_comm (z.refCut k)]
  by_cases h : i = k
  · subst k; simp [Good.pair_self]
  · rw [past_total h]
    split <;> simp [*]


theorem avg_avg {I J : NSA.Obj.{0}} [HFinite I] [Nonempty I] [HFinite J] [Nonempty J] [Testable I] [Testable J]
    (f : I → J → G.R) (hf : Legal f := by legal) :
    avg (fun i => avg (f i)) = avg (fun j => avg (fun i => f i j)) := by
  focus_sum +swap
  intro; rfl

theorem chi_past :
    z.chi = z.M * avg (fun i => z.a.d (z.A i) + z.M * avg (z.pairPart i)) := by
  unfold chi
  have h : avg (fun i => avg (z.pairPart i)) * 2 =
      avg (fun i => avg (fun k => z.pair i k * B.kol (z.refCut i) (z.refCut k))) := by
    rw [mul_two]
    nth_rw 2 [avg_avg z.pairPart]
    focus_sum; intro i; focus_sum
    exact z.parts i
  rw [← h]; tally_cash only

theorem past_size (i k) : z.pastCharge i k ≼ₐ[z.b] 1 := by
  unfold pastCharge; split <;> trop

theorem cheap_pass {D} (d : z.s.Cheap D) (i α) : (z.label i).Cheap (z.pass D i α) :=
  (z.source.cut (Good.expand i).solid (Good.record i _) (z.cheap_run d (past i) α) (z.label_A i)).2


theorem record_fee (i k : z.I) (e) (V Y)
    (drop : (z.label i).Drop e (z.pastCharge i k / z.T))
    (v : (z.label i).Cheap V) (y : (z.label i).Cheap Y)
    (ko : k ∈ past i →
      B.kol V (z.A i) =ₐ[z.b] B.kol (z.refCut k) (z.refCut i)) :
    z.pairPart i k - z.pastCharge i k * (1 - B.len Y) ≤ₐ[z.b]
      z.T * ((z.label i).pen e V Y - (z.label i).pen e V (z.A i)) := by
  have pen_top := drop.pen_cost v drop.solid.top le_top
  have pen_pass := drop.lip V drop.solid.top y
  have pen_start := drop.discount v (z.label_A i)
  rw [Good.len z] at pen_top
  rw [leak_inf, top_inf_eq, Good.len z] at pen_pass
  rw [leak_sup, sup_comm] at pen_start
  have a : (z.pastCharge i k * B.kol V (z.A i) - z.pastCharge i k * (1 - B.len Y)) / z.T ≤ₐ[B.r]
      (z.label i).pen e V Y - (z.label i).pen e V (z.A i) := by
    unfold kol; trop +ring only [pen_top, pen_pass, pen_start]
  have b : z.pairPart i k =ₐ[z.b] z.pastCharge i k * B.kol V (z.A i) := by
    unfold pairPart
    by_cases h : k ∈ past i
    · trop +ring only [ko h,z.past_size i k,
        z.pastCharge i k * (B.kol V (z.A i) - B.kol (z.refCut k) (z.refCut i))]
    · simp [pastCharge,h]; trop only

  have c := a.mul_left_nonneg z.T_pos.le (by trop)
  rw [mul_div_cancel₀ _ z.T_pos.ne'] at c
  trop only [b,c]


theorem mass_T (f : z.I → G.R) (hf : Legal f := by legal) :
    Scale.sum f = z.M * avg (fun k => z.T * f k) := by
  rw [← z.mass' (fun k => z.T * f k)]
  focus_sum; intro; cash only

theorem record_cost (i : z.I) (Y : X.Sub) :
    (z.label i).d Y - (z.label i).d (z.A i) ≤ₐ[B.r]
      z.p * (z.r i * (1 - B.len (z.A i))) - z.a.d (z.A i) := by
  have h := (Good.expand i).bounds Y
  rw [Good.len z] at h
  trop +ring only [h,Good.d_upper (z:=z) Y,(Good.expand i).twist (z.label_A i)]

theorem record_step (i : z.I) (α : z.Ω) :
    z.s.d (z.run ⊤ (past i) α) - z.s.d (z.run ⊤ (plus i (past i)) α)
    ≤ₐ[z.b]
    z.p * (z.r i * (1 - B.len (z.A i))) - z.a.d (z.A i) -
    z.M * (avg (z.pairPart i) - avg (z.pastCharge i) * (1 - B.len (z.pass ⊤ i α))) := by
  obtain ⟨e,V,le',lv,batch,h⟩ := Good.fence i α
  let Y := z.pass ⊤ i α
  let D := z.run ⊤ (past i) α
  have y : (z.label i).Cheap Y := z.cheap_pass z.source.top i α
  let f := fun k =>
    (z.label i).pen (e k) (V k) Y - (z.label i).pen (e k) (V k) (z.A i)
  have step :
      z.s.d (z.run ⊤ (past i) α) - z.s.d (z.run ⊤ (plus i (past i)) α) ≤ₐ[B.r]
      (z.label i).d Y - (z.label i).d (z.A i) - Scale.sum f := by
    rw [z.run_more]
    exact Batch.step z.I_mod batch (Good.record i _) D _ V y
      (fun k => (h k).2.2.2 D (fun hk => z.run_image _ _ _ _ hk))
  have fees : z.M * (avg (z.pairPart i) - avg (z.pastCharge i) * (1 - B.len Y))
      ≤ₐ[z.b] Scale.sum f := by
    have lf : Legal f := by unfold f; legal
    rw [z.mass_T f]
    refine AlmostLE.mul_left_nonneg ?_ z.M_pos.le Good.M_mod
    focus_sum
    intro k
    exact z.record_fee i k _ _ Y (h k).1 (h k).2.1 y (h k).2.2.1
  change _ ≤ₐ[z.b] _ - z.M * (_ - _ * (1 - B.len Y))
  trop only [step,z.record_cost i Y,fees]


theorem record_delta (i : z.I) :
    z.delta z.s.d ⊤ i ≤ₐ[z.b]
      z.p * (z.r i * (1 - B.len (z.A i))) -
      (z.a.d (z.A i) + z.M * avg (z.pairPart i)) := by
  have h : z.delta z.s.d ⊤ i ≤ₐ[z.b]
      z.p * (z.r i * (1 - B.len (z.A i))) - z.a.d (z.A i) -
      z.M * (avg (z.pairPart i) - avg (z.pastCharge i) *
        avg (fun α => 1 - B.len (z.pass ⊤ i α))) := by
    unfold delta
    focus_sum
    exact z.record_step i
  trop +ring only [h,z.pass_full i,avg_grow (z.past_size i),
    z.M * (avg (z.pastCharge i) * avg (fun α => 1 - B.len (z.pass ⊤ i α)))]


theorem F_top : z.chi ≤ₐ[z.b] z.F ⊤ := by
  have grade : z.M * avg (z.delta z.s.d ⊤) ≤ₐ[z.b]
      z.M * (z.p * avg (fun i => z.r i * (1 - B.len (z.A i))) -
        avg (fun i => z.a.d (z.A i) + z.M * avg (z.pairPart i))) := by
    refine AlmostLE.mul_left_nonneg ?_ z.M_pos.le Good.M_mod
    focus_sum
    exact z.record_delta
  rw [← z.record_sum z.s.d, sub_div] at grade
  have e : z.corr ⊤ / z.T ≤ₐ[z.b] 0 := by
    trop only [div_le_div_of_nonneg_right (z.corr_le ⊤) z.T_pos.le]
  rw [F, focus_top, R, sub_div]
  trop +ring only [grade, e, Good.s_top (z:=z),
    z.bid_top.mul_left (Good.p_mod (z:=z)), z.chi_past]

end Mill
end OAI.NumberTheory.RankCircuits.MW
