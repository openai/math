module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Comb
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Valve
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Climate
public import OAI.NumberTheory.Langlands.EN.PredictionAPI
import OAI.NumberTheory.Langlands.FinLaw.MutualInfo
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Tag
import OAI.NumberTheory.Langlands.PortPiece
import OAI.NumberTheory.Langlands.EN.ReadLine
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.Analysis.Langlands.Growth.Tactic

/-! Rare thermal motion by information bound, hot and (via complement) cold. -/


noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch Real

variable {S : Static} {T : Thermal S} {s : Scale}

lemma supple_of_loss (hm : 1024 ≤ s.M)
    (loss : ∀ {D} (k : D.Gate D), sparse T s D k →
      ∀ {A} (p : Port A D), T.Loss p (p.trans k.port) ≤ 1/s.M^5000) :
    Supple T s := by
  intro A t ht D p k hk
  have d := T.dist_gate k (loss k hk) p t
  unfold portMotion
  rw [← Rack.run_trans]
  change dist (T.tag p t) (T.tag (p.trans k.port) t) ≤ _
  growth [d, hm, ht]

open FinLaw
section
variable {X A B J : Type} (μ : FinLaw X) (p : X → A) (q : X → B)

lemma teaches_entropy (r : X → J)
    (h : ∀ x y, r x = r y → p x = p y → q x = q y) :
    μ.condEntropy q p ≤ μ.entropy r := by
  have e : μ.Refines (fun x => (r x,p x)) (fun x => (q x,p x)) := by
    intro x _ y _ hh
    obtain ⟨a,b⟩ := Prod.mk.inj hh
    exact Prod.ext (h x y a b) b
  exact sub_le_iff_le_add.mpr (e.entropy_le.trans (μ.entropy_pair_le ..))

lemma teaches_cond {b} (h : Teaches b p q) : μ.condEntropy q p ≤ b := by
  obtain ⟨C,_,mark,budget,u⟩ := h
  exact (teaches_entropy μ p q mark u).trans ((μ.entropy_le_log_card _).trans budget)
end

section Fault
open Classical

variable {D : Alphabet} (P : D → Prop)

def crack (x : D) : Option D := if P x then none else some x
def err (x : D) : ℝ := if P x then 0 else 1

lemma expect_err : (unif D).expect (err P) = fault D P := by
  let := Fintype.ofFinite D
  rw [expect_unif, Nat.card_eq_fintype_card]
  unfold fault
  simp [Finset.expect_eq_sum_div_card, err, div_eq_mul_inv, mul_comm]

lemma cracked_none : (unif D).map (crack P) none = 1 - fault D P := by
  rw [map_apply, prob, ← expect_err, ← (unif D).expect_const 1, ← expect_sub]
  apply expect_congr
  intro x _
  by_cases hx : P x <;> simp [Set.indicator, err, crack, hx]

lemma cracked_cost :
    (unif D).entropy (crack P) ≤ fault D P + fault D P * log (Nat.card D) := by
  let μ := unif D
  let z := crack P
  let L := μ.map z
  let w := log (Nat.card D)
  have price (x) (hx : x ∈ μ.support) :
      L.info (z x) ≤ (1 - err P x)*L.info none + err P x*w := by
    by_cases h : P x
    · simp [z, crack, err, h]
    · have r : μ.Refines id z := fun _ _ _ _ e => congrArg z e
      have e := r.info_le hx
      rw [map_id] at e
      simpa [err,h,μ,L,w,info_unif] using e
  rw [entropy_eq]
  refine (μ.expect_mono price).trans ?_
  rw [expect_add, expect_mul_const, expect_sub, expect_mul_const, expect_const, expect_err]
  apply add_le_add _ le_rfl
  have h : L none = _ := cracked_none P
  rw [info, ← h]
  linarith only [self_sub_one_le_mul_log (L.nonneg none),h]

end Fault

variable [EN.ReadingComparisonResults]
variable {C : Climate S} (h : C.Valid) (n : ℝ)
variable {A B D : Alphabet}

lemma spring_dist (hn : 0 ≤ n) (p : Port A D) (q : Port B D) {b}
    (pq : (unif D).condEntropy p.get q.get ≤ b) (qp : (unif D).condEntropy q.get p.get ≤ b) :
    dist ((spring h n).tag p 1) ((spring h n).tag q 1) ^ 2 ≤ 4 * (spring h n).rate * b := by
  let := h.cone
  have hp : (p.piece : D → A) = p.get := funext p.piece_apply
  have hq : (q.piece : D → B) = q.get := funext q.piece_apply
  have k := EN.dist_tag_le h.hasRate p.piece q.piece
  rw [hp,hq,one_mul,one_mul] at k
  have bn := (condEntropy_nonneg ..).trans pq
  have d : dist (EN.tag C.G p.piece) (EN.tag C.G q.piece) ≤ 2 * √b :=
    k.trans (by rw [two_mul]; gcongr)
  have nn : 0 ≤ 1/√n := by positivity
  rw [spring_tag,spring_tag,h.tag_eq,h.tag_eq,h.dist_embed,← EN.dilate_tag _ _ nn,
    ← EN.dilate_tag _ _ nn, dist_dilate _ _ nn]
  refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left d nn) 2).trans ?_
  rw [mul_pow,mul_pow,div_pow,one_pow,sq_sqrt hn,sq_sqrt bn,spring_rate h n hn]
  exact le_of_eq (by ring)

public lemma spring_bound (hn : 0 ≤ n) : (spring h n).Bound :=
  fun {_ _ _} _ _ _ hp hq => spring_dist h n hn _ _
    (teaches_cond _ _ _ hq) (teaches_cond _ _ _ hp)

open Classical in
lemma spring_gate_loss (hn : 0 ≤ n) (k : D.Gate D) (p : Port A D) :
    (spring h n).Loss p (p.trans k.port) ≤
      2 * fault D (fun x => k x = x) * ((spring h n).rate + (spring h n).mass D) := by
  let P x := k x = x
  let q := p.trans k.port
  have agree {x} (hx : P x) : q.get x = p.get x := congrArg p.get (by
    change k.symm x = x
    exact (congrArg k.symm hx).symm.trans (k.symm_apply_apply x))
  have iff (x y) (e : crack P x = crack P y) :
      p.get x = p.get y ↔ q.get x = q.get y := by
    by_cases hx : P x <;> by_cases hy : P y <;> simp only [crack,hx,hy,ite_true,ite_false] at e
    · rw [agree hx, agree hy]
    · contradiction
    · contradiction
    · simp [Option.some.inj e]
  have d := spring_dist h n hn p q
    ((teaches_entropy _ _ _ _ fun x y e => (iff x y e).mpr).trans (cracked_cost P))
    ((teaches_entropy _ _ _ _ fun x y e => (iff x y e).mp).trans (cracked_cost P))
  rw [Thermal.loss_dist_eq] at d
  change (spring h n).Loss p q ≤ 2*fault D P*_
  unfold Thermal.mass
  linarith only [d]

public lemma spring_supple (hm : 1024 ≤ s.M) (hn : 1 ≤ n) : Supple (spring h n) s := by
  have hn' := zero_le_one.trans hn
  apply supple_of_loss hm
  intro D k hk A p
  apply (spring_gate_loss h n hn' k p).trans
  growth [hm, hn, hk.1, hk.2, spring_rate h n hn', (spring h n).mass_nonneg D]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
