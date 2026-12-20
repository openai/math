module

public import OAI.NumberTheory.RankCircuits.Assembly.Price
public import OAI.NumberTheory.RankCircuits.NSA.ShadowPart
public import OAI.NumberTheory.RankCircuits.Square.Stamp

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open NSA Growth
open scoped Topology


open Square

def logBand (x l : ℝ) : Band :=
  if h : 0 < l then ⟨exp x,exp (x+l),exp_pos _,exp_lt_exp.mpr (lt_add_of_pos_right _ h)⟩
  else ⟨1,2,by norm_num,by norm_num⟩

@[internal] def fence (x l : ℝˢ) : HB := ★(logBand x l)

namespace fence

variable {x y l m : ℝˢ}

lemma a (hl : 0 < l) : (fence x l).a = hexp x := by
  standardize with hl
  rw [logBand,dite_eq_left hl]

lemma b (hl : 0 < l) : (fence x l).b = hexp (x+l) := by
  standardize with hl
  rw [logBand,dite_eq_left hl]

lemma ell (hl : 0 < l) : (fence x l).ell = l := by
  standardize with hl
  rw [Band.ell_eq,logBand,dite_eq_left hl]
  simp

lemma subset (hl : 0 < l) (hp : y ≤ x) (hq : x+l ≤ y+m) :
    fence x l ⊆ fence y m := by
  have hm : 0 < m := by trop
  rw [HB.subset,a hm,a hl,b hl,b hm]
  standardize with hp hq
  exact ⟨exp_le_exp.mpr hp,exp_le_exp.mpr hq⟩

lemma scale (hl : 0 < l) :
    (fence x l).scale (hexp y) = fence (x+y) l := by
  standardize with hl
  simp only [logBand,dite_eq_left hl]
  ext
  · rw [Band.a_scale _ (exp_pos _)]
    exact (mul_comm ..).trans (exp_add ..).symm
  · rw [Band.b_scale _ (exp_pos _)]
    simp [exp_add,mul_left_comm,mul_assoc]

lemma apart (hl : 0 < l) (hm : 0 < m)
    (h : ∀ t, x < t ∧ t ≤ x+l → y < t ∧ t ≤ y+m → False) :
    (fence x l).Apart (fence y m) := by
  rw [HB.Apart,b hl,b hm,a hm,a hl]
  have : x+l ≤ y ∨ y+m ≤ x := by trop [h (min (x+l) (y+m))]
  standardize with this
  simpa only [exp_le_exp]

end fence

namespace Strip

variable (q : Strip)

def model (e : ℝ) : Stamp where
  toBand := logBand q.x q.ℓ
  t := if 0 < e then e * q.amp else 1
  t_pos := by split; · exact mul_pos (by assumption) q.amp_pos
              norm_num
  b_le := by
    rw [logBand,dite_eq_left q.pos]
    change exp (q.x+q.ℓ) ≤ 2*exp q.x
    rw [add_comm,exp_add]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    apply (le_log_iff_exp_le (by norm_num)).mp
    linarith [q.short, one_sub_inv_le_log_of_pos (x:=2) (by norm_num)]

@[internal] def slot (ε : ℝˢ) : Slot := ★(q.model ε)

lemma slot_I (ε) : (q.slot ε).I = fence (std q.x) (std q.ℓ) := by standardize; rfl

lemma slot_a (ε) : (q.slot ε).a = std q.s := by
  rw [Slot.a,slot_I,fence.a (show 0 < std q.ℓ from std_strictMono q.pos)]
  standardize; rfl

lemma slot_b (ε) : (q.slot ε).b = std (exp (q.x+q.ℓ)) := by
  rw [Slot.b,slot_I,fence.b (show 0 < std q.ℓ from std_strictMono q.pos)]
  standardize; rfl

lemma slot_ell (ε) : (q.slot ε).ell = std q.ℓ := by
  rw [Slot.ell,slot_I,fence.ell (show 0 < std q.ℓ from std_strictMono q.pos)]

variable {ε : ℝˢ}
lemma slot_t (he : 0 < ε) : (q.slot ε).t = ε*std q.amp := by
  standardize with he
  exact ite_eq_left he


lemma slot_mu (he : 0 < ε) : (q.slot ε).mu = ε*std q.vol := by
  rw [Slot.mu,q.slot_t he,q.slot_ell,vol,std_mul,mul_assoc]

lemma slot_nu (he : 0 < ε) : (q.slot ε).nu = ε*std q.hor := by
  rw [Slot.nu,q.slot_t he,q.slot_a,q.slot_b,hor,invWidth]
  standardize
  ring!

lemma slot_self (he : 0 < ε) : (q.slot ε).self = ε^2*std q.blemish := by
  rw [Slot.self,q.slot_t he,q.slot_nu he,q.slot_ell,blemish]
  standardize
  ring!

lemma slot_good (he : 0 < ε) {G : Scale} (hm : G.Mod ε) (hp : G.Mod ε⁻¹) :
    Slot.Good G (q.slot ε) := by
  have a := q.s_pos
  have t := q.amp_pos
  have p := q.pos
  shadow_part ℝˢ at a
  shadow_part ℝˢ at t
  shadow_part ℝˢ at p
  rw [Slot.Good,Slot.Mod,q.slot_t he,q.slot_a,q.slot_ell]
  trop

end Strip

namespace Layout

variable {I E : Type} (L : Layout I E)

lemma stamps_apart {S} (h : L.Legal S) (ε) (i i') (ne : i ≠ i') :
    ((L.slot i).slot ε).Apart ((L.slot i').slot ε) := by
  rw [Slot.Apart,Strip.slot_I,Strip.slot_I]
  refine fence.apart (show 0 < _ from std_strictMono (L.slot i).pos)
    (show 0 < _ from std_strictMono (L.slot i').pos) ?_
  standardize
  exact fun t hi hj => ne (h.separate _ _ t hi hj)
