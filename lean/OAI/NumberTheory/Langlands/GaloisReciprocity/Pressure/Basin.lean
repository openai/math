module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Fare
public import OAI.NumberTheory.Langlands.GField.RvContact
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.LExt.LocalBasic
import OAI.NumberTheory.Langlands.Ram.InertiaCard
import OAI.NumberTheory.Langlands.FinPlace.ContactBasic

/-!
# The local basin attached to a prime at the chosen fold stage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure


open Annuli
open scoped Classical
variable {p : Nat.Primes} {F : GField}

abbrev basin (F : GField) (α : Localizer p) : LExt p := F.rvExt α
abbrev shore (F : GField) (p : Nat.Primes) : LExt p :=
  basin F (ClosureHom.of (algebraMap ℚ ℚ_[p.val]))

lemma shore_eq (F : GField) (α : Localizer p) : shore F p = basin F α :=
  F.rvExt_eq ..

lemma At.visible {α : Localizer p} {v : FinPlace F} (h : At α v) :
    v = F.visible α :=
  Place.finite.inj (Place.ext fun x => (h.value x).symm.trans (F.norm_localEmb α x))

section
variable {p : ℕ} [Fact p.Prime] (K : LExt p)

lemma cut_zero : cut p 0 = AbsGal.inertia ℚ_[p] := AbsGal.upperPlus_of_neg _ (by norm_num)

lemma tail_zero : K.tail 0 = Ram.inertia ℚ_[p] K :=
  Ram.upperPlus_of_neg _ _ (by norm_num)

lemma card_tail_zero : Nat.card (K.tail 0) = ramIndex ℚ_[p] K :=
  by rw [tail_zero]; exact Ram.card_inertia ℚ_[p] K

lemma left_one : K.left 1 = K.tail 0 := by
  simp only [tail_zero, LExt.left,sub_self,Ram.upper_zero]

end


namespace basin
variable (F) (α : Localizer p)

abbrev bank : FinPlace F := F.visible α
abbrev inc : (basin F α).G →* F.G := F.rvInc α

lemma inc_inj : Function.Injective (inc F α) := F.rvInc_injective α

lemma bank_eq : (bank F α).p = p := F.p_visible α
lemma local_eq (w : Gp p) :
    inc F α ((basin F α).proj w) = F.localProj α w := F.rvInc_restrict α w

lemma contact (g) : (bank F α).inertiaNum (inc F α g) = (basin F α).contact g :=
  F.inertiaNum_rvInc α g

lemma diff_bank : (basin F α).diff = pdiff (bank F α) / logPrime p := by
  let := Fintype.ofFinite F.G
  let := Fintype.ofFinite (basin F α).G
  rw [eq_div_iff (show logPrime p ≠ 0 from (logP_pos p).ne'),
    LExt.diff,pdiff,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,Finset.sum_mul]
  refine Fintype.sum_of_injective (inc F α) (inc_inj ..) _ _ ?_ ?_
  · intro g hg
    apply FinPlace.contact_eq_zero
    intro h
    apply hg
    change g ∈ (F.rvInc α).range
    rw [F.rvInc_range]
    exact (bank F α).inertia_le_decomp ℚ h
  · intro g
    rw [FinPlace.contact_eq, contact,bank_eq,mul_comm]

lemma diff {v : FinPlace F} (h : v.p = p) :
    (basin F α).diff = pdiff v / logPrime p := by
  obtain ⟨β,e⟩ := F.exists_visible v (congrArg Subtype.val h)
  rw [← shore_eq,shore_eq F β,diff_bank]
  unfold bank
  rw [e]

variable [LExt.Theory p]

lemma inertia :
    ((basin F α).tail 0).map (inc F α) = (bank F α).inertia ℚ := by
  rw [← LExt.proj_cut,cut_zero,Subgroup.map_map]
  have e : (inc F α).comp (basin F α).proj = F.localProj α :=
    DFunLike.ext _ _ (local_eq F α)
  rw [e]
  exact F.map_localProj α

lemma idx_eq :
    (bank F α).ramIdx ℚ = ramIndex ℚ_[p.val] (basin F α) := by
  rw [← FinPlace.card_inertia, ← inertia,
    Subgroup.card_map_of_injective (inc_inj ..), card_tail_zero]


end basin

namespace Leaf

open basin ArithmeticIntersections.Price
variable {Z : Type} (α : Localizer p) (a b : Leaf F Z)

/-- Belong to the same branch. -/
def Related : Prop := Orbit (bank F α) a.point b.point

def rot := b.g⁻¹ * a.g

def turn : (basin F α).G :=
  Function.invFun (inc F α) (rot a b)

lemma turn_of {g} (h : inc F α g = rot a b) : turn α a b = g :=
  (congrArg _ h.symm).trans (Function.leftInverse_invFun (inc_inj ..) g)

@[simp] lemma turn_self : turn α a a = 1 := turn_of α a a (by simp [rot])

lemma Related.refl : a.Related α a := Orbit.refl ..

lemma d_comm (v : FinPlace F) : d v a b = d v b a := contact_comm ..

variable {a b α} {c : Leaf F Z}

lemma d_off (h : ¬a.Related α b) : d (bank F α) a b = 0 := contact_off h

lemma related_iff (hx : a.x = b.x) :
    a.Related α b ↔ rot a b ∈ (bank F α).inertia ℚ := by
  rw [Related,show Orbit _ _ _ ↔ _ from (Iff.intro Orbit.symm Orbit.symm),
    orbit_iff_matched (i := 0), matched_zero]
  · rfl
  · simp [point,hx]

lemma related_local {w} (hw : w ∈ AbsGal.inertia ℚ_[p.val])
    (he : F.localProj α w = rot a b) (hx : a.x = b.x) : a.Related α b := by
  rw [related_iff hx,← he]
  exact F.localProj_inertia α hw


namespace Related

variable (h : a.Related α b)
include h

lemma symm : b.Related α a := Orbit.symm h

lemma trans (h' : b.Related α c) : a.Related α c := Orbit.trans h h'

lemma step : ∃ j : ℤ, b.x = a.x + j * logPrime p ∧ Matched (bank F α) j a.g b.g := by
  obtain ⟨j,hj,hm⟩ := h
  rw [bank_eq] at hj
  exact ⟨j,hj,hm⟩

lemma forward (hx : a.x < b.x) :
    ∃ j : ℕ, 0 < j ∧ b.x = a.x + j * logPrime p ∧ Matched (bank F α) j a.g b.g := by
  obtain ⟨j,hj,hm⟩ := h.step
  rw [hj,lt_add_iff_pos_right, mul_pos_iff_of_pos_right (show 0 < logPrime p from logP_pos p)] at hx
  have hp : 0 < j := by exact_mod_cast hx
  refine ⟨j.toNat, by omega,?_,by rwa [Int.toNat_of_nonneg hp.le]⟩
  rwa [← Int.cast_natCast,Int.toNat_of_nonneg hp.le]

lemma lift {j : ℤ} (hx : b.x = a.x + j * logPrime p) :
    ∃ w, (AbsGal.degree ℚ_[p.val] w).toAdd = -(j : ZHat) ∧ F.localProj α w = rot a b := by
  have e : b.point.1.toAdd = a.point.1.toAdd + j * logPrime (bank F α).p := by rw [bank_eq];exact hx
  obtain ⟨w,hw,he⟩ := (F.isFrobPow_visible α _ (-j)).mp (matched_iff_frobPow.mp
    ((orbit_iff_matched e).mp h).symm)
  exact ⟨w,by simp [hw],he⟩

lemma inc_turn : inc F α (turn α a b) = rot a b := by
  obtain ⟨_,h₁,_⟩ := h.step
  obtain ⟨w,_,hw⟩ := h.lift h₁
  rw [← local_eq] at hw
  rwa [turn_of _ _ _ hw]

lemma turn_trans (h' : b.Related α c) :
    turn α a c = turn α b c * turn α a b :=
  inc_inj F α (by rw [map_mul,h.inc_turn,h'.inc_turn,(h.trans h').inc_turn];simp [rot,mul_assoc])

lemma turn_inv : turn α b a = (turn α a b)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← h.turn_trans h.symm, turn_self])

lemma turn_ne (hne : a.g ≠ b.g) : turn α a b ≠ 1 := by
  intro e
  have he := h.inc_turn
  rw [e,map_one,rot] at he
  exact hne (inv_mul_eq_one.mp he.symm).symm

variable [LExt.Theory p]

lemma tail (hx : a.x = b.x) : turn α a b ∈ (basin F α).tail 0 := by
  have hi := (related_iff hx).mp h
  rw [← inertia] at hi
  obtain ⟨g,hg,he⟩ := hi
  rwa [turn_of _ _ _ he]

omit [LExt.Theory p] in
lemma d_eq (hx : a.x = b.x) :
    d (bank F α) a b = scale p a.x * (basin F α).contact (turn α a b) := by
  have e : a.point.1.toAdd = b.point.1.toAdd + (↑(0:ℤ):ℝ) * logPrime (bank F α).p := by
    simp [point,hx]
  rw [d_comm,d,contact_eq e,((orbit_iff_matched e).mp h.symm).coeff_zero]
  change Real.exp b.x * (_ * (bank F α).inertiaNum (rot a b)) = _
  rw [← h.inc_turn,basin.contact,bank_eq,hx,scale,← mul_assoc]
  rfl

lemma d_lt (hx : a.x < b.x) :
    d (bank F α) a b = scale p a.x * (basin F α).ht 1 := by
  obtain ⟨j,hp,hj,hm⟩ := h.forward hx
  have e : b.point.1.toAdd = a.point.1.toAdd + (↑(j:ℤ):ℝ) * logPrime (bank F α).p := by
    rw [bank_eq,Int.cast_natCast]; exact hj
  rw [d,contact_eq e]
  change Real.exp a.x * coeff _ _ a.g b.g = _
  rw [hm.coeff_pos_shift (by positivity), bank_eq,idx_eq,LExt.ht,Ram.height_one]
  unfold scale logPrime
  ring

end Related
end Leaf

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
