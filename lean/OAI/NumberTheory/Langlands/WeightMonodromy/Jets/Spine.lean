module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Results
public import OAI.NumberTheory.Langlands.WeightMonodromy.Mesh.Sketch
public import OAI.ArithmeticGeometry.Langlands.AinfOrder.Digits
public import OAI.NumberTheory.Langlands.FinPlace.RowSource
import OAI.ArithmeticGeometry.Langlands.AinfContact
import OAI.NumberTheory.Langlands.FinPlace.PhaseValid

/-!
# Folded row expenses

Each maximal ideal in integral label Witt coefficients has a row.
Divisibility modulo a scale can be proved on individual rows.
On a row, two distinct letters have a contact, computed here in
logarithmic units. In addition to static letters we have the vertical one
(vertical prime digit on that row). A surplus in number of letters and
a lower bound on contacts result in division to a certain depth.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jets

open Mesh _root_.NumberField ArithmeticGeometry.Langlands.AinfOrder

/-- Atoms on any row. Vertical = none; others given by tags on that row. -/
abbrev Stick (G : Type) := Option (Tag G)

namespace Site

open ArithmeticGeometry.Langlands

variable {q : Nat.Primes} [Fact q.val.Prime] {K : GField} (w : Site K q)

abbrev P := w.place.phaseData

lemma log : w.P.L = L q := by
  rw [P, w.place.phaseData_L, w.over]
  rfl

lemma valid : w.P.Valid := w.place.phaseData_valid

lemma e_pos : 0 < (w.P.e:ℝ) := by exact_mod_cast w.valid.e_pos

abbrev Row := w.place.Row

abbrev seat (a : Tag K.G) : w.Row := row w.P a

def On (r : w.Row) : Stick K.G → Prop
  | none => True
  | some a => w.seat a = r

/-- Vertical expense per static letter at its own radius. -/
def fee := L q / w.P.e

lemma fee_pos : 0 < w.fee := div_pos (L_pos q) w.e_pos

/-- Contact in log units at folded radius. For distinct sticks on the same row. -/
def touch : Stick K.G → Stick K.G → ℝ
  | none, none => 0
  | some a, none | none, some a => q.val ^ a.1 * w.fee
  | some a, some b =>
    if a.1 = b.1 then q.val ^ a.1 * w.P.contact a.2 b.2
    else (q.val:ℝ) ^ min a.1 b.1 * w.fee

lemma touch_comm (a b) : w.touch a b = w.touch b a := by
  cases a <;> cases b <;> try rfl
  rw [touch,touch]
  split <;> split
  · rw [w.valid.contact_symm]; congr 2
  · omega
  · omega
  · rw [min_comm]

/-- Representative embedding. -/
def bend (r : w.Row) := twistEmb w.emb r.rep

def Table (r : w.Row) := sheet q (w.bend r) 0

/-- Vertical scalar. -/
def bar (r : w.Row) := AinfOrder.digit q (w.Table r)

/-- Stick scalar. -/
def stick (r : w.Row) : Stick K.G → AinfOrder q K
  | none => w.bar r
  | some a => letter w.emb a

private lemma placeNorm : PlaceNorm w.place w.emb := w.norm

lemma uniform (r : w.Row) : ∃ π, Uniform (w.bend r) π w.P.e :=
  w.placeNorm.uniform_conj r.rep

variable [BoxBranchAPI]

lemma digitAt (r : w.Row) : DigitAt (w.bend r) 0 w.P.e (w.bar r) :=
  let ⟨_,h⟩ := w.uniform r; digitAt_digit h 0

def tableOf (a : Tag K.G) := sheet q (twistEmb w.emb a.2) (-a.1)

lemma table_eq_table (a b) :
    w.tableOf a = w.tableOf b ↔ w.seat a = w.seat b :=
  w.placeNorm.sheet_iff ..

lemma table_eq (a r) : w.tableOf a = w.Table r ↔ w.seat a = r := by
  simpa only [FinPlace.Row.row_rep,zpow_zero,Equiv.Perm.one_apply] using!
    w.placeNorm.sheet_iff a.2 r.rep (-a.1) 0

lemma cover (I : Ideal (AinfOrder q K)) (hI : I.IsMaximal) :
    ∃ r, (I : Set _) = w.Table r := by
  obtain ⟨σ,h⟩ := BoxBranchAPI.cover I hI (-0)
  obtain ⟨g,rfl⟩ := (Fσ_bijective w.emb).2 σ
  exact ⟨_, h.trans ((w.table_eq (0,g) _).mpr rfl)⟩

lemma tag_off {a b} (h : w.seat a ≠ w.seat b) :
    BoxMatch q (letter w.emb a) (letter w.emb b) 0 :=
  (BoxBranchAPI.branch _ _).match_diff (mt (w.table_eq_table _ _).mp h)

lemma tag_unit {a r} (h : w.seat a ≠ r) :
    ‖eval q (w.bend r) 0 (letter w.emb a)‖ = 1 := by
  have b := BoxBranchAPI.branch (w.bend r) 0
  simpa using! (b.match_iff ..).mp (b.match_diff (Ne.symm (mt (w.table_eq a r).mp h)))

lemma stick_letter (r a) : BoxLetter q (w.stick r a) := by
  cases a
  · exact (w.digitAt r).letter
  · exact (BoxBranchAPI.branch _ _).letter

lemma digit_touch {a r} (h : w.seat a = r) :
    ∃ d, BoxMatch q (letter w.emb a) (w.bar r) d ∧
      (d:ℝ)*L q = w.touch (some a) none := by
  refine ⟨_, ((w.digitAt r).transfer ((w.table_eq a r).mpr h).symm).matchBranch, ?_⟩
  rw [touch,neg_neg,fee]
  push_cast
  ring

lemma tag_touch {a b} (h : w.seat a = w.seat b) (ne : a ≠ b) :
    ∃ d, BoxMatch q (letter w.emb a) (letter w.emb b) d ∧
      (d:ℝ)*L q = w.touch (some a) (some b) := by
  rw [touch,letter,letter]
  split
  next e =>
    rw [e]
    obtain ⟨d,m,c⟩ := w.placeNorm.match_contact (fun g => ne (Prod.ext e g)) (-b.1)
    rw [neg_neg] at c
    exact ⟨d,m,c⟩
  next e =>
    obtain ⟨_,u⟩ := w.placeNorm.uniform_conj a.2
    refine ⟨_, (BoxBranchAPI.sheet u _).match_diff_index
      ((w.table_eq_table _ _).mpr h) (mt neg_inj.mp e), ?_⟩
    rw [fee,neg_neg,neg_neg]
    push_cast
    change min ((q.val:ℝ)^a.1) ((q.val:ℝ)^b.1) / w.P.e * L q = _
    rw [← (show Monotone (fun i : ℤ => (q.val:ℝ)^i)
      from fun _ _ => zpow_le_zpow_right₀ (one_lt q).le).map_min]
    ring

lemma stick_touch {r a b} (ha : w.On r a) (hb : w.On r b) (ne : a ≠ b) :
    ∃ d, BoxMatch q (w.stick r a) (w.stick r b) d ∧ (d:ℝ)*L q = w.touch a b := by
  cases a <;> cases b
  · contradiction
  · obtain ⟨d,m,c⟩ := w.digit_touch hb
    exact ⟨d, m.symm (w.stick_letter r (some _)) (w.stick_letter r none), c⟩
  · exact w.digit_touch ha
  · exact w.tag_touch ((show _ = r from ha).trans (show _ = r from hb).symm)
      (fun e => ne (congrArg _ e))

local notation "T" => AinfOrder q K

/-- The source letters divide target modulo this scale. -/
def Divides (s : ℝ) (x y : T) (d : ℝ) : Prop :=
  ∀ u : ℚ, 0 ≤ u → (u:ℝ)*L q*Real.exp s ≤ d → y ∈ boxSlice q x u

lemma divides_stick {r a b s d} (ha : w.On r a) (hb : w.On r b)
    (h : a ≠ b → d ≤ w.touch a b * Real.exp s) :
    Divides s (w.stick r a) (w.stick r b) d := by
  intro u _ e
  by_cases ne : a = b
  · subst b; exact boxSlice_left q _ u
  obtain ⟨v,m,c⟩ := w.stick_touch ha hb ne
  apply m.mem_of_le
  have := le_of_mul_le_mul_right (e.trans (h ne)) (Real.exp_pos s)
  rw [← c] at this
  exact_mod_cast le_of_mul_le_mul_right this (L_pos q)

section
omit [BoxBranchAPI]

variable {s c d : ℝ} {x y z : AinfOrder (q:ℕ) K}

lemma Divides.of_unit (h : IsUnit x) : Divides s x y d :=
  fun u _ _ => Ideal.mem_of_dvd _ (h.dvd) (boxSlice_left q _ u)

lemma Divides.of_one : Divides s 1 y d := of_unit isUnit_one

lemma Divides.dvd_right (h : Divides s x y d) (le : y ∣ z) : Divides s x z d :=
  fun _ hu e => Ideal.mem_of_dvd _ le (h _ hu e)

lemma Divides.nonpos (hd : d ≤ 0) : Divides s x y d := by
  intro u _ e
  have hu : u ≤ 0 := by
    by_contra! g
    exact (mul_pos (mul_pos (by exact_mod_cast g) (L_pos q)) (Real.exp_pos s)).not_ge
      (e.trans hd)
  rw [boxSlice_of_nonpos _ _ hu]
  trivial

lemma divides_prod (v w : Multiset (AinfOrder q K)) (hc : 0 ≤ c)
    (h : ∀ x ∈ v, ∀ y ∈ w, Divides s x y c)
    (hd : d ≤ (w.card + 1 - (v.card:ℝ)) * c) :
    Divides s v.prod w.prod d := by
  rcases le_or_gt d 0 with e | e
  · exact .nonpos e
  intro u hu he
  let m : ℚ := w.card + 1 - v.card
  have m_eq : (m:ℝ) = w.card + 1 - (v.card:ℝ) := by simp [m]
  have mp : 0 < m := by
    rw [← m_eq] at hd
    exact_mod_cast pos_of_mul_pos_left (e.trans_le hd) hc
  have hc' : ((u/m : ℚ):ℝ) * L q * Real.exp s ≤ c := by
    rw [Rat.cast_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_le_iff₀ (by exact_mod_cast mp : 0 < (m:ℝ)), m_eq, mul_comm c]
    exact he.trans hd
  rw [← Multiset.prod_toList w, ← Multiset.prod_toList v]
  apply boxPair_lower _ _ (div_nonneg hu mp.le)
  · simpa using fun x hx y hy => h x hx y hy (u/m) (by positivity) hc'
  · simp only [Multiset.length_toList]
    exact (mul_div_cancel₀ u mp.ne').symm.le

end

/-- Stick product. -/
def trunk (r : w.Row) (v : Multiset (Stick K.G)) := (v.map (w.stick r)).prod

/-- Stick list on the given row. -/
def bundle (v : Tags K.G) (d : ℕ) (r : w.Row) :=
  (lane w.P v r).map some + Multiset.replicate (w.P.e*d) none

section
omit [BoxBranchAPI]
lemma bundle_card (v d r) :
    (w.bundle v d r).card = (lane w.P v r).card + w.P.e*d := by simp [bundle]

lemma bundle_some (v d r a) :
    some a ∈ w.bundle v d r ↔ a ∈ v ∧ w.seat a = r := by
  simp [bundle,mem_lane,seat,Multiset.mem_replicate]

lemma bundle_none (v d r) : none ∈ w.bundle v d r ↔ d ≠ 0 := by
  have he : w.place.ramIdx ℚ ≠ 0 := w.valid.e_pos.ne'
  simp [bundle,Multiset.mem_replicate,he]

lemma bundle_on (v d r a) (h : a ∈ w.bundle v d r) : w.On r a := by
  cases a
  · trivial
  · exact ((w.bundle_some ..).mp h).2
end


lemma divides_trunk {s c d : ℝ} (r) (v b : Multiset (Stick K.G)) (hc : 0 ≤ c)
    (hv : ∀ a ∈ v, w.On r a) (hb : ∀ a ∈ b, w.On r a)
    (h : ∀ a ∈ v, ∀ l ∈ b, a ≠ l → c ≤ w.touch a l * Real.exp s)
    (hd : v ≠ 0 → d ≤ (b.card + 1 - (v.card:ℝ)) * c) :
    Divides s (w.trunk r v) (w.trunk r b) d := by
  by_cases e : v = 0
  · subst v; rw [trunk,Multiset.map_zero,Multiset.prod_zero]; exact .of_one
  refine divides_prod _ _ hc ?_ (by simpa using hd e)
  intro _ hx _ hy
  obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨l,hl,rfl⟩ := Multiset.mem_map.mp hy
  exact w.divides_stick (hv a ha) (hb l hl) (h a ha l hl)

/-- Tail is a unit along this row. -/
def Tail (r : w.Row) (x y : T) : Prop :=
  ∃ z, y = x * z ∧ ‖eval q (w.bend r) 0 z‖ = 1

namespace Tail
omit [BoxBranchAPI]

variable {w} {r : w.Row} {x y a b : AinfOrder q K}

lemma refl (x : T) : w.Tail r x x := ⟨1,by simp⟩

lemma dvd (h : w.Tail r x y) : x ∣ y :=
  let ⟨_,e,_⟩ := h; ⟨_,e⟩

lemma mul (h : w.Tail r x y) (g : w.Tail r a b) : w.Tail r (x*a) (y*b) := by
  obtain ⟨u,rfl,hu⟩ := h
  obtain ⟨v,rfl,hv⟩ := g
  exact ⟨u*v, mul_mul_mul_comm .., by simp [hu,hv]⟩

lemma pow (h : w.Tail r x y) (n : ℕ) : w.Tail r (x^n) (y^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact .refl _
  | succ _ ih => rw [pow_succ,pow_succ]; exact ih.mul h

end Tail

lemma tail_digit (r : w.Row) :
    w.Tail r (w.bar r ^ w.P.e) (q.val : T) := by
  have b := BoxBranchAPI.branch (w.bend r) 0
  have d := w.digitAt r
  have hq : ‖eval q (w.bend r) 0 q.val‖ = pRad q 1 := by
    simpa using (b.match_iff ..).mp b.match_p
  have hd : ‖eval q (w.bend r) 0 (w.bar r ^ w.P.e)‖ = pRad q 1 := by
    simpa only [neg_zero,zpow_zero,← mul_div_assoc,mul_one,
        div_self (by exact_mod_cast w.valid.e_pos.ne' : (w.P.e:ℚ) ≠ 0),
        Rat.cast_one] using (b.match_iff ..).mp (d.matchBranch.pow w.P.e)
  have dvd : w.bar r ^ w.P.e ∣ (q.val : T) := by
    rw [← map_natCast (algebraMap (𝓞 K) _), d.dvd, ← eval_right q (w.bend r) 0,
      map_natCast,hq,div_self w.e_pos.ne']
  obtain ⟨z,hz⟩ := dvd
  refine ⟨z,hz,mul_left_cancel₀ (pRad_pos q 1).ne' ?_⟩
  rwa [mul_one,← hd,← norm_mul,← map_mul,← hz,hd]

lemma lane_tail (v) (r : w.Row) :
    w.Tail r ((lane w.P v r).map (letter w.emb)).prod (v.map (letter w.emb)).prod := by
  classical
  induction v using Multiset.induction_on with
  | empty => simp [lane]; exact .refl _
  | cons a v ih =>
    rw [lane_def _ _ _, Multiset.filter_cons, ← lane_def, Multiset.map_cons,
      Multiset.prod_cons]
    split
    · rw [Multiset.singleton_add,Multiset.map_cons,Multiset.prod_cons]
      exact (Tail.refl _).mul ih
    · rw [zero_add,← one_mul (((_ : Tags K.G).map _).prod)]
      exact Tail.mul ⟨_,(one_mul _).symm,w.tag_unit (by exact ‹¬ row w.P a = r›)⟩ ih

lemma tail (v d) (r : w.Row) : w.Tail r (w.trunk r (w.bundle v d r)) (word w.emb v d) := by
  rw [trunk,bundle,Multiset.map_add,Multiset.map_map,Multiset.map_replicate,
    Multiset.prod_add, Multiset.prod_replicate,pow_mul]
  exact (w.lane_tail v r).mul ((w.tail_digit r).pow d)

/-- Division checked on rows. -/
lemma divides_word {v d s c} {x : T}
    (h : ∀ r, Divides s (w.trunk r (w.bundle v d r)) x c) :
    Divides s (word w.emb v d) x c := by
  intro u hu e
  suffices (boxSlice q (word w.emb v d) u).colon {x} = ⊤ by
    rwa [Ideal.eq_top_iff_one, Submodule.mem_colon_singleton,one_smul] at this
  by_contra neq
  obtain ⟨I,m,l⟩ := Ideal.exists_le_maximal _ neq
  obtain ⟨r,eq⟩ := w.cover I m
  obtain ⟨z,f,hz⟩ := w.tail v d r
  have hz' : z ∈ w.Table r := by
    rw [← eq]
    apply l
    rw [Submodule.mem_colon_singleton,smul_eq_mul,f,mul_comm _ z]
    exact boxPair_mul_mem z (h r u hu e)
  exact (ne_of_lt hz') hz

end Site

end OAI.NumberTheory.Langlands.WeightMonodromy.Jets
