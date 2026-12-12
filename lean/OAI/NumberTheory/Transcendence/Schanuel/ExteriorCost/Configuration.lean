module

public import OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.Wedge
public import OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.Support
public import OAI.NumberTheory.Transcendence.PeriodRelations.Score.Bounds

/-!
# Cost per mode of an exterior tensor

For a tight conic profile, every ultrafilter limit of the cost per mode satisfies the
configuration price laws. Uniqueness gives convergence, with an explicit logistic integral for
three sites.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost

open Tensor Tensor.Flat PeriodRelations.Score Presentation
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped Classical RealInnerProductSpace

open Logistic

section General

variable (v : Profile)
variable {Y : Type} [Fintype Y] [Nonempty Y]
  {L : Layout Plane Y} {s : Y → ℝ} {T U : Y → ℂ}
  {B : Finset Plane}
  {K : Type} [Fintype K]

lemma fee_spot (hs : IsScore L s) (hne : T ≠ 0)
    (i : Y) (ht : ∀ y, T y ≠ 0 → y = i) :
    fee v L T s = s i := by
  have hp : L.Pure T := ((L.pure_const (T i)).mul
      (Layout.pure_eq L.local_id (L.local_const L i))).congr (by
    intro y
    simp only [id_eq, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · rw [h]
    · exact (not_ne_iff.mp fun hy => h (ht y hy)).symm)
  rw [fee_congr v hs (.const _ (s i)) (fun y hy => congrArg s (ht y hy)),
    fee_const _ _ hne, le_antisymm (v.le_one hp) (v.one_le L hne), log_one, zero_add]

lemma fee_lower (L : Layout Plane Y) (s : Y → ℝ)
    (y) (hy : T y ≠ 0) :
    s y ≤ fee v L T s := by
  simpa only [fee, log_exp] using log_le_log (exp_pos _) (entry_le_rate v L T s y hy)

lemma fee_upper (hs : IsScore L s) (hL : L.supp ⊆ B) (hne : T ≠ 0)
    {b : ℝ} (h : ∀ y, T y ≠ 0 → s y ≤ b) :
    fee v L T s ≤ b + v.overhead B * log (Fintype.card Y) := by
  let D (i y) := if i = y then T i else 0
  have e : ∑ i, D i = T := by ext y; simp [D]
  rw [← e]
  refine fee_sum hs hL D (e.symm ▸ hne) (fun i hi => ?_)
  rw [fee_spot v hs hi i (by simp [D])]
  exact h i fun hh => hi (by ext; simp [D,hh])

lemma fee_diag (hs : IsScore L s) (hL : L.supp ⊆ B) (hd : 0 < v.overhead B)
    (d : K → Y) (hi : Function.Injective d)
    (hr : ∀ y, T y ≠ 0 ↔ ∃ k, d k = y)
    (hb : ∀ a ∈ B, ∀ i j, L.rel a (d i) (d j) → i = j) :
    fee v L T s = v.overhead B * log (∑ i, exp (s (d i) / v.overhead B)) := by
  let D (i y) := if d i = y then T y else 0
  have e : ∑ i, D i = T := by
    ext y
    by_cases hy : T y = 0
    · simp [D,hy]
    obtain ⟨i,rfl⟩ := (hr y).mp hy
    simp [D,hi.eq_iff]
  have hspot (i y) (h : D i y ≠ 0) : y = d i := by simp [D] at h; exact h.1.symm
  have hn (i) : D i ≠ 0 := by
    intro h
    exact (hr _).mpr ⟨i,rfl⟩ (by simpa [D] using congrFun h (d i))
  rw [← e, fee_direct hs hL hd ?_ hn]
  · simp_rw [fee_spot v hs (hn _) _ (hspot _)]
  intro a ha i j x y hh hx hy
  exact hb a ha i j (by rwa [← hspot i x hx, ← hspot j y hy])

/-- Multiplying by an arbitrary lookup function of local reports is cheap if the
report alphabet is cheap (no extra powers). -/
lemma fee_lookup (hs : IsScore L s) (hL : L.supp ⊆ B)
    {D : Layout Plane K} {f : Y → K} (hf : L.Local D f) (g : K → ℂ)
    (he : ∀ y, U y = T y * g (f y)) (hu : U ≠ 0) :
    fee v L U s ≤ fee v L T s + v.overhead B * log (Fintype.card K) := by
  let w (i) (y) := g i * if i = f y then 1 else 0
  have e : ∑ i, T * w i = U := by ext y; simp [w, he]
  rw [← e]
  refine fee_sum hs hL _ (by rwa [e]) (fun i hi =>
    fee_of_rate_le hi (rate_mask v L T s ((L.pure_const (g i)).mul
      (Layout.pure_eq (L.local_const D i) hf))))

lemma fee_invol (L : Layout Plane Y) (s : Y → ℝ) {m : Y → ℂ}
    (hp : L.Pure m) (hi : ∀ y, m y * m y = 1) (h : ∀ y, T y = U y * m y) :
    fee v L T s = fee v L U s := by
  apply congrArg log
  rw [show T = U * m from funext h]
  exact le_antisymm (rate_mask v L U s hp) (by
    have he : U * m * m = U := by ext; simp [mul_assoc, hi]
    simpa only [he] using rate_mask v L (U * m) s hp)

end General

variable {n : ℕ} {I : Type} [Fintype I]

section

/-- Placing slots. -/
def slots (p : I → Pos) (Y : Type) : Layout Plane (I → Y) :=
  Layout.pi (fun i => Layout.atom (p i).1 Y)

abbrev placed (p : I → Pos) (n : ℕ) := slots p (Col n)

def deck (p : I → Pos) := Finset.univ.image (fun i => (p i).1)

def charges (p : I → Pos) (X : Sheet I n) := ∑ i, (p i).2 * (hammingWeight (X i) : ℝ)

lemma slots_supp (p : I → Pos) (Y) :
    (slots p Y).supp ⊆ deck p :=
  (Layout.supp_pi _).trans (iUnion_subset fun i =>
    (Layout.supp_atom _ _).trans (singleton_subset_iff.mpr (by simp [deck])))

lemma slot_score {S : Type} (p : I → Pos) (d : I → S) (n : ℕ) :
    IsScore (Layout.pi (fun i => Layout.atom (d i) (Col n))) (charges p) :=
  IsScore.pi (fun i => IsScore.atom _ (fun x => (p i).2 * (hammingWeight x : ℝ)))

lemma charge_score (p : I → Pos) (n : ℕ) : IsScore (placed p n) (charges p) :=
  slot_score p _ n

def report (X : Sheet I n) : Row I := fun i => parity (X i)

omit [Fintype I] in
lemma report_local (p : I → Pos) (n : ℕ) :
    (placed p n).Local (slots p Bit) report :=
  fun _ _ _ h i e => congrArg parity (h i e)

end

variable [LinearOrder I]

def sheetFee (v : Profile) (p : I → Pos) (A : Finset I) (n : ℕ) :=
  fee v (placed p n) (twist n (wave A)) (charges p)

lemma sheet_sublinear {v : Profile} (hv : Conic v) (p q : I → Pos) (A : Finset I) (n)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sheetFee v (fun i => a • p i + b • q i) A n ≤
      a * sheetFee v p A n + b * sheetFee v q A n := by
  have e := hv.fee_joint (slot_score p id n) (slot_score q id n)
    (twist n (wave A)) (fun i => (p i).1) (fun i => (q i).1) ha hb
  simp only [Layout.map_pi, Layout.map_atom] at e
  have hc : charges (fun i => a • p i + b • q i) =
      (fun X : Sheet I n => a * charges p X + b * charges q X) := by
    ext
    simp [charges,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
  rw [sheetFee, hc]
  exact e

lemma sheet_shift {v : Profile} (hv : Conic v) (p : I → Pos) {A : Finset I} (ha : A.Nonempty)
    (z : Pos) (n) :
    sheetFee v (fun i => p i + z) A n = sheetFee v p A n + z.2 * n := by
  have e := hv.fee_translate (slot_score p id n) (twist n (wave A)) (fun i => (p i).1) z.1
  simp only [Layout.map_pi,Layout.map_atom] at e
  change fee v (placed (fun i => p i + z) n) _ _ = sheetFee v p A n at e
  rw [← e, ← fee_shift _ _ (twist_ne_zero n (wave_ne_zero ha))]
  refine fee_congr _ (charge_score _ n) ((slot_score p _ n).add (.const _ _)) (fun X hx => ?_)
  have h := ((twist_wave_iff _ _).mp hx).sum_hammingWeight
  simp only [charges, Prod.snd_add, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Nat.cast_sum, h]

lemma sheet_bounds (v : Profile) (p : I → Pos) {A : Finset I} (ha : A.Nonempty) :
    ∃ c d : ℝ, ∀ n : ℕ, sheetFee v p A n ∈ Icc (c*n) (d*n) := by
  obtain ⟨c,hc⟩ := (finite_range (fun i => (p i).2)).bddBelow
  obtain ⟨d,hd⟩ := (finite_range (fun i => (p i).2)).bddAbove
  refine ⟨c, d + v.overhead (deck p) * (Fintype.card I * log 2), fun n => ?_⟩
  have hx (X : Sheet I n) (h : twist n (wave A) X ≠ 0) (r : ℝ) :
      r*n = ∑ i, r * hammingWeight (X i) := by
    rw [← Finset.mul_sum, ← Nat.cast_sum, ((twist_wave_iff _ _).mp h).sum_hammingWeight]
  have hn := twist_ne_zero n (wave_ne_zero ha)
  constructor
  · obtain ⟨X,hX⟩ := Function.ne_iff.mp hn
    rw [hx X hX]
    exact le_trans (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hc (mem_range_self i)) (by positivity))
        (fee_lower v _ (charges p) X hX)
  · refine (fee_upper v (charge_score p n) (slots_supp _ _) hn (b := d*n) (fun X h => ?_)).trans_eq ?_
    · rw [hx X h]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd (mem_range_self i))
        (by positivity)
    · simp [Col,Row,Bit,log_pow]; ring

section Routing

variable {J : Type} [Fintype J] [LinearOrder J]
  {p : I → Pos} {q : J → Pos} {A : Finset I} {B : Finset J} {f : I → J}

omit [Fintype I] [LinearOrder I] in
lemma mask_local (p : I → Pos) (A : Finset I) (n) :
    (placed p n).Local (placed p n) (mask A) := by
  intro a _ _ h i ha
  simp [mask,h i ha]

omit [LinearOrder I] [LinearOrder J] in
lemma Active.charges_route (he : ∀ i ∈ A, p i = q (f i)) {X : Sheet I n} (hx : Active A X) :
    charges p X = charges q (route f X) := by
  have e (j) : hammingWeight (route f X j) = ∑ i ∈ fiber f j, hammingWeight (X i) := by
    simp_rw [hammingWeight, ← hx.free f j _]
    rw [Finset.sum_comm]
  rw [charges,charges]
  simp_rw [e, Nat.cast_sum, Finset.mul_sum]
  rw [fiber_identity f (fun j i => (q j).2 * hammingWeight (X i))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hi : i ∈ A
  · rw [he i hi]
  · simp [hx.off hi]

lemma route_realize (he : ∀ i ∈ A, p i = q (f i)) (hf : ∀ i ∈ A, f i ∈ B)
    (v : Profile) (n : ℕ) :
    rate v (placed p n) (fun X => twist n (wave A) X * sign (reversal f (report X))) (charges p) ≤
      rate v (placed q n) (twist n (wave B)) (charges q) := by
  have sync {j : J} {X Y} (h : (placed p n).rel (q j).1 X Y) (i) (hi : f i = j) :
      mask A X i = mask A Y i := by
    unfold mask
    split_ifs with hi'
    · exact h i (by rw [he i hi', hi])
    · rfl
  have hl : (placed p n).Local (placed q n) (fun X => route f (mask A X)) := by
    rintro _ X Y h j rfl
    dsimp only
    rw [route_fiber,route_fiber]
    exact Finset.sum_congr rfl fun i hi => sync h i (mem_fiber.mp hi)
  have hp : (placed p n).Pure (fun X => ∏ j, if collisionFree f (mask A X) j then
      sign (internal f (mask A X) j) else 0) := by
    refine Layout.pure_prod (fun j _ => Layout.At.pure (s := (q j).1) ?_)
    intro X Y h
    have e (a) : ∑ i ∈ fiber f j, (mask A X i a).val = ∑ i ∈ fiber f j, (mask A Y i a).val :=
      Finset.sum_congr rfl fun i hi => by rw [sync h i (mem_fiber.mp hi)]
    unfold collisionFree
    simp only [internal_congr (sync h), e, hl _ h j rfl]
    split_ifs <;> rfl
  refine rate_pull_mul v (charge_score q n) hl
    ((Layout.pure_eq (mask_local p A n) (placed p n).local_id).mul hp) ?_ ?_
  · intro X
    simp only [id_eq]
    by_cases hx : Active A X
    · simp [mask_eq (fun _ => hx.off), hx.free, hx.twist_eq,
        (hx.route_active hf).twist_eq, ← sign_sum, ← sign_add, hx.braid_route]
      rfl
    rw [not_ne_iff.mp (mt (twist_wave_iff A X).mp hx), zero_mul]
    split_ifs with hm
    · rw [hm, one_mul]
      symm
      by_contra h
      obtain ⟨ht,h⟩ := mul_ne_zero_iff.mp h
      refine hx (active_of_route ?_ ?_ ((twist_wave_iff B _).mp ht))
      · intro i hi
        rw [← hm]
        simp [mask,hi]
      · simpa [Finset.prod_ne_zero_iff] using h
    · simp
  intro X h
  have hx := (twist_wave_iff _ _).mp (left_ne_zero_of_mul h)
  rw [mask_eq (fun _ => hx.off)]
  exact (hx.charges_route he).le

lemma sheet_mono (v : Profile) (ha : A.Nonempty) (h : A.image p ⊆ B.image q) :
    ∃ c : ℝ, ∀ n, sheetFee v p A n ≤ sheetFee v q B n + c := by
  have hh (i) (hi : i ∈ A) : ∃ j, p i = q j ∧ j ∈ B := by
    obtain ⟨j,hj,e⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem p hi))
    exact ⟨j,e.symm,hj⟩
  have : Nonempty J := ⟨(hh _ ha.choose_spec).choose⟩
  choose! f he hf using hh
  refine ⟨v.overhead (deck p) * log (Fintype.card (Row I)), fun n => ?_⟩
  let T := twist n (wave A)
  let g := fun p => sign (reversal f p)
  let U := fun X => T X * g (report X)
  have e (X) : T X = U X * g (report X) := by simp [U,g,mul_assoc]
  have ht := twist_ne_zero n (wave_ne_zero ha)
  have hu : U ≠ 0 := fun hh => ht (funext fun X => (e X).trans (by rw [hh]; simp))
  exact (fee_lookup v (charge_score p n) (slots_supp _ _) (report_local p n) g e ht).trans
    (add_le_add (fee_of_rate_le hu (route_realize he hf v n)) le_rfl)

end Routing

section Wedge

variable (v : Profile) (p : I → Pos) (n : ℕ)
  {s t : Row I → ℂ} {A V B : Finset I}

omit [LinearOrder I] in
lemma charges_merge {n} {X Y Z : Sheet I n} (h : ∀ i, Merge (X i) (Y i) (Z i)) :
    charges p X + charges p Y = charges p Z := by
  rw [charges, charges, charges, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← (h i).hammingWeight_add,Nat.cast_add,mul_add]

lemma wedge_le (hs : First s) (ht : First t) :
    rate v (placed p n) (twist n (wedge s t)) (charges p) ≤
      rate v ((placed p n).prod (placed p n)) (phased s t)
        (fun P => charges p P.1 + charges p P.2) := by
  refine rate_kernel v ((charge_score p n).prod (charge_score p n))
    (K := fun x => fuse x.1.1 x.1.2 x.2) ?_ (twist_wedge hs ht)
    (fun _ _ _ h => (charges_merge p ((fuse_iff ..).mp h)).ge)
  unfold fuse
  refine Layout.pure_prod (fun i _ => Layout.At.pure (s := (p i).1) ?_)
  intro x y h
  simp [h.1.1 i rfl,h.1.2 i rfl,h.2 i rfl]

lemma le_wedge (hd : Disjoint A V) :
    rate v ((placed p n).prod (placed p n)) (phased (wave A) (wave V))
        (fun P => charges p P.1 + charges p P.2) ≤
      rate v (placed p n) (twist n (wedge (wave A) (wave V))) (charges p) :=
  rate_push v ((mask_local p A n).prod (mask_local p _ n)) (charge_score p n) (twist_push hd)
    (fun Z _ => (charges_merge p (unzip_merge A Z)).le)

lemma wedge_face (hAB : Disjoint A B) (hAV : Disjoint A V) (hBV : Disjoint B V) :
    rate v (placed p n) (twist n (wedge (wave (A ∪ B)) (wave V))) (charges p) ≤
      rate v (placed p n)
        (twist n (wedge (wave A - wave V) (wave (V ∪ B)))) (charges p) := by
  have hd : IsScore (placed p n) (fun Z => mark V Z - (n : ℝ)) := by
    simp_rw [mark,Nat.cast_sum]
    exact (IsScore.finset_sum (L := placed p n) (t := fun i Z => hammingWeight (Z i)) (fun i _ => IsScore.of_at (a := (p i).1)
      (fun _ _ h => congrArg (fun x => (hammingWeight x : ℝ)) (h i rfl)))).sub (.const _ _)
  refine rate_face _ (charge_score p n) hd (fun Z h => sub_nonpos.mpr ?_) (fun Z => ?_)
  · exact_mod_cast (shear_face hAB hAV hBV Z).1 h
  · rw [(shear_face hAB hAV hBV Z).2]
    simp [sub_eq_zero]

def phaseFee (s t : Row I → ℂ) :=
  fee v ((placed p n).prod (placed p n)) (phased s t)
    (fun P => charges p P.1 + charges p P.2)

def phaseErr := v.overhead (deck p) * log (Fintype.card (Row I × Row I))

lemma phased_nonzero (hs : s ≠ 0) (ht : t ≠ 0) :
    (phased (n := n) s t) ≠ 0 ∧ tmul (twist n s) (twist n t) ≠ 0 := by
  obtain ⟨X,hX⟩ := Function.ne_iff.mp (twist_ne_zero n hs)
  obtain ⟨Y,hY⟩ := Function.ne_iff.mp (twist_ne_zero n ht)
  exact ⟨Function.ne_iff.mpr ⟨(X,Y),(phased_iff ..).mpr ⟨hX,hY⟩⟩,
    Function.ne_iff.mpr ⟨(X,Y),mul_ne_zero hX hY⟩⟩

lemma phase_compare (hs : s ≠ 0) (ht : t ≠ 0) :
    |phaseFee v p n s t - (fee v (placed p n) (twist n s) (charges p) +
      fee v (placed p n) (twist n t) (charges p))| ≤ phaseErr v p := by
  rw [← fee_mul v (charge_score p n) (charge_score p n) (twist_ne_zero n hs) (twist_ne_zero n ht)]
  let g (P : Row I × Row I) := sign (cross (1 : Col n) 1 + phaseBit P.1 P.2)
  let f (P : Sheet I n × Sheet I n) := (report P.1, report P.2)
  let L := placed p n
  have hf : (L.prod L).Local ((slots p Bit).prod (slots p Bit)) f :=
    fun a _ _ h => ⟨report_local p n a h.1, report_local p n a h.2⟩
  have hL : (L.prod L).supp ⊆ deck p := (L.supp_prod L).trans
    (union_subset (slots_supp _ _) (slots_supp _ _))
  have hq := (charge_score p n).prod (charge_score p n)
  have e (P) : phased s t P = tmul (twist n s) (twist n t) P * g (f P) := mul_comm _ _
  rw [abs_sub_le_iff]
  refine ⟨sub_le_iff_le_add'.mpr (fee_lookup v hq hL hf g e (phased_nonzero n hs ht).1),
    sub_le_iff_le_add'.mpr (fee_lookup v hq hL hf g (fun P => ?_) (phased_nonzero n hs ht).2)⟩
  rw [e]
  simp [mul_assoc,g]

lemma signed_compare (hd : Disjoint A V) :
    fee v (placed p n) (twist n (wave A - wave V)) (charges p) =
      sheetFee v p (A ∪ V) n := by
  have hp : (placed p n).Pure (fun Z => sign (mark V Z)) := by
    simp_rw [mark,Nat.cast_sum,sign_sum]
    exact Layout.pure_prod (fun i _ => Layout.At.pure (s := (p i).1)
      (fun _ _ h => congrArg (fun x => sign (hammingWeight x)) (h i rfl)))
  exact fee_invol _ _ _ hp (fun _ => sign_sign _) (fun X =>
    (signed_twist hd X).trans (mul_comm _ _))

lemma sheet_shear (hAB : Disjoint A B) (hAV : Disjoint A V) (hBV : Disjoint B V)
    (ha : A.Nonempty) (hv : V.Nonempty) :
    ∃ c : ℝ, ∀ n, sheetFee v p (A ∪ B) n + sheetFee v p V n ≤
      sheetFee v p (A ∪ V) n + sheetFee v p (V ∪ B) n + c := by
  refine ⟨2 * phaseErr v p, fun n => ?_⟩
  have hu : wave A - wave V ≠ 0 := by
    obtain ⟨i,hi⟩ := ha
    exact Function.ne_iff.mpr ⟨blade i, by simp [wave,hi, Finset.disjoint_left.mp hAV hi]⟩
  have hr := abs_le.mp (phase_compare v p n hu
    (wave_ne_zero (hv.mono (Finset.subset_union_left (s₂ := B)))))
  have ha' := wave_ne_zero (ha.mono (Finset.subset_union_left (s₂ := B)))
  have hv' := wave_ne_zero hv
  have hm : phaseFee v p n (wave (A ∪ B)) (wave V) ≤
      phaseFee v p n (wave A - wave V) (wave (V ∪ B)) :=
    fee_of_rate_le (phased_nonzero n ha' hv').1 <|
      (le_wedge v p n (Finset.disjoint_union_left.mpr ⟨hAV,hBV⟩)).trans <|
        (wedge_face v p n hAB hAV hBV).trans <|
          wedge_le v p n (first_signed hAV) (first_wave _)
  rw [← signed_compare v p n hAV]
  unfold sheetFee
  linarith only [(abs_le.mp (phase_compare v p n ha' hv')).1, hm, hr.2]

end Wedge

section Pair

def duoSheet (x : Col n) : Sheet (Fin 2) n := ![x,1+x]

lemma duo_active (x : Col n) : Active Finset.univ (duoSheet x) := by
  intro a
  apply single_mk _ (by simp)
  simp [hammingWeight,Fin.sum_univ_two,row,duoSheet]
  rcases cases_bit (x a) with h|h <;> simp [h,bit_double]

lemma hammingWeight_le (x : Col n) : hammingWeight x ≤ n := by
  have h := (duo_active x).sum_hammingWeight
  simp [Fin.sum_univ_two,duoSheet] at h
  omega

lemma duo_range (X : Sheet (Fin 2) n) :
    twist n (wave Finset.univ) X ≠ 0 ↔ ∃ x, duoSheet x = X := by
  rw [twist_wave_iff]
  refine ⟨fun h => ⟨X 0, ?_⟩, by rintro ⟨x,rfl⟩; exact duo_active _⟩
  ext i a
  fin_cases i
  · rfl
  change 1 + X 0 a = X 1 a
  have e := congrFun h.sum_eq a
  simp [Fin.sum_univ_two] at e
  rw [← e, add_right_comm, bit_double, zero_add]

lemma duo_charge (p : Pos) (X : Sheet (Fin 2) n) :
    charges ![p,0] X = p.2 * hammingWeight (X 0) := by simp [charges,Fin.sum_univ_two]

lemma sum_bit {M : Type} [AddCommMonoid M] (f : Bit → M) :
    ∑ x, f x = f 0 + f 1 := by
  rw [show (Finset.univ : Finset Bit) = {0,1} from by decide]
  simp

lemma sum_col_exp (n : ℕ) (s d : ℝ) :
    ∑ x : Col n, exp (s * hammingWeight x / d) = (1 + exp (s / d))^n := by
  simp_rw [hammingWeight,Nat.cast_sum,Finset.mul_sum,Finset.sum_div,exp_sum]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (x : Bit) => exp (s * x.val / d))]
  simp only [sum_bit,val_one]
  simp

lemma sheet_pair {v : Profile} (hv : v.Tight) (p : Pos) (n : ℕ) :
    sheetFee v ![p,0] Finset.univ n = duo p * n := by
  obtain ⟨x,s⟩ := p
  have hL : (placed ![(x,s),0] n).supp ⊆ ({x,0} : Finset Plane) := by
    refine (slots_supp _ _).trans (fun a ha => ?_)
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    fin_cases i <;> simp
  have e : v.overhead {x,0} = ‖x‖ := by rw [hv,dist_zero_right]
  have hl (y : Col n) := fee_lower v (placed ![(x,s),0] n) (charges ![(x,s),0]) (duoSheet y)
    ((duo_range _).mpr ⟨y,rfl⟩)
  simp only [duo_charge] at hl
  unfold sheetFee
  by_cases hx : x = 0
  · subst x
    rw [duo_zero]
    apply le_antisymm
    · have hb := fee_upper v (charge_score _ n) hL
        (twist_ne_zero n (wave_ne_zero Finset.univ_nonempty)) (b := max 0 s * n)
        (fun X _ => by
          rw [duo_charge]
          exact mul_le_mul (le_max_right ..) (by exact_mod_cast hammingWeight_le _) (by positivity) (le_max_left ..))
      rwa [e,norm_zero,zero_mul,add_zero] at hb
    · cases le_total 0 s with
      | inl h => rw [max_eq_right h]; simpa [duoSheet] using hl 1
      | inr h => rw [max_eq_left h]; simpa [duoSheet] using hl 0
  have hinj : Function.Injective (duoSheet (n:=n)) := fun _ _ he => congrFun he 0
  rw [duo_nz hx, fee_diag v (charge_score _ n) hL
    (by rw [e]; exact norm_pos_iff.mpr hx) duoSheet hinj duo_range ?_, e]
  · simp [duo_charge,duoSheet,sum_col_exp,log_pow]
    ring
  · intro a ha i j hij
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact hij 0 rfl
    · exact add_left_cancel (show 1+i = 1+j from hij 1 rfl)

end Pair

namespace Config

variable {v : Profile} {U : Ultrafilter ℕ}

def Slope (U : Ultrafilter ℕ) (g : ℕ → ℝ) (x : ℝ) : Prop :=
  Tendsto (fun n => g n / n) U (𝓝 x)

namespace Slope

variable {f g : ℕ → ℝ} {x y : ℝ}

lemma add (hf : Slope U f x) (hg : Slope U g y) :
    Slope U (fun n => f n + g n) (x+y) := by
  simp_rw [Slope,add_div]
  exact Tendsto.add hf hg

lemma mul (hf : Slope U f x) (a : ℝ) :
    Slope U (fun n => a * f n) (a*x) := by
  simp_rw [Slope,mul_div_assoc]
  exact Tendsto.const_mul _ hf

lemma le (hf : Slope U f x) (hg : Slope U g y) (h : ∀ n, f n ≤ g n) : x ≤ y :=
  le_of_tendsto_of_tendsto' hf hg fun n => div_le_div_of_nonneg_right (h n) (by positivity)

lemma bounded (hf : Slope U f x) (hg : Slope U g y) (hU : (U : Filter ℕ) ≤ atTop)
    (h : ∃ c : ℝ, ∀ n, f n ≤ g n + c) : x ≤ y := by
  obtain ⟨c,h⟩ := h
  have hc : Slope U (fun _ => c) 0 :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.mono_left hU)
  simpa using hf.le (hg.add hc) h

lemma eq (hf : Slope U f x) (hg : Slope U g y) (h : ∀ n, f n = g n) : x = y :=
  tendsto_nhds_unique (funext h ▸ hf : Slope U g x) hg

lemma line (hU : (U : Filter ℕ) ≤ atTop) (c : ℝ) :
    Slope U (fun n => c * n) c := by
  apply tendsto_nhds_of_eventually_eq
  apply hU
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact mul_div_cancel_right₀ _ (by positivity)

lemma exists_sheet (hU : (U : Filter ℕ) ≤ atTop) (v : Profile) (p : I → Pos)
    {A : Finset I} (ha : A.Nonempty) : ∃ x, Slope U (sheetFee v p A) x := by
  obtain ⟨c,d,h⟩ := sheet_bounds v p ha
  have hs : ∀ᶠ n in (U : Filter ℕ), sheetFee v p A n / n ∈ Icc c d := by
    apply hU
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hpos : 0 < (n : ℝ) := by positivity
    exact ⟨(le_div_iff₀ hpos).mpr (h n).1,(div_le_iff₀ hpos).mpr (h n).2⟩
  obtain ⟨x,_,hx⟩ := (isCompact_Icc (a := c) (b := d)).ultrafilter_le_nhds'
    (U.map (fun n => sheetFee v p A n / n)) hs
  exact ⟨x,hx⟩

end Slope

def Schedules (U : Ultrafilter ℕ) (v : Profile) (ν : Finset Pos → ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] [LinearOrder I] (p : I → Pos) {A : Finset I}
    (_ : A.Nonempty) {P}, A.image p = P → Slope U (sheetFee v p A) (ν P)

@[implicit_reducible] def orderOn (Y : Type) [Fintype Y] := LinearOrder.lift' (Fintype.equivFin Y) (Fintype.equivFin Y).injective

lemma image_univ (P : Finset Pos) :
    Finset.univ.image (fun x : P => x.val) = P := by ext; simp

lemma schedules_exists (hU : (U : Filter ℕ) ≤ atTop) (v : Profile) :
    ∃ ν, Schedules U v ν := by
  have hx (P : Finset Pos) (hp : P.Nonempty) :
      letI := orderOn (↥P)
      ∃ x, Slope U (sheetFee v (fun i : P => i.val) Finset.univ) x := by
    let := orderOn (↥P)
    have := hp.to_subtype
    exact Slope.exists_sheet hU v _ Finset.univ_nonempty
  choose! ν hν using hx
  refine ⟨ν, ?_⟩
  intro I _ _ p A ha P e
  obtain ⟨x,hx⟩ := Slope.exists_sheet hU v p ha
  have hp : P.Nonempty := e ▸ ha.image p
  let := orderOn (↥P)
  have := hp.to_subtype
  have he := e.trans (image_univ P).symm
  have ex : x = ν P := le_antisymm
    (hx.bounded (hν P hp) hU (sheet_mono v ha he.subset))
    ((hν P hp).bounded hx hU (sheet_mono v Finset.univ_nonempty he.symm.subset))
  exact ex ▸ hx

lemma schedule_shear {ν} (h : Schedules U v ν) (hU : (U : Filter ℕ) ≤ atTop)
    (p : I → Pos) {A V B : Finset I}
    (hAB : Disjoint A B) (hAV : Disjoint A V) (hBV : Disjoint B V)
    (ha : A.Nonempty) (hv : V.Nonempty) :
    ν (A.image p ∪ B.image p) + ν (V.image p) ≤
      ν (A.image p ∪ V.image p) + ν (V.image p ∪ B.image p) :=
  let hl := (h p (ha.mono Finset.subset_union_left) (Finset.image_union A B)).add (h p hv rfl)
  let hr := (h p (ha.mono Finset.subset_union_left) (Finset.image_union A V)).add
    (h p (hv.mono Finset.subset_union_left) (Finset.image_union V B))
  hl.bounded hr hU (sheet_shear v p hAB hAV hBV ha hv)

lemma lifted_shear {ν} (h : Schedules U v ν) (hU : (U : Filter ℕ) ≤ atTop)
    (P : Fin 3 → Finset Pos) (hp : ∀ i, (P i).Nonempty) :
    ν (P 0 ∪ P 1) + ν (P 2) ≤ ν (P 0 ∪ P 2) + ν (P 2 ∪ P 1) := by
  let K := (i : Fin 3) × (↥(P i))
  let := orderOn K
  let p (x : K) := x.2.val
  let A (i : Fin 3) := Finset.univ.filter (fun x : K => x.1 = i)
  have ha (i) : (A i).Nonempty := ⟨⟨i,(hp i).to_subtype.some⟩, by simp [A]⟩
  have e (i) : (A i).image p = P i := by
    ext y
    simp only [A,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨x,rfl,rfl⟩; exact x.2.property
    · exact fun hy => ⟨⟨i,⟨y,hy⟩⟩,rfl,rfl⟩
  have hd {i j} (hne : i ≠ j) : Disjoint (A i) (A j) := Finset.disjoint_left.mpr (by simp [A]; grind)
  simpa only [e] using schedule_shear h hU p (B := A 1) (hd (by decide)) (hd (by decide))
    (hd (by decide)) (ha 0) (ha 2)

lemma schedule_price {ν} (h : Schedules U v ν) (hU : (U : Filter ℕ) ≤ atTop)
    (ht : v.Tight) (hc : Conic v) : Price ν where
  mono {P Q} hp hq := by
    let := orderOn (↥P)
    let := orderOn (↥Q)
    have := hp.to_subtype
    have := (hp.mono hq).to_subtype
    exact (h _ Finset.univ_nonempty (image_univ P)).bounded (h _ Finset.univ_nonempty (image_univ Q))
      hU (sheet_mono v Finset.univ_nonempty (by rwa [image_univ,image_univ]))
  shift_eq {P} z hp := by
    let := orderOn (↥P)
    have := hp.to_subtype
    have e : Finset.univ.image (fun i : P => i.val + z) = shift P z := by ext; simp
    exact (h _ Finset.univ_nonempty e).eq
      ((h _ Finset.univ_nonempty (image_univ P)).add (Slope.line hU _))
      (sheet_shift hc _ Finset.univ_nonempty z)
  pair p := by
    have e : Finset.univ.image ![p,0] = {0,p} := by
      ext
      simp [Fin.exists_fin_two, or_comm,eq_comm]
    exact (h _ Finset.univ_nonempty e).eq (Slope.line hU _) (sheet_pair ht p)
  sublinear {P Q} hp hq {a b} ha hb := by
    let K := (↥P) × (↥Q)
    let := orderOn K
    have := hp.to_subtype
    have := hq.to_subtype
    let p (i : K) := i.1.val
    let q (i : K) := i.2.val
    have ep : Finset.univ.image p = P := by ext; simp [K,p]
    have eq : Finset.univ.image q = Q := by ext; simp [K,q]
    refine (h (fun i => a • p i + b • q i) Finset.univ_nonempty ?_).le
      (((h _ Finset.univ_nonempty ep).mul a).add ((h _ Finset.univ_nonempty eq).mul b))
      (fun n => sheet_sublinear hc p q _ n ha hb)
    ext
    simp [K,p,q,Finset.mem_image₂]
  shear {P V Q} hp hv hq := lifted_shear h hU ![P,Q,V] (by
    intro i; fin_cases i
    · exact hp
    · exact hq
    · exact hv)

end Config

theorem sheet_limit {v : Profile} (ht : v.Tight) (hc : Conic v)
    (p : I → Pos) {A : Finset I} (ha : A.Nonempty) (x : ℝ)
    (hx : ∀ ν, Config.Price ν → ν (A.image p) = x) :
    Tendsto (fun n => sheetFee v p A n / n) atTop (𝓝 x) := by
  rw [tendsto_iff_ultrafilter]
  intro U hU
  obtain ⟨ν,hν⟩ := Config.schedules_exists hU v
  rw [← hx ν (Config.schedule_price hν hU ht hc)]
  exact hν p ha rfl

theorem trio_limit {v : Profile} (ht : v.Tight) (hc : Conic v) (p q r : Pos) :
    Tendsto (fun n => sheetFee v ![p,q,r] Finset.univ n / n) atTop (𝓝 (trio p q r)) := by
  refine sheet_limit ht hc _ Finset.univ_nonempty _ (fun ν hν => ?_)
  have e : Finset.univ.image ![p,q,r] = {p,q,r} := by
    ext; simp [Fin.exists_fin_succ, eq_comm]
  rw [e, hν.trio_eq]

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost
