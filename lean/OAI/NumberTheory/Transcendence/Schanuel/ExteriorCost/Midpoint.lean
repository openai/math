module

public import OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.Configuration

/-!
# Cost of inserting a matrix unit near the midpoint

Doubling a block of exterior tensors bounds its cost in terms of the three-site logistic
integral. This gives `MidpointBound` for a four-dimensional wire, with a quadratic bound in
the transverse displacement.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost

open Tensor Tensor.Flat PeriodRelations.Score Presentation
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped Classical RealInnerProductSpace

abbrev Ports (n : ℕ) := Col n × Col n × Col n

def stage (n : ℕ) (x y z : Plane) : Layout Plane (Ports n) :=
  (Layout.atom z _).prod ((Layout.atom x _).prod (Layout.atom y _))

def wedgeTensor (n : ℕ) (P : Ports n) : ℂ :=
  if Merge P.2.1 P.2.2 P.1 then sign (cross P.2.1 P.2.2) else 0

variable {n m : ℕ}

def bill (a b : ℝ) (P : Ports n) : ℝ :=
  a * hammingWeight P.2.1 + b * hammingWeight P.2.2

lemma bill_score (x y z : Plane) (a b : ℝ) (n) :
    IsScore (stage n x y z) (bill a b) := by
  unfold bill
  apply IsScore.add
  · exact .of_at (a := x) (fun _ _ h => by rw [h.2.1 rfl])
  · exact .of_at (a := y) (fun _ _ h => by rw [h.2.2 rfl])

lemma wedgeTensor_iff (P : Ports n) : wedgeTensor n P ≠ 0 ↔ Merge P.2.1 P.2.2 P.1 := by simp [wedgeTensor]

lemma merge_zero (x : Col n) : Merge x 0 x := fun i => by simp

lemma wedgeTensor_nonzero (n) : wedgeTensor n ≠ 0 :=
  Function.ne_iff.mpr ⟨(0,0,0),(wedgeTensor_iff _).mpr (merge_zero _)⟩

def wedgeCost (v : Profile) (x y z : Plane) (a b : ℝ) (n : ℕ) :=
  fee v (stage n x y z) (wedgeTensor n) (bill a b)

lemma invert_col (x : Col n) : 1 + (1+x) = x := by ext; simp [← add_assoc, bit_double]

def sheetEquiv (n) : Ports n ≃ Sheet (Fin 3) n where
  toFun P := ![P.2.1,P.2.2,1+P.1]
  invFun X := (1+X 2,X 0,X 1)
  left_inv _ := by simp [invert_col]
  right_inv X := by funext i; fin_cases i <;> simp [invert_col]

lemma sheetEquiv_active (P : Ports n) :
    Active Finset.univ (sheetEquiv n P) ↔ Merge P.2.1 P.2.2 P.1 := by
  unfold Active Merge
  refine forall_congr' (fun i => ?_)
  have h (x : Row (Fin 3)) : Single Finset.univ x ↔ hammingWeight x = 1 :=
    ⟨Single.hammingWeight_eq,fun h => single_mk h (by simp)⟩
  simp [h,hammingWeight,Fin.sum_univ_succ,row,sheetEquiv]
  rcases cases_bit (P.1 i) with e|e <;> simp [e,bit_double,← add_assoc]

lemma sheetEquiv_twist (P : Ports n) :
    twist n (wave Finset.univ) (sheetEquiv n P) =
      wedgeTensor n P * sign (cross P.1 (1+P.1)) := by
  by_cases h : Merge P.2.1 P.2.2 P.1
  · rw [((sheetEquiv_active P).mpr h).twist_eq, wedgeTensor, ite_eq_left h, ← sign_add]
    have hb : braid (sheetEquiv n P) =
        cross P.2.1 P.2.2 + (cross P.2.1 (1+P.1) + cross P.2.2 (1+P.1)) := by
      simp +decide [braid,upper,Finset.sum_filter, Fin.sum_univ_succ, sheetEquiv,add_assoc]
    rw [hb, ← cross_add_left, h.add]
  · rw [wedgeTensor, ite_eq_right h,zero_mul]
    exact not_ne_iff.mp (mt (by simp [twist_wave_iff,sheetEquiv_active]) h)

lemma wedgeCost_eq (v : Profile) (x y z : Plane) (a b : ℝ) (n) :
    wedgeCost v x y z a b n = sheetFee v ![(x,a),(y,b),(z,0)] Finset.univ n := by
  have hp : (stage n x y z).Pure (fun P => sign (cross P.1 (1+P.1))) :=
    Layout.At.pure (s := z) (fun _ _ h => by rw [h.1 rfl])
  refine (fee_invol v _ (bill a b) hp (fun P => sign_sign _) (sheetEquiv_twist (n := n))).symm.trans ?_
  refine fee_equiv v (sheetEquiv n) ?_ (fun _ => rfl) ?_
  · intro _ P Q h i hi
    fin_cases i
    · exact h.2.1 hi
    · exact h.2.2 hi
    · exact congrArg (1 + ·) (h.1 hi)
  · simp [charges, bill, Fin.sum_univ_succ, sheetEquiv]

lemma wedgeTensor_limit {v : Profile} (ht : v.Tight) (hc : Conic v)
    (x y z : Plane) (a b : ℝ) :
    Tendsto (fun n => wedgeCost v x y z a b n / n) atTop
      (𝓝 (trio (x,a) (y,b) (z,0))) := by
  simp_rw [wedgeCost_eq]
  exact trio_limit ht hc ..

lemma hammingWeight_append (x : Col n) (y : Col m) :
    hammingWeight (Fin.append x y) = hammingWeight x + hammingWeight y := by
  simp [hammingWeight, Fin.sum_univ_add]

lemma merge_append (x y z : Col n) (x' y' z' : Col m) :
    Merge (Fin.append x x') (Fin.append y y') (Fin.append z z') ↔
      Merge x y z ∧ Merge x' y' z' := by
  constructor
  · exact fun h => ⟨fun i => by simpa using h (i.castAdd m),fun i => by simpa using h (i.natAdd n)⟩
  · rintro ⟨h,h'⟩ i
    induction i using Fin.addCases with
    | left i => simpa using h i
    | right i => simpa using h' i

lemma cross_append (x y : Col n) (x' y' : Col m) :
    cross (Fin.append x x') (Fin.append y y') =
      cross x y + parity y * parity x' + cross x' y' := by
  have h (i j : Fin n) : i.castAdd m < j.castAdd m ↔ i < j := Iff.rfl
  have h' (i : Fin n) (j : Fin m) : i.castAdd m < j.natAdd n := by
    change i.val < n + j.val; omega
  rw [mul_comm (parity y)]
  simp [cross,upper, Finset.sum_filter, Fin.sum_univ_add, Finset.sum_add_distrib,
    parity, h,h', fun i j => not_lt.mpr (h' i j).le]
  simp only [← Finset.sum_mul,← Finset.mul_sum,add_assoc]

def join (n m) : Ports n × Ports m ≃ Ports (n+m) :=
  let c := Fin.appendEquiv (α := Bit) n m
  (Equiv.prodProdProdComm ..).trans (c.prodCongr
    ((Equiv.prodProdProdComm ..).trans (c.prodCongr c)))

lemma join_wedgeTensor (P : Ports n) (Q : Ports m) :
    wedgeTensor (n+m) (join n m (P,Q)) =
      wedgeTensor n P * wedgeTensor m Q * sign (parity P.2.2 * parity Q.2.1) := by
  change wedgeTensor _ (Fin.append _ _,Fin.append _ _,Fin.append _ _) = _
  simp [wedgeTensor,merge_append,cross_append,sign_add]
  split_ifs <;> grind

lemma join_bill (a b : ℝ) (P : Ports n) (Q : Ports m) :
    bill a b (join n m (P,Q)) = bill a b P + bill a b Q := by
  change bill _ _ (Fin.append _ _,Fin.append _ _,Fin.append _ _) = _
  simp [bill,hammingWeight_append]; ring

lemma join_local (x y z : Plane) :
    ((stage n x y z).prod (stage m x y z)).Local (stage (n+m) x y z) (join n m) :=
  fun _ _ _ h => ⟨fun e => congrArg₂ Fin.append (h.1.1 e) (h.2.1 e),
    fun e => congrArg₂ Fin.append (h.1.2.1 e) (h.2.2.1 e), fun e => congrArg₂ Fin.append (h.1.2.2 e) (h.2.2.2 e)⟩

lemma wire_support (x y : Plane) (Y : Type) :
    (Layout.wire x y Y).supp ⊆ ({x,y} : Finset Plane) :=
  ((Layout.atom x Y).supp_prod _).trans (union_subset
    ((Layout.supp_atom ..).trans (singleton_subset_iff.mpr (by simp)))
    ((Layout.supp_atom ..).trans (singleton_subset_iff.mpr (by simp))))

lemma pay_bit {X : Type} [Fintype X] [Nonempty X] {L : Layout Plane X}
    {T U : X → ℂ} {s : X → ℝ} (hs : IsScore L s) {v : Profile} (ht : v.Tight)
    {x y : Plane} {f : X → Bit × Bit} (hf : L.Local (Layout.wire x y Bit) f)
    (hne : T ≠ 0) (e : ∀ i, T i = U i * sign ((f i).1 * (f i).2)) :
    fee v L T s ≤ fee v L U s + dist x y * log 4 := by
  let m : Bit × Bit → ℂ := fun b => sign (b.1 * b.2)
  have hun : U ≠ 0 := fun h => hne (funext fun i => (e i).trans (by simp [h]))
  have hm : m ≠ 0 := Function.ne_iff.mpr ⟨0,sign_ne_zero _⟩
  have hz := IsScore.zero (Layout.wire x y Bit)
  have hu := fee_upper v hz (wire_support ..) hm (b := 0) (fun _ _ => le_rfl)
  norm_num [Bit,ht x y] at hu
  refine le_trans ?_ (add_le_add le_rfl hu)
  rw [← fee_mul v hs hz hun hm]
  exact fee_of_rate_le hne (rate_pull _ (hs.prod hz) (L.local_id.prod hf) e (by simp))

lemma wedgeCost_add {v : Profile} (ht : v.Tight)
    (x y z : Plane) (a b : ℝ) (n m : ℕ) :
    |wedgeCost v x y z a b (n+m) - (wedgeCost v x y z a b n + wedgeCost v x y z a b m)|
      ≤ dist x y * log 4 := by
  let L := (stage n x y z).prod (stage m x y z)
  let T := (wedgeTensor _) ∘ join n m
  let U := tmul (wedgeTensor n) (wedgeTensor m)
  have hu : U ≠ 0 := Function.ne_iff.mpr ⟨0,mul_ne_zero
    ((wedgeTensor_iff _).mpr (merge_zero _)) ((wedgeTensor_iff _).mpr (merge_zero _))⟩
  have hn : T ≠ 0 := by
    intro e
    exact wedgeTensor_nonzero (n+m) (funext ((join n m).surjective.forall.mpr (fun i => congrFun e i)))
  have hs := (bill_score x y z a b n).prod (bill_score x y z a b m)
  let f (i : Ports n × Ports m) := (parity i.1.2.2,parity i.2.2.1)
  have hf : L.Local (Layout.wire y x Bit) f :=
    fun _ _ _ h => ⟨fun e => congrArg parity (h.1.2.2 e),fun e => congrArg parity (h.2.2.1 e)⟩
  have e (i) : T i = U i * sign ((f i).1 * (f i).2) := join_wedgeTensor ..
  have eq : fee v L T (fun i => bill a b i.1 + bill a b i.2) = wedgeCost v x y z a b (n+m) :=
    fee_equiv v (join n m) (join_local x y z) (fun _ => rfl) (fun i => (join_bill ..).symm)
  rw [← eq,dist_comm, wedgeCost,wedgeCost, ← fee_mul v (bill_score ..) (bill_score ..)
    (wedgeTensor_nonzero n) (wedgeTensor_nonzero m), abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.mpr (pay_bit hs ht hf hn e),
    sub_le_iff_le_add'.mpr (pay_bit (U := T) hs ht hf hu fun i => by rw [e,mul_assoc,sign_sign,mul_one])⟩

lemma bounded_defect_limit {g : ℕ → ℝ} {d r : ℝ}
    (h : ∀ n m, |g (n+m) - (g n + g m)| ≤ d)
    (hr : Tendsto (fun n => g n / n) atTop (𝓝 r)) (hn : 0 < n) :
    |g n - n*r| ≤ d := by
  have hh (k : ℕ) (hk : 0 < k) : |k*g n - g (n*k)| ≤ k*d := by
    induction k, hk using Nat.le_induction with
    | base =>
      simpa using (abs_nonneg _).trans (h n n)
    | succ k _ ih =>
      push_cast
      rw [Nat.mul_succ]
      have h' := abs_le.mp (h (n*k) n)
      rw [abs_le] at *
      constructor <;> linarith
  have ht : Tendsto (fun k => n*k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k hn) tendsto_id
  apply le_of_tendsto (tendsto_const_nhds.sub ((hr.comp ht).const_mul _)).abs
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [← mul_le_mul_iff_right₀ (show 0 < (k : ℝ) by positivity)]
  nth_rw 1 [← abs_of_pos (show 0 < (k : ℝ) by positivity)]
  rw [← abs_mul]
  refine le_trans ?_ (hh k hk)
  exact le_of_eq (congrArg _ (by dsimp; push_cast; field_simp))

lemma wedgeTensor_error {v : Profile} (ht : v.Tight) (hc : Conic v)
    (x y z : Plane) (a b : ℝ) (hn : 0 < n) :
    |wedgeCost v x y z a b n - n * trio (x,a) (y,b) (z,0)| ≤ dist x y * log 4 :=
  bounded_defect_limit (wedgeCost_add ht x y z a b) (wedgeTensor_limit ht hc ..) hn

/-! ## Ququart tap -/

namespace Double

abbrev Q := Bit × Bit

lemma ququart {X : Type} [Fintype X] (hx : Fintype.card X = 4) {i j : X} (h : i ≠ j) :
    ∃ e : X ≃ Q, e i = 0 ∧ e j = 1 := by
  let e : X ≃ Q := Fintype.equivOfCardEq (by simp [hx,Q,Bit])
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun b => cond b (e j) (e i))
    (fun b => cond b 1 0) (by rintro (_|_) (_|_) <;> simp [h,Ne.symm h]) (by decide)
  exact ⟨e.trans σ,hσ false,hσ true⟩

lemma reindex {X : Type} [Fintype X] (hx : Fintype.card X = 4) {i j : X} (hij : i ≠ j)
    (v : Profile) (d : Side) (h t u p : ℝ) :
    fee v (tapLayout X d h t u) (tap i j) (tapScore p) =
      fee v (tapLayout Q d h t u) (tap 0 1) (tapScore p) := by
  have : Nonempty X := ⟨i⟩
  obtain ⟨e,ei,ej⟩ := ququart hx hij
  rw [← ei, ← ej]
  exact fee_equiv v (e.prodCongr (e.prodCongr (.refl _)))
    (fun _ _ _ h => ⟨fun a => congrArg e (h.1 a), fun a => congrArg e (h.2.1 a), h.2.2⟩)
    (by simp [tap]) (fun _ => rfl)

abbrev Frame := Q × Q × Bool
abbrev Seq (n) := Fin n → Frame

def bit (b : Bool) : Bit := cond b 1 0

def Pass (x : Frame) : Prop :=
  (x.2.1.1).val + (bit x.2.2).val = x.1.1.val ∧
  (x.2.1.2).val + (bit x.2.2).val = x.1.2.val

lemma tap_pass (x : Frame) : tap 0 1 x = if Pass x then 1 else 0 := by
  have h : Pass x ↔ if x.2.2 then x.2.1 = 0 ∧ x.1 = 1 else x.1 = x.2.1 := by
    unfold Pass; revert x; decide
  simp only [tap,h]
  split_ifs <;> grind

def tapBits (S : Seq n) : Col n := fun i => bit (S i).2.2

def port (p : Q → Bit) (S : Seq n) : Ports n :=
  (fun i => p (S i).1, fun i => p (S i).2.1, tapBits S)

def crossSign (x y : Col n) := sign (cross (x+y) x)

lemma crossSign_sign (x y b : Col n) :
    sign (cross x b) * sign (cross y b) * (crossSign x y * crossSign (x+b) (y+b)) = 1 := by
  have e : x+b+(y+b) = x+y := by
    rw [add_add_add_comm]
    simp [show b+b=0 from funext (fun _ => bit_double _)]
  unfold crossSign
  rw [e,cross_add_right, ← sign_add, ← cross_add_left, sign_add (cross (x+y) x),
    ← mul_assoc (sign (cross (x+y) x)), sign_sign, one_mul, sign_sign]

def correction (S : Seq n) :=
  crossSign (port Prod.fst S).2.1 (port Prod.snd S).2.1 *
    crossSign (port Prod.fst S).1 (port Prod.snd S).1

lemma realize (S : Seq n) :
    tpow (tap 0 1) n S =
      wedgeTensor n (port Prod.fst S) * wedgeTensor n (port Prod.snd S) * correction S := by
  change ∏ i, tap 0 1 (S i) = _
  simp_rw [tap_pass]
  let x := port Prod.fst S
  let y := port Prod.snd S
  have e : (∀ i, Pass (S i)) ↔ Merge x.2.1 x.2.2 x.1 ∧ Merge y.2.1 y.2.2 y.1 := forall_and
  by_cases h : ∀ i, Pass (S i)
  · obtain ⟨hx,hy⟩ := e.mp h
    simp only [h, ↓reduceIte, Finset.prod_const_one]
    rw [wedgeTensor,wedgeTensor,ite_eq_left hx, ite_eq_left hy]
    change 1 = _ * _ * (_ * crossSign x.1 y.1)
    rw [← hx.add, ← hy.add]
    exact (crossSign_sign _ _ (tapBits S)).symm
  · obtain ⟨i,hi⟩ := not_forall.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]
    symm; by_contra hn
    rw [← Ne.eq_def, mul_ne_zero_iff, mul_ne_zero_iff, wedgeTensor_iff,wedgeTensor_iff] at hn
    exact h (e.mpr hn.1)

variable (d : Side) (h t u : ℝ)

local notation "X" => wall t
local notation "Y" => loc (d.sign*h/2) u
local notation "Z" => loc (d.sign*h) t

lemma port_local (p : Q → Bit) :
    ((tapLayout Q d h t u).pow n).Local (stage n X Y Z) (port p) :=
  fun _ _ _ hs => ⟨fun e => funext (fun i => congrArg p ((hs i).1 e)),
    fun e => funext (fun i => congrArg p ((hs i).2.1 e)),
    fun e => funext (fun i => congrArg bit ((hs i).2.2 e))⟩

lemma correction_pure :
    ((tapLayout Q d h t u).pow n).Pure correction := by
  have hx := port_local (n := n) d h t u Prod.fst
  have hy := port_local (n := n) d h t u Prod.snd
  exact Layout.Pure.mul
    (Layout.At.pure (s := X) (fun _ _ hs => congrArg₂ crossSign
      ((hx _ hs).2.1 rfl) ((hy _ hs).2.1 rfl)))
    (Layout.At.pure (s := Z) (fun _ _ hs => congrArg₂ crossSign
      ((hx _ hs).1 rfl) ((hy _ hs).1 rfl)))

lemma bills (p : ℝ) (S : Seq n) :
    total (tapScore (p+p)) n S =
      bill 0 (-p) (port Prod.fst S) + bill 0 (-p) (port Prod.snd S) := by
  simp only [total,tapScore,bill,port,zero_mul,zero_add,hammingWeight]
  rw [← add_mul,Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  cases e : (S i).2.2
  · simp [tapBits,bit,e]
  · simp only [tapBits,bit,e,Bool.cond_true,val_one]; simp

lemma bound {v : Profile} (ht : v.Tight) (hc : Conic v) (p : ℝ) :
    fee v (tapLayout Q d h t u) (tap 0 1) (tapScore (p+p)) ≤
      2 * trio (X,0) (Y,-p) (Z,0) := by
  apply ge_of_tendsto ((wedgeTensor_limit ht hc X Y Z 0 (-p)).const_mul _)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← mul_div_assoc, le_div_iff₀' (by positivity), ← fee_pow]
  have hs := bill_score X Y Z 0 (-p) n
  rw [two_mul, wedgeCost, ← fee_mul v hs hs (wedgeTensor_nonzero _) (wedgeTensor_nonzero _)]
  refine fee_of_rate_le ?_ (rate_pull_mul v (hs.prod hs)
    ((port_local d h t u Prod.fst).prod (port_local d h t u Prod.snd))
    (correction_pure d h t u) realize (fun S _ => (bills p S).le))
  exact Function.ne_iff.mpr ⟨fun _ => (0,0,false), by simp [tap]⟩

end Double

open Logistic

theorem MidpointBound.of_estimates : MidpointBound := by
  let C := max 4 (32*volumeCost)
  have hc4 : 4 ≤ C := le_max_left ..
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) hc4
  refine ⟨C, hC, ?_⟩
  intro v ht hc X _ hx i j hij d h t u a hh ha
  rw [Double.reindex hx hij, show a*|t-u| = a/2*|t-u| + a/2*|t-u| by ring]
  refine (Double.bound d h t u ht hc _).trans
    ((mul_le_mul_of_nonneg_left (trio_tap d h t u (a/2) hh) (by norm_num)).trans ?_)
  calc
    _ = h*log 4 + 32*volumeCost * (t-u)^2 / h * exp (-a/4) := by
      rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
      ring_nf
    _ ≤ _ := by
      rw [neg_div,neg_div]
      have hCV : 32*volumeCost ≤ C := le_max_right ..
      gcongr

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost
