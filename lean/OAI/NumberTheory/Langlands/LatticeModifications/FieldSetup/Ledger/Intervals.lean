module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Book
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet

/-!
# Reading the sheet by accumulated products

Identity in a free commutative group would do: no assumptions on the
sequence β here. We telescope bands. The shutter lower endpoints in
the nonscalar contribution cancel by the sum of cocharacters.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger

open ArithmeticShtukas.Pulse Tori Filter

variable {G : Type} [CommGroup G]

def cross (e n : ℤ) : ℤ :=
  (if n < e then 1 else 0) - (if n < 0 then 1 else 0)

/-- Summability in the discrete topology for a pairing against β. -/
def Tot (β : ℤ → G) (f : ℤ → ℤ) (x : G) : Prop :=
  ∀ᶠ s : Finset ℤ in atTop, ∏ n ∈ s, β n ^ f n = x

namespace Tot

variable {β : ℤ → G} {f g : ℤ → ℤ} {x y : G}

lemma plus (hf : Tot β f x) (hg : Tot β g y) : Tot β (fun n => f n + g n) (x*y) := by
  filter_upwards [hf,hg] with s hs hs'
  simp only [zpow_add, Finset.prod_mul_distrib, hs, hs']

lemma minus (hf : Tot β f x) (hg : Tot β g y) : Tot β (fun n => f n - g n) (x/y) := by
  filter_upwards [hf,hg] with s hs hs'
  simp only [zpow_sub, ←div_eq_mul_inv, Finset.prod_div_distrib, hs, hs']

lemma scale (hf : Tot β f x) (c : ℕ) : Tot β (fun n => f n * c) (x^c) := by
  filter_upwards [hf] with s hs
  simp only [zpow_mul, Finset.prod_pow, hs, zpow_natCast]

lemma sum {I : Type} [Fintype I] {f : I → ℤ → ℤ} {x : I → G}
    (h : ∀ i, Tot β (f i) (x i)) :
    Tot β (fun n => ∑ i, f i n) (∏ i, x i) := by
  unfold Tot at *
  filter_upwards [eventually_all.mpr h] with s hs
  simp only [pow_sum]
  rw [Finset.prod_comm]
  simp [hs]

lemma cross (β : ℤ → G) (e : ℤ) : Tot β (Ledger.cross e) (oprod β e) := by
  induction e using int_ind with
  | zero =>
    unfold Tot Ledger.cross
    simp
  | succ n =>
    unfold Tot
    rw [oprod_add_one]
    apply eventually_congr
    filter_upwards [eventually_ge_atTop ({n} : Finset ℤ)] with s hs
    have eq (m : ℤ) : β m ^ Ledger.cross (n+1) m =
        β m ^ Ledger.cross n m * (if m = n then β m else 1) := by
      rw [show Ledger.cross (n+1) m = Ledger.cross n m + if m = n then 1 else 0 by
        unfold Ledger.cross; split_ifs <;> omega, zpow_add]
      split <;> simp
    have mem : n ∈ s := hs (by simp)
    simp only [eq, Finset.prod_mul_distrib]
    simp [mem]

lemma weighted (β : ℤ → G) (w : ℤ → ℤ) (e : ℤ) :
    Tot β (fun n => w n * Ledger.cross e n) (oprod (fun n => β n ^ w n) e) := by
  simpa only [Tot, zpow_mul] using cross (fun n => β n ^ w n) e

end Tot


variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {J : Type}
variable (L : S.Ledger J) (T : l.Stop J) (d d' : S.Dial)

def shutterNum (p : Nat.Primes) (u : ℝ) := after p shutter u

def index (u : ℝ) (i : S.Leg) (w : Part) :=
  T.k i + after p (d'.read T.a.step w i) u

def wt (l : S.Scope p) (a : S.Main) (i : S.Leg) (n : ℤ) : ℤ :=
  S.weight (L.η i) (((S.colorPerm l.theta)^n)⁻¹ a)

def weightCross (u : ℝ) (a : S.Main) (i : S.Leg) (n : ℤ) : ℤ :=
  L.wt l a i n * cross (index T d' u i a.1) n

def scalarEval {A : Type} [CommGroup A] (u : ℝ) (i : S.Leg) (f : ℤ → A) : A :=
  let g r := f (T.k i + after p r u) / f (shutterNum p u)
  g (d'.t₂ i) * g (d'.t₃ i) * g (d'.extra (.inl i)) ^ d'.power (.inl i)

def scalarCross (u : ℝ) (i : S.Leg) (n : ℤ) : ℤ :=
  let g r := cross (T.k i + after p r u) n - cross (shutterNum p u) n
  g (d'.t₂ i) + g (d'.t₃ i) + g (d'.extra (.inl i)) * d'.power (.inl i)

variable {L T d d'} {B : Finset Nat.Primes}

lemma hi_sheet (L : S.Ledger J) (d : S.Dial) (j x) (s : L.Strip d) :
    ((L.book d j).sheet x).hi s =
      d.stamp s.2.1 s.2.2.1 + L.time x s.2.1 - j := by
  change _ - j + ((L.packet _).map (clocks x)).getD 0 = _
  rw [sub_add_eq_add_sub]
  unfold time assign
  cases L.packet s.2.1
  · simp
  · rfl

lemma mem_cross (p : Nat.Primes) (u j hi : ℝ) (h : shutter-j ≤ hi-j)
    (n : ℤ) :
    (if u + n * Digit.logP p ∈ Set.Ioc (shutter-j) (hi-j) then (1:ℤ) else 0) =
      cross (after p hi (u+j)) n - cross (shutterNum p (u+j)) n := by
  simp only [Set.mem_Ioc, cross, shutterNum, after_move, lt_after]
  split_ifs <;> grind

open Classical in
lemma turn_sum (L : S.Ledger J) (l : S.Scope p) (d j x)
    (hf : (L.bands d j).Forward (clocks x)) (u n a) :
    (((L.book d j).sheet x).turn (Digit.logP p) (S.colorPerm l.theta) n u a : ℤ) =
      ∑ s : L.Strip d, if s.1 = ((S.colorPerm l.theta ^ n)⁻¹ a) then
        cross (after p (d.stamp s.2.1 s.2.2.1 + L.time x s.2.1) (u+j)) n -
          cross (shutterNum p (u+j)) n else 0 := by
  rw [Sheet.turn, Sheet.count, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp only [ite_and, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Sheet.band, hi_sheet]
  have h : shutter-j ≤ d.stamp s.2.1 s.2.2.1 + L.time x s.2.1 - j := by
    rw [←hi_sheet]
    exact hf _
  rw [←mem_cross p u j _ h n]
  congr 2

set_option backward.isDefEq.respectTransparency.types false in
lemma At.read (hat : L.At T d d') (i w) :
    d.read L.step w i + L.time T.x i =
      d'.read T.a.step w i + T.k i * Digit.logP p := by
  unfold Dial.read
  rw [hat.reads i]
  simp only [Step.map]
  split
  · exact hat.t₃ i
  · exact hat.t₁ i

lemma wt_sum (h : L.OK B) (l : S.Scope p) (a n) : ∑ i, L.wt l a i n = 0 := weight_zero h _

lemma turn (h : L.OK B) (hat : L.At T d d') (j)
    (hf : (L.bands d j).Forward (clocks T.x)) (u n a) :
    (((L.book d j).sheet T.x).turn (Digit.logP p) (S.colorPerm l.theta) n u a : ℤ) =
      ∑ i, (scalarCross T d' (u+j) i n - weightCross L T d' (u+j) a i n) := by
  rw [turn_sum L l _ _ _ hf]
  let f i r := cross (after p (r + L.time T.x i) (u+j)) n - cross (shutterNum p (u+j)) n
  apply (sum_strip d h _ f).trans
  let z := cross (shutterNum p (u+j)) n
  rw [←add_zero (∑ i, (scalarCross T d' _ i n - weightCross L T d' _ a i n)),
    ←zero_mul z, ←wt_sum h l a n, Finset.sum_mul, ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have fst : ((S.colorPerm l.theta ^ n)⁻¹ a).1 = a.1 := by
    rw [←map_zpow, ←map_inv, colorPerm_apply]
  simp only [f, z, scalarCross, weightCross, wt, index, fst, hat.t₂, hat.t₃, hat.read,
    ←hat.power, after_turn, add_comm _ (T.k i)]
  rcases (d.power (.inl i)).eq_zero_or_pos with he|hp
  · rw [he, Nat.cast_zero]
    ring
  · rw [hat.extra i hp, after_turn, add_comm _ (T.k i)]
    ring

lemma scalar_tot (T : l.Stop J) (d') (u i) (β : ℤ → G) :
    Tot β (scalarCross T d' u i) (scalarEval T d' u i (oprod β)) := by
  unfold scalarCross scalarEval
  refine Tot.plus (Tot.plus ?_ ?_) (Tot.scale ?_ _)
  all_goals exact Tot.minus (Tot.cross ..) (Tot.cross ..)

/-- Accumulated product formula for the unfolded sheet with recut. -/
theorem fold (h : L.OK B) (hat : L.At T d d') (j)
    (hf : (L.bands d j).Forward (clocks T.x)) (u a) (β : ℤ → G) :
    ((L.book d j).sheet T.x).fold (Digit.logP p) (S.colorPerm l.theta) β u a =
      (∏ i, scalarEval T d' (u+j) i (oprod β)) /
      ∏ i, oprod (fun n => β n ^ L.wt l a i n) (index T d' (u+j) i a.1) := by
  have htot := Tot.minus
    (Tot.sum fun i => scalar_tot T d' (u+j) i β)
    (Tot.sum fun i => Tot.weighted β (L.wt l a i) (index T d' (u+j) i a.1))
  obtain ⟨s,hs,hprod⟩ := ((eventually_ge_atTop
    (((L.book d j).sheet T.x).roll (Digit.logP p) u)).and htot).exists
  rw [←hprod, Sheet.fold_eq _ _ _ (Digit.logP_pos _) hs]
  apply Finset.prod_congr rfl
  intro n _
  rw [←zpow_natCast, turn h hat j hf, Finset.sum_sub_distrib]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger
