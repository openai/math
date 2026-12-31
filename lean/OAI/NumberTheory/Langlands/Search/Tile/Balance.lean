module

public import OAI.NumberTheory.Langlands.Search.Tile.Kits.OK.Causal
public import OAI.NumberTheory.Langlands.Search.Voice

/-!
# Budget balance for search costs

Given a supermodular utility function J (later: pairing against a normalized
test score), we track the value per unit rank at each cell-path tube.

The bill for a leaf is a bump-weighted mean of utility density over target
pixels. To control this under terminal mass we use a virtual path with
uniform winner positions (block and stratum) and uniform tints permuting
label copies on every axis. Only central cells contribute here, so actual
paths can be replaced by ideal paths given their paint.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile
open Wald
open scoped BigOperators

structure Meter (L : Type) [CompleteLattice L] [Ranked L] where
  val : L → ℝ
  bot : val ⊥ = 0
  mono : Monotone val
  lipschitz {A B} : A ≤ B → val B - val A ≤ rk B - rk A
  supermod (A B) : val A + val B ≤ val (A ⊓ B) + val (A ⊔ B)

variable {g n k : ℕ} {r : Run g n k} {L : Type} [CompleteLattice L] [Ranked L]

namespace Meter
variable (J : Meter L)

def total := J.val ⊤ / den L

def gain (p : Tube g n L) := J.val p.top - J.val p.bot

def density (p : Tube g n L) := J.gain p / p.width

lemma gain_nonneg (p : Tube g n L) : 0 ≤ J.gain p :=
  sub_nonneg.mpr (J.mono p.le)

lemma gain_le (p : Tube g n L) : J.gain p ≤ p.width :=
  J.lipschitz p.le

lemma density_nonneg (p : Tube g n L) : 0 ≤ J.density p :=
  div_nonneg (J.gain_nonneg p) p.width_nonneg

lemma density_le (p : Tube g n L) : J.density p ≤ 1 :=
  div_le_one_of_le₀ (J.gain_le p) p.width_nonneg

lemma density_mul (p : Tube g n L) : J.density p * p.width = J.gain p := by
  by_cases h : p.width = 0
  · rw [h, mul_zero]
    exact le_antisymm (J.gain_nonneg p) ((J.gain_le p).trans_eq h)
  · exact div_mul_cancel₀ _ h

variable [CutOK L]

lemma root_density : J.density (Tube.root : Tube g n L) = J.total := by
  rw [density, Tube.root_width, gain]
  simp [Tube.top, Tube.root, J.bot, total]

lemma total_nonneg : 0 ≤ J.total :=
  (J.root_density (g := 0) (n := 0)) ▸ J.density_nonneg _

lemma total_le : J.total ≤ 1 :=
  (J.root_density (g := 0) (n := 0)) ▸ J.density_le _

end Meter

def reward (b : Bin n) (x : Cell g n) : ℝ := mask (Center b x) * ψ x

lemma reward_nonneg (b : Bin n) (x : Cell g n) : 0 ≤ reward b x :=
  mul_nonneg (mask_nonneg _) (ψ_nonneg _)

lemma reward_le (b : Bin n) (x : Cell g n) : reward b x ≤ 1 :=
  (mul_le_of_le_one_left (ψ_nonneg _) (mask_le_one _)).trans (ψ_le _)

lemma avg_reward (s : Win g n) :
    (𝔼 x : Cell g n, reward s.1 x) ≤ mean g n / 2 := by
  rw [← weight_mean s]
  exact avg_mono fun _ => mul_le_mul_of_nonneg_right (mask_mono Center.swath) (ψ_nonneg _)

lemma avg_spike (s : Win g n) : (𝔼 e, spike s e) = mean g n / 2 := by
  rw [avg_prod]
  simp [spike, weight_mean]

lemma mean_nonneg (g n : ℕ) : 0 ≤ mean g n := avg_nonneg ψ_nonneg

def fuel (F : Bin n → Cell g n → ℝ) : ℝ :=
  𝔼 b, 𝔼 x, reward b x * F b x

lemma fuel_mono {F F' : Bin n → Cell g n → ℝ}
    (h : ∀ b x, Center b x → F b x ≤ F' b x) :
    fuel F ≤ fuel F' :=
  avg_mono fun b => avg_mono fun x => by
    by_cases hc : Center b x
    · exact mul_le_mul_of_nonneg_left (h b x hc) (reward_nonneg ..)
    · simp [reward, hc]

namespace Kits

variable (K : Kits g n k) (w : World g n L)

omit [Ranked L] in
/-- Target tube in a virtual path. -/
def trunk (c : Paints g n k) (i : ℕ) (b : Bin n) (x : Cell g n) (π : Tint g n)
    (u : Picks g n k) : Tube g n L :=
  K.main w ((c.tint π).ideal u) b x i

variable (J : Meter L) (c : Paints g n k)

def rate (i : ℕ) (b : Bin n) (x : Cell g n) : ℝ :=
  𝔼 π, 𝔼 u, J.density (K.trunk w c i b x π u)

/-- Virtual potential after i axes. -/
def balance (i : ℕ) : ℝ := fuel (K.rate w J c i)

lemma rate_nonneg (i b x) : 0 ≤ K.rate w J c i b x :=
  avg_nonneg fun _ => avg_nonneg fun _ => J.density_nonneg _

lemma balance_nonneg (i) : 0 ≤ K.balance w J c i :=
  avg_nonneg fun _ => avg_nonneg fun _ => mul_nonneg (reward_nonneg ..) (K.rate_nonneg ..)

section
variable [NeZero k]

lemma rate_le (i b x) : K.rate w J c i b x ≤ 1 :=
  avg_le fun _ => avg_le fun _ => J.density_le _

lemma balance_le [Nonempty (Bin n)] (i) : K.balance w J c i ≤ 1 :=
  avg_le fun _ => avg_le fun _ => (mul_le_of_le_one_left (K.rate_nonneg ..) (reward_le ..)).trans (K.rate_le ..)

lemma rate_zero [CutOK L] (b x) :
    K.rate w J c 0 b x = J.total := by
  simp [rate, trunk, main_zero, Meter.root_density]

lemma balance_zero [CutOK L] (s : Win g n) :
    K.balance w J c 0 ≤ mean g n / 2 * J.total := by
  have : Nonempty (Bin n) := ⟨s.1⟩
  refine avg_le fun b => ?_
  simp_rw [rate_zero]
  rw [← Finset.expect_mul]
  exact mul_le_mul_of_nonneg_right (avg_reward (b,s.2)) J.total_nonneg

end

variable (B : Book r)

/-- Utility of the target pixel. -/
def earning (l : r.Leaf) (e : Pixel g n) : ℝ :=
  J.density (K.main w (B.rigs l e.1) l.bin e.2 (g+1))

def bill (l : r.Leaf) : ℝ :=
  (𝔼 e, spike l.shift e * K.earning w J B l e) / (mean g n / 2)

lemma bill_nonneg (l : r.Leaf) : 0 ≤ K.bill w J B l :=
  div_nonneg (avg_nonneg fun _ => mul_nonneg (weight_nonneg ..) (J.density_nonneg _))
    (by have := mean_nonneg g n; positivity)

lemma bill_le (l : r.Leaf) : K.bill w J B l ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (by have := mean_nonneg g n; positivity)
  rw [← avg_spike l.shift]
  exact avg_mono fun _ => mul_le_of_le_one_right (weight_nonneg ..) (J.density_le _)

/-! ### Terminal estimate -/

variable (l : r.Leaf)

def virtual (x : Cell g n) (z : r.Batch) : ℝ :=
  𝔼 π, J.density (K.trunk w c (g+1) z.1 x π (Book.picks z))

namespace OK
variable {K w c} (h : K.OK w) (hc : c.OK)
include h hc

lemma earning_center (f) {x} (hx : Center l.bin x) :
    (𝔼 π, K.earning w J (B.tint π) l (f,x)) = K.virtual w J c x l.1 := by
  obtain ⟨ρ,hρ⟩ := hc.align (B.paints_ok l f)
  unfold earning virtual
  rw [← avg_comp (Equiv.mulRight ρ) (fun π => J.density (K.trunk w c _ _ _ π _))]
  refine avg_congr fun π => congrArg J.density ?_
  simp only [trunk, Equiv.coe_mulRight, Paints.tint_mul, hρ, ← Book.paints_tint]
  exact h.main_eq_of_paint ((B.tint π).valid l f)
    (((B.tint π).paints_ok l f).valid _) (fun _ => rfl) (fun _ => rfl) le_rfl hx.live

lemma per_leaf :
    (𝔼 π, K.bill w J (B.tint π) l) ≤
      ((𝔼 x, reward l.bin x * K.virtual w J c x l.1) + (g+2) / Search.B n) /
        (mean g n / 2) := by
  simp only [bill, div_eq_mul_inv]
  rw [← Finset.expect_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by have := mean_nonneg g n; positivity)
  rw [Finset.expect_comm]
  simp_rw [← Finset.mul_expect]
  rw [avg_prod]
  refine avg_le fun f => ?_
  rw [← div_eq_mul_inv]
  refine le_trans ?_ (add_le_add le_rfl (avg_lost l.shift))
  rw [← Finset.expect_add_distrib]
  refine avg_mono fun x => ?_
  by_cases hx : Center l.bin x
  · rw [h.earning_center J B l hc f hx, spike, weight, reward,
      mask_pos hx, mask_pos (Center.swath (s := l.shift) hx)]
    exact le_add_of_nonneg_right (mask_nonneg _)
  rw [reward, mask_neg hx, zero_mul, zero_mul, zero_add, spike, weight]
  by_cases hs : Swath l.shift x
  · rw [mask_pos hs, one_mul, mask_pos (And.intro hs hx)]
    refine le_trans ?_ (ψ_le x)
    exact mul_le_of_le_one_right (ψ_nonneg _) (avg_le fun _ => J.density_le _)
  rw [mask_neg hs, zero_mul, zero_mul]
  exact mask_nonneg _

end OK

abbrev Extras (r : Run g n k) := ∀ a, Pos g n × Fin (r.L a)

private def split (r : Run g n k) : Picks g n k × Extras r ≃ r.Winners where
  toFun p a := (((p.1 a).1,(p.1 a).2,(p.2 a).1),(p.2 a).2)
  invFun z := (fun a => ((z a).1.1, (z a).1.2.1), fun a => ((z a).1.2.2, (z a).2))
  left_inv _ := rfl
  right_inv _ := rfl

private lemma batch_virtual [Nonempty r.Batch] (b) (x) :
    (𝔼 u : r.Winners, K.virtual w J c x (b,u)) = K.rate w J c (g+1) b x := by
  obtain ⟨z⟩ := ‹Nonempty r.Batch›
  have : Nonempty (Extras r) := ⟨((split r).symm z.2).2⟩
  rw [← avg_comp (split r), avg_prod]
  change (𝔼 u, 𝔼 _v : Extras r, 𝔼 π, J.density (K.trunk w c (g+1) b x π u)) = _
  simp only [Fintype.expect_const]
  rw [Finset.expect_comm]
  rfl

private lemma virtual_eq (r : Run g n k) [Nonempty r.Batch] :
    (𝔼 z : r.Batch, 𝔼 x, reward z.1 x * K.virtual w J c x z) = K.balance w J c (g+1) := by
  rw [avg_prod]
  refine avg_congr fun b => ?_
  rw [Finset.expect_comm]
  dsimp only
  simp only [← Finset.mul_expect, batch_virtual]

/-- Certified mass over all batches. -/
def pot (r : Run g n k) := Fintype.card r.Batch * r.batchMass

variable {K} {m : r.Leaf → ℝ}

lemma Tickets.mix (hm : K.Tickets r m) (f : r.Batch → ℝ) :
    ∑ l, m l * f l.1 = pot r * 𝔼 z, f z := by
  rw [Fintype.sum_prod_type, pot, mul_right_comm, Fintype.card_mul_expect]
  dsimp only
  simp only [← Finset.sum_mul, hm.batch, ← Finset.mul_sum]
  exact mul_comm ..

lemma Tickets.total (hm : K.Tickets r m) : ∑ l, m l = pot r := by
  rw [Fintype.sum_prod_type]
  simp only [hm.batch, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pot]

variable {w c}

/-- Tinting gives some book whose bill meets the budget. -/
lemma OK.book [Nonempty r.Batch] (h : K.OK w) (hc : c.OK) (hm : K.Tickets r m)
    [Nonempty (Book r)] :
    ∃ B : Book r, ∑ l, m l * K.bill w J B l ≤
      pot r * ((K.balance w J c (g+1) + (g+2) / Search.B n) / (mean g n / 2)) := by
  obtain ⟨B⟩ := ‹Nonempty (Book r)›
  obtain ⟨ρ,hρ⟩ := Finite.exists_min fun π => ∑ l, m l * K.bill w J (B.tint π) l
  refine ⟨B.tint ρ, (le_avg hρ).trans ?_⟩
  rw [Finset.expect_sum_comm]
  simp_rw [← Finset.mul_expect]
  refine (Finset.sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_left (h.per_leaf J B l hc) (hm.nonneg l)).trans_eq ?_

  refine (hm.mix (fun z => ((𝔼 x, reward z.1 x * K.virtual w J c x z) +
    (g+2) / Search.B n) / (mean g n / 2))).trans ?_
  simp only [div_eq_mul_inv, ← Finset.expect_mul, Finset.expect_add_distrib,
    virtual_eq, Fintype.expect_const]

end Kits
end OAI.NumberTheory.Langlands.Search.Tile
