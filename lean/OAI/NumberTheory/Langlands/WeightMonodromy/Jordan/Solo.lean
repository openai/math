module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Feedback
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voice.SoloEdge

/-!
# One-place bound and rigidity

Combines the recurrence argument and extraction. See
`Solo.free` and `Solo.root`. The medium and large precisions
are sufficiently large multiples of n and of 2^n; their only
price is to require very deep labels. The short precision
fixes the common multiplier on box sizes, with growth rate
small compared to `log 2` since that is where we're going to
get our Jordan savings.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open NumberField Filter Polynomial ArithmeticGeometry.Langlands.Word

variable {G E K ι : Type} [Group G] [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] [Fintype ι]
  {S : Script G E} {V : Voice S K ι}

namespace Solo

open ArithmeticGeometry.Langlands

open Feedback Real Dial

private def tempo : ℝ := log (4/3)
private theorem pos : 0 < tempo := log_pos (by norm_num)

variable (V)

private def prefixLen (n : ℕ) := atSlope V.c tempo n

private theorem ready {p : E[X]} (hp : Whole p) {m} (le : p.natDegree ≤ m) :
    ∀ᶠ n in atTop, Score S m n (V.c.base ^ prefixLen V n) p := by
  filter_upwards [overtake (a := 4/3) (b := 3/2) (by norm_num) (by norm_num)
    (V.c.base * (S.loss m * volume p))] with n win
  refine ⟨hp,le,?_⟩
  have sn := pow_nonneg (zero_le_one.trans (le_max_right S.speed 1)) m
  refine (mul_le_mul_of_nonneg_right (upper V.c pos n) (mul_nonneg sn (volume_nn p))).trans ?_
  rw [mul_comm tempo, exp_nat_mul, tempo, exp_log (by norm_num), mul_assoc, mul_comm]
  exact win.le

private theorem depth (k D J : ℕ) :
    ∃ C : ℕ, J ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      prefixLen V n + k ≤ C*n ∧ C*n + k ≤ C*2^n ∧
      V.c.base ^ prefixLen V n * S.speed ^ (D*n) ≤ V.c.base ^ (C*n) := by
  obtain ⟨a,ha⟩ := linear V.c tempo
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt (S.speed ^ D) V.c.one_lt_base
  let C := a + b + k + J
  refine ⟨C,by omega,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have le : prefixLen V n + b*n + k ≤ C*n := by
    dsimp [C,prefixLen]
    rw [add_mul,add_mul,add_mul]
    have := ha n
    have := Nat.mul_le_mul_left k hn
    omega
  refine ⟨by omega,?_,?_⟩
  · refine le_trans ?_ (Nat.mul_le_mul_left C (show n+1 ≤ 2^n from n.lt_two_pow_self))
    rw [mul_add,mul_one]; omega
  · refine le_trans ?_ (pow_le_pow_right₀ V.c.one_lt_base.le
      (show prefixLen V n + b*n ≤ C*n by omega))
    rw [pow_add,pow_mul,pow_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (pow_nonneg S.speed_pos.le _) hb.le _) (pow_nonneg V.c.base_pos.le _)

variable {V} (hv : V.Good) [Nonempty ι]
  {perm : Permit} (live : S.LiveTwo perm) (ext : TwoExtraction perm)

private theorem leaks {t s j : ℕ} {δ} {p : E[X]} {g : G} (ht : t ≤ s)
    {B : Set (ι → Word K s)} (vis : Visible (Word.reduce ht).toRingHom δ B)
    (zero : ∀ x ∈ B, V.note p s g ⬝ᵥ x = 0)
    (beats : δ < log (Nat.card (Word K (t-j))))
    (τ : Word K (t-j) → ι → Word K t)
    (inj : Function.Injective (fun a ↦ V.note p t g ⬝ᵥ τ a)) :
    False := by
  obtain ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,a,b,ne,e⟩ := Ratio.collision _
    (vis.dense (Nat.sub_le _ _) beats) τ
  apply ne
  apply inj
  rw [← sub_eq_zero, ← dotProduct_sub, ← e, dotProduct_sub]
  change V.note p t g ⬝ᵥ (Word.reduce ht ∘ x) - V.note p t g ⬝ᵥ (Word.reduce ht ∘ y) = 0
  rw [← Voice.reduce_note_dot, ← Voice.reduce_note_dot, zero x hx, zero y hy, sub_self]

include hv live ext

theorem free : V.Free := by
  intro p q hp hq save
  by_contra nz
  obtain ⟨j,track⟩ := hv.note_track hp nz
  obtain ⟨d,k,-,⟨A⟩⟩ := casting hv hv 0
  obtain ⟨D,hD⟩ := live
  obtain ⟨J,hJ⟩ := save D
  obtain ⟨C,le,dep⟩ := depth V k D J
  let m := max p.natDegree q.natDegree
  suffices e : ∀ᶠ _ : ℕ in atTop, False from e.exists.choose_spec
  filter_upwards [
    hD m (k+1) C,
    ext V.c V.v k d C (Slots m) (Slots m) (tempo/2) (half_pos pos),
    hJ, dep, Dial.eventually_ge V.c pos k, Dial.beats V.c pos j,
    ready V hp (le_max_left _ q.natDegree),
    ready V hq (le_max_right p.natDegree _)]
    with n live extract bounce depth kt beats sp sq
  obtain ⟨a,b,link,ok,P,Q,small,large,twin⟩ := live
  obtain ⟨ds,dl,cheap⟩ := depth
  have ht : prefixLen V n ≤ C*n := (Nat.le_add_right _ k).trans ds
  have hs : C*n ≤ C*2^n := (Nat.le_add_right _ k).trans dl
  have good := A.two hv small large twin ht hs kt
    ((Nat.le_sub_iff_add_le' ht).mpr ds) ((Nat.le_sub_iff_add_le' hs).mpr dl)
    le_rfl le_rfl le_rfl cheap
  obtain ⟨fam,fam',ret,zero⟩ := leak hv small large twin hs le_rfl le_rfl
    (pow_nonneg V.c.base_pos.le _) sp sq
    (bounce _ _ (Nat.mul_le_mul_right _ le) (Nat.mul_le_mul_right _ le)) A.seed
  obtain ⟨o,vis⟩ := extract ht hs le_rfl le_rfl ok _ _ good ret
  obtain ⟨g,hg⟩ := zero o
  obtain ⟨τ,inj⟩ := track _ beats.1 g
  exact leaks ht vis (fun x h ↦ hg x h.1 h.2) beats.2 τ inj

theorem root {f : E[X]} (hf : f.map V.c.emb = V.wind.mu)
    {a : E} (ha : f.IsRoot a) :
    IsIntegral ℤ a ∧ (∀ σ : E →+* ℂ, ‖σ a‖ ≤ S.speed) ∧
      ((∀ σ : E →+* ℂ, ‖σ a‖ = S.speed) → f.rootMultiplicity a ≤ 1) :=
  (free hv live ext).root hv hf ha

end Solo
end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
