module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.File
public import OAI.NumberTheory.Langlands.Crew

/-!
# Archive sounding

We listen to a sequence of scrolls (files in cabinets).
Here we fix the macro stations (passive-limit readings) at our
three widths and compute budgets relating width to depth.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge
open Sight ArithmeticGeometry.Langlands.Adic EN _root_.Filter
open scoped _root_.Topology

class StationAPI : Prop where
  rig [Env] {p : ℕ} [Fact p.Prime] {B : Blocks p} {t : Run} {J : ℕ}
     (C : Crew B t J) (u) (deck : C.Deck) : Nonempty (C.Station u)

variable [Env] {p : ℕ} [Fact p.Prime]

structure Sonde (B : Blocks p) (t : Run) (J : ℕ) (i : Fin B.r) where
  ε : ℕ → ℝ
  small : Tendsto ε t.u.f (𝓝 0)
  cab (n) : Cabinet (B.Tape (t.s n) J) p ((t.s n).rate p)
  file (n) : File (cab n).signals i (ε n)
  jensen (n) : (file n).m.lens.Jensen (file n).m.ρ (cab n).bank

namespace Sonde

variable {B : Blocks p} {t : Run} {J : ℕ} {i : Fin B.r} (S : Sonde B t J i)

abbrev X := BTProb.windows t.u (fun n => (S.cab n).X)

abbrev M : MotionSeq p t S.X :=
  ⟨S.ε, S.small, fun n => (S.file n).m⟩

abbrev W := S.M.W
abbrev w := S.M.w
abbrev v := S.M.v
abbrev D := S.M.D₁
abbrev E := S.M.D₂

abbrev K := S.D.thenDo S.E

lemma long : S.D.Long := S.M.broad

def energy (n : ℕ) : PosReal :=
  ⟨(t.s n).m ^ 3 / (S.v n : ℝ),
    div_pos (pow_pos (by exact_mod_cast (t.s n).m_pos) _) (S.v n).2⟩

@[implicit_reducible] def C : Crew B t J where
  ε := S.ε
  small := S.small
  skins n := (S.file n).skins
  cab := S.cab
  energy := S.energy
  active := S.M.A
  plain := S.M.L.plain
  batch := S.M.B
  label n := (S.file n).m.label
  L := ℕ → Gp p
  shift g n := (localPlace p).galMap (g n)

def deck : S.C.Deck :=
  fun g => S.M.L.patch (S.M.rotate g)

variable [StationAPI] in
@[implicit_reducible] def atWidth (u) : S.C.Station u :=
  { Classical.choice (StationAPI.rig S.C u S.deck) with patch := S.deck }

section
variable [StationAPI]

abbrev broad := S.atWidth S.W
abbrev terminal := S.atWidth S.w
abbrev center := S.atWidth S.v

lemma broad_full (l) : (S.broad.patch l).Full S.W := (S.M.full_W l).full
lemma terminal_full (l) : (S.terminal.patch l).Full S.w := (S.M.full_w l).full
lemma center_full (l) : (S.center.patch l).Full S.v := (S.M.full_v l).full
end

lemma v_energy (n) :
    (S.v n : ℝ) * S.C.energy n = (t.s n).m ^ 3 :=
  mul_div_cancel₀ _ (S.v n).2.ne'

lemma center_bound (h : ℝ) : ∀ᶠ n in t.u.f,
    (h * S.v n) * (p * (S.C.energy n : ℝ)) ≤ (t.s n).center := by
  have hm : Tendsto (fun n => ((t.s n).m : ℝ) ^ 13) t.u.f atTop :=
    (tendsto_pow_atTop (by decide)).comp (tendsto_natCast_atTop_atTop.comp t.m_top)
  filter_upwards [hm.eventually (eventually_ge_atTop (h * p))] with n hn
  rw [mul_mul_mul_comm, S.v_energy, Stage.center, Nat.cast_pow]
  rw [show 16 = 13 + 3 from rfl, pow_add]
  exact mul_le_mul_of_nonneg_right hn (by positivity)

lemma terminal_bound (h : ℝ) : ∀ᶠ n in t.u.f,
    (h * S.w n) * (p * (S.C.energy n : ℝ)) ≤ (t.s n).terminal p := by
  filter_upwards [S.center_bound h] with n hn
  have hw : (S.w n : ℝ) = (t.s n).denom p * S.v n := (S.file n).m.w_eq
  have he : (t.s n).terminal p = (t.s n).denom p * (t.s n).center := by
    unfold Stage.terminal Stage.denom Stage.center; ring
  rw [hw, he, Nat.cast_mul, mul_left_comm h, mul_assoc]
  exact mul_le_mul_of_nonneg_left hn (by positivity)

lemma center_budget (h : ℝ) (hh : 0 < h) : ∀ᶠ n in t.u.f,
    ((t.s n).b : ℝ) ≤ p * ((h * S.v n) * S.C.energy n) := by
  have hm : Tendsto (fun n => p * h * (t.s n).m) t.u.f atTop :=
    (tendsto_natCast_atTop_atTop.comp t.m_top).const_mul_atTop
      (mul_pos (by exact_mod_cast (Fact.out (p := p.Prime)).pos) hh)
  filter_upwards [hm.eventually (eventually_ge_atTop 1)] with n hn
  rw [mul_assoc h, S.v_energy, pow_succ', ← mul_assoc, ← mul_assoc]
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hn)
  exact_mod_cast (S.file n).m.b_le

end Sonde
end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge
