module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Facet
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Reed.Tilt
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Making the lightness bounds -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open Fock
open scoped Ac
open Fock Recording Obstruction

variable {C M E : Ac.{0}} [Abel C] [Abel M] [Abel E] [Tensor C]
variable {A : Auditorium C M} {b : Reed E}
variable {I L : Type} [Fintype I]


abbrev reed (A : Auditorium C M) : Reed M := ⟨A.b,A.m,A.valid⟩

lemma act_amount (A : Auditorium C M) (X Y) :
    A.m (A.w.act X Y) = A.r X * A.m Y := by
  rw [←A.r_see,A.r.iso (A.w.over X Y),A.r_mul,A.r_see]

namespace Facet

variable {c δ N H S : ℝ} {f : Facet A b I}

omit [Fintype I] in
lemma softRoll (f : Facet A b I) (ξ) {X a} (s : b.Soft X a) :
    (reed A).Soft (f.roll ξ X) a :=
  (one_mul a) ▸ s.map zero_le_one (f.scales ξ) (f.exact ξ)
    (fun X => (f.rank ξ X).trans (one_mul _).symm)

lemma softAct (X) {Y a} (s : (reed A).Soft Y a) :
    (reed A).Soft (A.w.act X Y) (A.r X * a) :=
  s.map (A.r.nonneg X) (A.scales X) (A.good.act_exact.left X) (act_amount A X)

/-- v a budget after dividing by rank (0 if rank zero). -/
def tab (S r a : ℝ) : ℝ := 2*S*a / r

lemma tab_le {S r a : ℝ} (s : 0 < S) (r0 : 0 ≤ r) (a0 : 0 ≤ a) :
    0 ≤ tab S r a ∧ tab S r a * r ≤ 2*S*a := by
  have p := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) s.le) a0
  refine ⟨div_nonneg p r0,?_⟩
  rcases r0.eq_or_lt with w|w
  · rw [←w,mul_zero]; exact p
  · exact (div_mul_cancel₀ _ w.ne').le


lemma light (f : Facet A b I) (ξ) {B : Book M I L}
    (tilt : ∀ l x, InCube x → (reed A).Tilt (B.deg l x))
    (n : 0 ≤ N) (h : 64 ≤ H) (s : 64+2*N ≤ S)
    {X a} (hi : b.hi (-N) X) (lo : b.lo 16 X) (soft : b.Soft X a) :
    B.Light A.w A.r H S (tab S (b.r X) a) (f.roll ξ X) := by
  intro l x hx Y
  simp_rw [A.r_see]
  let Z := A.w.act Y (f.roll ξ X)
  have hi' : (reed A).hi (-N) Z := (A.scales Y).hi ((f.scales ξ).hi hi)
  have lo' : (reed A).lo 16 Z := (A.scales Y).lo ((f.scales ξ).lo lo)
  have lower (U : Sb Z) := (tilt l x hx).dn n ((reed A).ok.hi_epi U.proj_epic hi')
  have dn (U : Sb Z) : -(S * A.m U.quot) ≤ B.deg l x U.quot := by
    rw [←neg_mul]
    exact (mul_le_mul_of_nonneg_right (neg_le_neg s) (A.m.nonneg _)).trans (lower U)
  refine ⟨⟨fun U =>
    ((tilt l x hx).up ((reed A).ok.lo_monoMap U.incl_monic lo')).trans
      (mul_le_mul_of_nonneg_right h (A.m.nonneg _)),dn⟩,?_⟩
  intro U
  rw [act_amount,f.rank]
  by_cases zero : b.r X = 0
  · have w := A.m.add U.short
    rw [act_amount,f.rank,zero] at w
    have d := dn U
    have u : A.m U.quot = 0 := by linarith [A.m.nonneg U.obj,A.m.nonneg U.quot]
    rw [u] at d
    rw [u,zero]
    simpa using d
  · have eq : tab S (b.r X) a / S * (A.r Y * b.r X) = 2 * (A.r Y * a) := by
      have ns : S ≠ 0 := by linarith only [n,s]
      unfold tab
      field_simp
    rw [eq]
    exact (sub_le_sub (neg_le_neg (mul_le_mul_of_nonneg_right h (A.m.nonneg _))) le_rfl).trans
      ((tilt l x hx).tail ((softAct Y (f.softRoll ξ soft)).epi U.proj_epic))


lemma book (f : Facet A b I) {d : L → E → ℝ} (reads : ∀ l, f.Tilts (d l) c δ)
    (Y : L → E) (δ0 : 0 ≤ δ) {m : ℝ} (hm : |m| ≤ 16) (h : 64 ≤ H) :
    ∃ B : Book M I L, B.Valid A.w A.r H δ ∧
      (∀ l x, InCube x → (reed A).Tilt (B.deg l x)) ∧
      (∀ ξ X, B.base (f.roll ξ X) = b.deg X - m * b.r X) ∧
      ∀ ξ l, B.increment l (corner ξ) (f.roll ξ (Y l)) = |d l (Y l)|/c := by
  let s l : ℝ := if d l (Y l) < 0 then -1 else 1
  choose z func bounds gets using fun l => reads l (s l)
    (by unfold s; split <;> simp)
  let B : Book M I L := ⟨fun V => A.b.deg V - m * A.m V, z⟩
  have tilt (l x) (hx : InCube x) : (reed A).Tilt (B.deg l x) := by
    intro V
    have i : |B.increment l x V| ≤ A.b.mass V/2 :=
      (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hx j)).trans (bounds l V).1)
    have t (w : ℝ) (lw : w ≤ 16) := mul_le_mul_of_nonneg_right lw (A.m.nonneg V)
    change |A.b.deg V - m*A.m V + B.increment l x V - A.b.deg V| ≤ A.b.mass V/2 + 16*A.m V
    rw [abs_le]
    constructor
    · linarith only [abs_le.mp i,t m (abs_le.mp hm).2]
    · linarith only [abs_le.mp i,t (-m) (neg_le.mp (abs_le.mp hm).1)]
  refine ⟨B, ⟨⟨?_,?_⟩,func,?_⟩,tilt,?_,?_⟩
  · intro V W Z _ _ short
    dsimp only [B]
    rw [A.valid.adds short,A.m.add short]; ring
  · intro X Y
    dsimp only [B]
    have e := (A.scales X).deg Y
    change A.b.deg (A.w.act X Y) = _ at e
    rw [e,act_amount]; ring
  · intro l x hx V
    obtain ⟨U,p⟩ := (tilt l x hx).pay V
    rw [A.r_see]
    have w := p.trans (sub_le_sub (add_le_add
      (mul_le_mul_of_nonneg_right (show 17 ≤ H by linarith) (A.m.nonneg _)) le_rfl) le_rfl)
    exact ⟨U,(bounds l V).1.trans w,fun j => ((bounds l V).2 j).trans
      (mul_le_mul_of_nonneg_left w δ0)⟩
  · intro ξ X
    dsimp only [B]
    rw [(f.scales ξ).deg,one_mul,f.rank]
  · intro ξ l
    refine (gets l ξ _).trans ?_
    unfold s
    split
    · rename_i w; simp [abs_of_neg w]
    · rename_i w; simp [abs_of_nonneg (le_of_not_gt w)]

end Facet

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
