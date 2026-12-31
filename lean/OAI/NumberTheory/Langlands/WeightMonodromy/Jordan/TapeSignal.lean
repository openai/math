module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Cargo
public import OAI.NumberTheory.Langlands.Tile.Peek
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Admit
import Mathlib.Tactic.Module
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Sight

/-!
# Recovering admissions from frame lines

If a reading is recovered by lines in a stripe from base, its body
is admitted at the sum of the line multiplicities, assuming all
those multiplicities equal.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

variable {P : Pad} {I : Tags}

/-- Signal for a kernel (flag reading). -/
abbrev signal (R : Kernel P) : Read P.paper I := scan (blanket R)

lemma signal_same (R : Kernel P) (n) (i : I n) (x y) :
    (signal R n i).part.same x y ↔ ∀ k, x k - y k ∈ R n :=
  sense_same (plain R) ..

lemma signal_antitone : Antitone (signal (P := P) (I := I)) :=
  fun _ _ h => sense_antitone (fun n _ => h n)

namespace Fee

variable {T : Tube.{0}}

/-- Collecting extra fees for m lines, plus m-1 copies of base. -/
lemma extra_many (F : Fee P) (S : Sheet T P.paper I) {m j : ℕ} (hm : 0 < m) (hj : 0 < j) :
    Near ((m-1) • S.flag F.base + m • F.extra S j) (F.extra S (m*j)) := by
  obtain ⟨p,r,t,-,hs,-⟩ := F.adapt_one (good_zero (I := I))
  apply ((hs.base.pos S |>.smul (m-1)).add ((hs.extra S j).smul m)).compare (hs.extra S _)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [Nat.succ_sub_one, Nat.succ_sub_one, Nat.mul_succ, Nat.succ_eq_add_one, Nat.succ_eq_add_one,
    ← Nat.add_assoc, Nat.add_sub_cancel]
  module

variable {ι : Type} [Fintype ι] [Nonempty ι] {J : ι → Tags}
variable {X : Atlas T P.paper} {C : X.Shape I} {D : ∀ i, X.Shape (J i)}
variable {f : ∀ i, Route (J i) I}
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {F : Fee P} {z : Pt T} {ρ : H}

lemma listen (law : Framed X) (arr : ∀ i, X.Arrow (D i) C (f i)) (hz : Bd z)
    {b L} (h : Concert K .line f (signal F.base) b L)
    {B} (hb : Hides b B) (hi : B ≤ blanket F.base)
    {j} (hj : 0 < j)
    (ha : ∀ i, ∃ A, Hides (L i) A ∧ F.Admits (X.sheet (D i)) z ρ A j) :
    F.Admits (X.sheet C) z ρ B (Fintype.card ι * j) := by
  let m := Fintype.card ι
  have hm : 0 < m := Fintype.card_pos
  let S := X.sheet C
  let E := F.extra S j
  refine ⟨hb.good, hi, mul_pos hm hj, ?_⟩
  have band := law arr h (signal_antitone F.le) le_rfl (j-1) (j*F.bonus) hz
  calc
    ↑(m*j) * ρ = ∑ _i : ι, (j : H) * ρ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, Finset.card_univ, Nat.cast_mul]
    _ ≤ ∑ i, z ⬝ ((X.sheet (D i)).ev (lit (L i)) + E) :=
      Finset.sum_le_sum fun i _ => by
        obtain ⟨A,hA,ad⟩ := ha i
        have extra : Near E (F.extra (X.sheet (D i)) j) := (X.finer (arr i)).extra F j
        exact ad.bound.trans_eq (((hA.pos _).add extra.symm).pr' hz)
    _ ≤ z ⬝ (S.ev (lit b) + ((m-1) • S.flag F.base + m • E)) := band
    _ = z ⬝ F.test S B (m*j) :=
      ((hb.pos S).symm.add (F.extra_many S hm hj)).pr' hz

end Fee

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

end
end

/-! Tile prefix signals and sharp boxes. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

variable {S : Spindle} {d : Dial} {I : Tags} {T : Tube.{0}}

namespace Tape

open LinearAlgebra.Langlands

variable (t : Tape S d)

lemma signal_pref (n i) :
    signal (I := I) t.pref n i = (t n).hi.pre (d.κ n) S.ι := by
  ext x y
  rw [signal_same, Tile.pre_same, funext_iff]
  refine forall_congr' fun k => ?_
  change (t n).pref (x k - y k) = 0 ↔ (t n).pref (x k) = (t n).pref (y k)
  rw [map_sub, sub_eq_zero]

lemma signal_short (n i) :
    signal (I := I) t.short n i = (t n).lo.pre (d.κ n) S.ι := by
  ext x y
  rw [signal_same, Tile.pre_same, funext_iff]
  refine forall_congr' fun k => ?_
  change (t n).short (x k - y k) = 0 ↔ (t n).short (x k) = (t n).short (y k)
  rw [map_sub, sub_eq_zero]

def peek (u : t.Rows I) : Read t.paper I :=
  fun n i => (t n).hi.peek (d.κ n) (u n i)

def tail (u : t.Rows I) (n) (i : I n) : S.ι → (t n).tail :=
  (t n).hi.tail ∘ u n i

abbrev stripe (n) := (t n).hi.sufStripe (d.κ n) S.ι

def line (u : t.Rows I) : Read t.paper I :=
  fun n i => (t.stripe n).line (t.tail u n i)

/-- Sharp box test. -/
def eye (X : Sheet T t.paper I) (u : t.Rows I) : Pt T := X.pos (t.crate u t.wide)

variable {t} {u : t.Rows I}

lemma Strong.tail (h : t.Strong u) (n i) : PrimitiveVec (t.tail u n i) :=
  (h.primitive n i).map _

lemma Strong.hides (h : t.Strong u) : Hides (t.peek u) (t.crate u t.wide) :=
  t.hides_of_seen fun n i => (t n).peek_seen _ (h.primitive n i) _

lemma Strong.peek (h : t.Strong u) (X : Sheet T t.paper I) :
    Near (t.eye X u) (X.ev (lit (t.peek u))) := h.hides.pos X

lemma Strong.line (h : t.Strong u) (X : Sheet T t.paper I) :
    Near (t.eye X u + X.flag t.pref) (X.ev (lit (t.line u))) := by
  refine ((h.peek X).add .rfl).trans ?_
  refine X.near_add (budget_lit _) (budget_lit (signal t.pref)) (budget_lit _)
    (fun n i m => ?_)
  change coneAdd _ (m.book (signal t.pref n i).point) = _
  rw [t.signal_pref]
  exact (t n).hi.peek_add_pre m.book (h.tail n i)

end Tape

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
