module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Post
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Setup

/-!
# Evaluating arrays of digit operations

Bookkeeping API of the period argument.

A kit chooses word heights for each sheet on a UFrame.
Postage stamp b → c means confusingly **label extraction in reverse**
from c words to b words; a stamp reads the c page using b labels.
`Postal` packs the evaluation of stamps into a ring, reversing label
map composition. Some distinguished operations:
* coefficients acting on a word as multipliers;
* suffix idempotents from high digits;
* recoding `t` (yes with a sign).

`A` (sample index) usually is a marker set. Plain operations are
those independent of the sample. Their evaluations are also plain,
encoded by a ring idempotent `proj` fixing them.

No ultralimit technology required for this API.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open ArithmeticGeometry.Langlands SetTheory.Langlands

open NumberField

variable {I : Type}

/-- Cell heights. The second field is a codec property, included to
keep dependencies light; no constraint on heights. -/
structure Kit (P : Spread) (U : UFrame I) where
  n : Bool → I → ℕ
  few (b : Bool) : ∃ c, ∀ n,
    FewAdd c ((P.sheet b).codec.τ : Word (P.sheet b).K n → _)

variable {P : Spread} {U : UFrame I} (K : Kit P U)

namespace Kit

abbrev Cell (b : Bool) (i : I) : Type := Word (P.sheet b).K (K.n b i)

abbrev Stamp (A : I → Type) (b c : Bool) := Post U A (K.Cell b) (K.Cell c)

variable {A : I → Type}

/-- Recode a c word at b, taking the **negative** for a change of side.
The representative is taken first; it's not a negation before the codec. -/
def t (b c : Bool) : K.Stamp A b c :=
  ⟨fun i _ x =>
    let y := (P.sheet c).codec.move (P.sheet b).codec (K.n b i) x
    if b = c then y else -y, by
    obtain ⟨m,hm⟩ := K.few c
    refine ⟨m, .of_forall fun i _ => ?_⟩
    have h := (hm (K.n c i)).postcomp ((P.sheet b).codec.red (K.n b i))
    by_cases he : b = c
    · simp only [ite_eq_left he]; exact h
    · simp only [ite_eq_right he]; exact h.neg⟩

theorem t_apply {b c : Bool} (h : b ≠ c) (i) (a : A i) (x) :
    K.t b c i a x = - (P.sheet c).codec.move (P.sheet b).codec (K.n b i) x :=
  ite_eq_right h

@[simp] theorem t_self (b : Bool) : K.t (A := A) b b = 1 := by
  apply Post.ext; intro i a x
  exact (ite_eq_left rfl).trans ((P.sheet b).codec.red_τ x)

theorem t_static (b c : Bool) : (K.t (A := A) b c).Static := fun _ _ _ _ => rfl

/-- Coefficient stamp. -/
def coef (b : Bool) (f : ∀ i, A i → (P.sheet b).O) : K.Stamp A b b :=
  .exact (fun i a x => Word.mk _ (f i a) * x) (fun _ _ _ _ => mul_add ..)

theorem coef_apply (b : Bool) (f : ∀ i, A i → _) (i a x) :
    K.coef b f i a x = Word.mk _ (f i a) * x := rfl

theorem coef_static (b : Bool) (f : I → (P.sheet b).O) :
    (K.coef (A := A) b (fun i _ => f i)).Static := fun _ _ _ _ => rfl

/-- Suffix projector; zero above full height. -/
def high (b : Bool) (j : I → ℕ) : K.Stamp A b b :=
  ⟨fun i _ => if h : j i ≤ K.n b i then (P.sheet b).codec.high h else 0, by
    obtain ⟨m,hm⟩ := K.few b
    refine ⟨1 * (m + 1), .of_forall fun i _ => ?_⟩
    split
    · next h =>
        have idfew : FewAdd 1 (fun x : K.Cell b i => x) := FewAdd.one fun _ _ => rfl
        exact idfew.sub ((((hm (j i)).postcomp ((P.sheet b).codec.red (K.n b i))).precomp
          (Word.reduce h)).weaken (Nat.le_succ m))
    · exact (FewAdd.one (by simp)).weaken (by omega)⟩

theorem high_static (b : Bool) (j : I → ℕ) : (K.high (A := A) b j).Static := fun _ _ _ _ => rfl

theorem high_apply {b : Bool} {j : I → ℕ} {i} (h : j i ≤ K.n b i) (a : A i) (x) :
    K.high b j i a x = (P.sheet b).codec.high h x :=
  congrFun (dite_eq_left h) _

theorem high_apply_of_lt {b : Bool} {j : I → ℕ} {i} (h : K.n b i < j i) (a : A i) (x) :
    K.high b j i a x = 0 := by
  simp [high, h.not_ge]

end Kit

structure Postal (A : I → Type) (R : Type) [Ring R] where
  ev {b c} : K.Stamp A b c →+ R
  ev_one (b) : ev (b := b) (c := b) 1 = 1
  ev_mul {b c d} (f : K.Stamp A c d) (g : K.Stamp A b c) :
    ev (f.mul g) = ev f * ev g
  ev_zero {b c} {f : K.Stamp A b c} : f.Small → ev f = 0
  ev_t (b c) : ev (K.t b c) = 1
  match_coef (b c) (x : 𝓞 P.E) :
    ev (K.coef b fun _ _ => (P.sheet b).codec.int x) =
    ev (K.coef c fun _ _ => (P.sheet c).codec.int x)
  unit (b) : IsUnit ((P.sheet b).ell : R)
  /-- Projection onto plain subring. -/
  proj : R →+* R
  proj_proj (x) : proj (proj x) = proj x
  proj_ev {b c} {f : K.Stamp A b c} : f.Static → proj (ev f) = ev f

namespace Postal

variable {K} {A : I → Type} {R : Type} [Ring R] (p : Postal K A R)

theorem ev_eq {b c} {f g : K.Stamp A b c} (h : (f - g).Small) : p.ev f = p.ev g := by
  rw [← sub_eq_zero, ← map_sub]
  exact p.ev_zero h

theorem ev_congr {b c} {f g : K.Stamp A b c}
    (h : ∀ᶠ i in U.f, ∀ a x, f i a x = g i a x) : p.ev f = p.ev g := by
  refine p.ev_eq ⟨1, h.mono fun i hi a => (Few.const 0).congr fun x => ?_⟩
  rw [Post.sub_apply, hi, sub_self]

/-- Ring map for coefficients indexed on markers. -/
def coeff (b : Bool) : (∀ i, A i → (P.sheet b).O) →+* R where
  toFun f := p.ev (K.coef b f)
  map_zero' := by
    rw [← map_zero (p.ev (b := b) (c := b))]
    exact p.ev_congr (.of_forall fun i a x => by simp [Kit.coef_apply])
  map_add' f g := by
    rw [← map_add]
    exact p.ev_congr (.of_forall fun i a x => by simp [Kit.coef_apply, add_mul])
  map_one' := by
    rw [← p.ev_one b]
    exact p.ev_congr (.of_forall fun i a x => by simp [Kit.coef_apply])
  map_mul' f g := by
    rw [← p.ev_mul]
    exact p.ev_congr (.of_forall fun i a x => by
      rw [Post.mul_apply, Kit.coef_apply, Kit.coef_apply, Kit.coef_apply,
        Pi.mul_apply, Pi.mul_apply, map_mul, mul_assoc, mul_left_comm])

theorem coeff_apply (b : Bool) (f : ∀ i, A i → _) :
    p.coeff b f = p.ev (K.coef b f) := rfl

theorem proj_coeff (b : Bool) (f : I → _) :
    p.proj (p.coeff b (fun i _ => f i)) = p.coeff b (fun i _ => f i) := p.proj_ev (K.coef_static b f)

/-- High idempotents. -/
def hi (b : Bool) (j : I → ℕ) : R := p.ev (K.high b j)

theorem proj_hi (b : Bool) (j : I → ℕ) : p.proj (p.hi b j) = p.hi b j :=
  p.proj_ev (K.high_static b j)

theorem hi_zero (b : Bool) : p.hi b (fun _ => 0) = 1 := by
  unfold hi
  rw [← p.ev_one b]
  exact p.ev_congr (.of_forall fun i a x => by
    rw [K.high_apply (Nat.zero_le _), Codec.high_bot, Post.one_apply])

theorem hi_idem (b : Bool) (j : I → ℕ) : p.hi b j * p.hi b j = p.hi b j := by
  unfold hi
  rw [← p.ev_mul]
  refine p.ev_congr (.of_forall fun i a x => ?_)
  rw [Post.mul_apply]
  rcases le_or_gt (j i) (K.n b i) with h|h
  · rw [K.high_apply h, K.high_apply h, Codec.high_high]
  · rw [K.high_apply_of_lt h, K.high_apply_of_lt h]

end Postal
end OAI.NumberTheory.Langlands.WeightMonodromy.Period
