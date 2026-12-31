module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Congr
public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Rep
public import OAI.NumberTheory.Langlands.GField.Restrict
public import OAI.NumberTheory.Langlands.GeoFrobenius
public import OAI.NumberTheory.Langlands.FRep.GeoGlobal
public import OAI.NumberTheory.Langlands.FinPlace.Relative
public import OAI.ArithmeticGeometry.Langlands.Codec.Digits
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import OAI.NumberTheory.Langlands.LFieldLocal
import OAI.NumberTheory.Langlands.LFieldGroup
import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Kernel

/-!
# Tower for heights and smoothing

Use fields cut out by congruence of normalized rows. By
finite ramification, they are unramified outside fixed bad set.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP

open ArithmeticGeometry.Langlands

open Real

@[expose] public section

open _root_.NumberField

variable {F H : GField} {le : H ≤ F}
variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable (c : Codec E K) (R : Rows (AbsGal ℚ) K)

def Covers (n : ℕ) (F : GField) : Prop :=
  ∀ {x y}, F.proj x = F.proj y → R.Congr n x y

def House (bad : Set (FinPlace ℚ)) (w : FinPlace ℚ → ℝ) :=
  ∀ p ∉ bad, ∃ x : 𝓞 E, R.coeff p.aFrob = c.emb x ∧ house (x : E) = w p

def lift {F : GField} (g : F.G) : AbsGal ℚ := (F.surjective_proj g).choose

theorem proj (g : F.G) : F.proj (lift g) = g := (F.surjective_proj g).choose_spec

variable {R}

theorem lifted {k} (cov : Covers R k H) {x} {g : F.G}
    (h : GField.res le g = H.proj x) : R.Congr k (lift g) x :=
  cov (by rw [← GField.res_proj le, proj, h])

variable (R)

structure Tower (bad : Set (FinPlace ℚ)) where
  field : ℕ → GField
  mono : Monotone field
  covers (n) : Covers R n (field n)
  unram (n) (p : FinPlace ℚ) : p ∉ bad → p.Unram (field n)
  factor : ℝ
  rd (n) : log (NumberField.rootDiscr (field n)) ≤ factor * (n+1)

def Towers :=
  ∀ {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (R : Rows (AbsGal ℚ) K), R.rep.FinitelyRamified →
    ∀ s : Set (FinPlace ℚ), s.Finite → ∃ b, s ⊆ b ∧ b.Finite ∧ Nonempty (Tower R b)

end

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable (R : Rows (AbsGal ℚ) K)

private def stairField (n : ℕ) : GField := GField.fixed (R.kernel n) inferInstance

private lemma stage (n) : (stairField R n).U = R.kernel n :=
  GField.U_fixed ..

private lemma monotone : Monotone (stairField R) := by
  intro m n h
  change (stairField R m).toLField ≤ (stairField R n).toLField
  rw [← LField.U_le, stage, stage]
  exact R.antitone_kernel h

private lemma degree : ∃ C ≥ 0, ∀ n, log (stairField R n).d ≤ n * C := by
  obtain ⟨a, h⟩ := R.index_kernel
  refine ⟨log (a+1), log_nonneg (by simp), fun n => ?_⟩
  rw [← log_pow]
  apply log_le_log (by exact_mod_cast LField.d_pos _)
  rw [← LField.index_U, stage]
  exact_mod_cast (h n).trans (Nat.pow_le_pow_left (Nat.le_add_right ..) _)


private lemma covers (n) : Covers R n (stairField R n) := by
  intro x y h
  rw [Rows.congr_iff_kernel, ← stage, ← GField.proj_eq_one, map_mul, map_inv, h, inv_mul_cancel]

private lemma inertia (n) (v : FinPlace ℚ) (h : R.rep.UnramifiedAt v) :
    ∀ g ∈ AbsGal.inertia v.Comp, v.loc.galMap g ∈ (stairField R n).U := by
  intro g hg
  rw [stage]
  exact R.ker_act_le n (MonoidHom.mem_ker.mpr (h g hg))


private lemma covers' (n) {F} (h : stairField R n ≤ F) : Covers R n F := by
  intro x y e
  apply covers R n
  rw [← GField.res_proj h x, ← GField.res_proj h y, e]

/-- Root discriminant bound needed. -/
@[expose] public def LinearRD :=
  ∀ b : Set (FinPlace ℚ), b.Finite → ∃ C ≥ 0, ∀ F : GField, (∀ v ∉ b, v.Unram F) →
    log (NumberField.rootDiscr F) ≤ C * (log F.d + 1)

private lemma growth_sup (F G : GField) :
    log (F ⊔ G).d ≤ log F.d + log G.d := by
  have hp (F : GField) : 0 < (F.d : ℝ) := by exact_mod_cast F.d_pos
  rw [← log_mul (hp F).ne' (hp G).ne']
  exact log_le_log (hp _) (by
    rw [GField.toLField_sup]; exact_mod_cast LField.d_sup_le ..)

variable (S : Rows (AbsGal ℚ) K)

public theorem tower (rd : LinearRD) (hr : R.rep.FinitelyRamified) (hs : S.rep.FinitelyRamified)
    (s : Set (FinPlace ℚ)) (hf : s.Finite) :
    ∃ b, s ⊆ b ∧ b.Finite ∧ ∃ t : Tower R b, ∀ n, Covers S n (t.field n) := by
  let b := s ∪ {v | R.rep.UnramifiedAt v ∧ S.rep.UnramifiedAt v}ᶜ
  have fin : b.Finite := hf.union (Filter.Eventually.and hr hs)
  let field n := stairField R n ⊔ stairField S n
  have unram (n) (v) (hv : v ∉ b) : v.Unram (field n) := by
    rw [GField.unram_iff]
    have h : R.rep.UnramifiedAt v ∧ S.rep.UnramifiedAt v :=
      by_contra fun h => hv (Or.inr h)
    intro g hg
    unfold field
    rw [GField.proj_eq_one, GField.toLField_sup, LField.U_sup]
    exact ⟨inertia R n v h.1 g hg, inertia S n v h.2 g hg⟩
  obtain ⟨C, hC, disc⟩ := rd b fin
  obtain ⟨A, hA, deg⟩ := degree R
  obtain ⟨B, hB, deg'⟩ := degree S
  refine ⟨b, Set.subset_union_left, fin,
    ⟨field, (monotone R).sup (monotone S), fun n => covers' R n le_sup_left, unram,
      C * (A+B+1), fun n => ?_⟩, fun n => covers' S n le_sup_right⟩
  apply (disc (field n) (unram n)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  have : log (field n).d ≤ n*A + n*B :=
    (growth_sup ..).trans (add_le_add (deg n) (deg' n))
  linarith [(show (0:ℝ) ≤ n from by positivity)]

public theorem towers (rd : LinearRD) : Towers := by
  intro K _ _ _ R hr s hf
  obtain ⟨b, sub, fin, t, _⟩ := tower R R rd hr hr s hf
  exact ⟨b, sub, fin, ⟨t⟩⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP
