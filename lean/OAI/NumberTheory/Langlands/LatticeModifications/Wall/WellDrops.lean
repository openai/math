module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Source

/-!
# Integral spray velocities

Convert sprinkler inequalities for a basin to wet minima with
positive integral weights, for sufficiently divisible payments.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG
variable {R : Roster} {S : Shape R} {A : Ordnance S}

namespace Shape.Depths
lemma drop_prod (w : S.Depths) : ∏ i, w.rung i = w.jacobian := by
  rw [← Equiv.prod_comp (rungEquiv (S := S)), Fintype.prod_sigma]
  have e (a) : w.rung (rungEquiv a) = w a.1 ((S.profile _).outIdx a.2.1) := w.rung_toRung _
  simp only [e, Fintype.prod_sigma, Finset.prod_const,
    Finset.card_univ,jacobian,Step.card_upperIdx,Profile.panelDim]

end Shape.Depths


namespace Ordnance

variable (A)
def drops (b : Basin A.D S) : Option S.Rung → ℝ
  | none => b.cap / A.depth
  | some i => (b.w.rung i)⁻¹

variable {A} {b : Basin A.D S}

lemma drops_pos (v : b.Valid) : ∀ i, 0 < A.drops b i
  | none => div_pos v.cap_pos A.positive
  | some _ => inv_pos.mpr ((v.native _).pos _)

lemma drops_rat (v : b.Valid) (t : A.Tuned) (i) : Till.Cash (A.drops b i) := by
  rcases i with _|i
  · obtain ⟨q,e⟩ := v.cap_rat
    obtain ⟨r,z⟩ := t.note
    have ne := right_ne_zero_of_mul (z ▸ A.positive.ne')
    exact ⟨q/r,by rw [drops,e,z,mul_div_mul_right _ _ ne,Rat.cast_div]⟩
  · apply Till.Cash.inv
    exact (v.rat _ _).imp fun _ => Eq.symm

structure Splashes (A : Ordnance S) (b : Basin A.D S) (m : ℕ) (N : Option S.Rung → ℕ) : Prop where
  valid : b.Valid
  pos : 0 < m
  size i : (N i : ℝ) = m * A.drops b i

lemma splashes (t : A.Tuned) (v : b.Valid) :
    ∃ d : ℕ, 0 < d ∧ ∀ m, 0 < m → d ∣ m → ∃ N, A.Splashes b m N := by
  choose q e using drops_rat v t
  exact ⟨_, Finset.prod_pos (s := Finset.univ) (fun i _ => (q i).den_pos),
    fun m p dvd => by
      have aux (i) : ∃ n : ℕ, (n : ℝ) = m * A.drops b i := by
        obtain ⟨k,rfl⟩ : (q i).den ∣ m :=
          (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans dvd
        have nn := (Rat.num_pos.mpr (Rat.cast_pos.mp ((e i).symm ▸ drops_pos v i))).le
        refine ⟨k * (q i).num.toNat,?_⟩
        rw [← e, Rat.cast_def,Nat.cast_mul,Nat.cast_mul, show ((q i).num.toNat : ℝ) = (q i).num by
            exact_mod_cast Int.toNat_of_nonneg nn]
        field_simp
      choose N e using aux
      exact ⟨N,v,p,e⟩⟩

namespace Splashes
variable {m : ℕ} {N} (s : A.Splashes b m N)
include s

lemma real_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr s.pos

lemma positive (i) : 0 < N i :=
  Nat.cast_pos.mp ((s.size i).symm ▸ mul_pos s.real_pos (drops_pos s.valid i))

lemma prod :
    (∏ i, (N i : ℝ)) = m^(S.dim+1) * (b.cap/A.depth) / b.w.jacobian := by
  simp only [s.size,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_option,Shape.card_rung]
  rw [Fintype.prod_option]
  simp only [drops,Finset.prod_inv_distrib,Shape.Depths.drop_prod]
  ring

private lemma nozzle (V : ValEnv R.k) (a : Option S.Rung → V.R) (t r : ℝ)
    (nt : a none ≠ 0)
    (wet : ∀ u, u ≤ t ↔
      u ≤ (b.cap / A.depth) * V.val (V.ι (a none)) ∧
      ∀ j, a (some j) ≠ 0 → u * b.w.rung j ≤ V.val (V.ι (a (some j)))) :
    r ≤ m*t ↔ ∀ i, a i ≠ 0 → r ≤ (N i : ℝ) * V.val (V.ι (a i)) := by
  rw [← div_le_iff₀' s.real_pos, wet]
  simp only [s.size,mul_assoc, ← div_le_iff₀' s.real_pos]
  have rp (j) : 0 < b.w.rung j := (s.valid.native _).pos _
  simp only [Option.forall,drops,← div_eq_inv_mul,le_div_iff₀ (rp _),
    ne_eq, nt, not_false_eq_true,true_implies]

lemma spray (V : ValEnv R.k) (a : Option S.Rung → V.R) (t : ℝ)
    (nt : a none ≠ 0)
    (wet : ∀ u, u ≤ t ↔
      u ≤ (b.cap / A.depth) * V.val (V.ι (a none)) ∧
      ∀ j, a (some j) ≠ 0 → u * b.w.rung j ≤ V.val (V.ι (a (some j)))) :
    (∀ i, a i ≠ 0 → m*t ≤ (N i : ℝ) * V.val (V.ι (a i))) ∧
    ∃ i, a i ≠ 0 ∧ m*t = (N i : ℝ) * V.val (V.ι (a i)) := by
  have h r := s.nozzle V a t r nt wet
  obtain ⟨i,p,e⟩ := Set.exists_min_image { i | a i ≠ 0 }
    (fun i => (N i : ℝ) * V.val (V.ι (a i))) (Set.toFinite _) ⟨none,nt⟩
  have low := (h _).mp le_rfl
  exact ⟨low,i,p,(low i p).antisymm ((h _).mpr e)⟩

end Splashes
end Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.Trace
variable {R : Roster} {D : Setting R} {ν : D.Trace} {μ}
variable (a : Amounts ν μ)
include a

lemma Amounts.eval {U} (hu : U ∈ D.plaques.large) :
    μ U = ν (LocallyConstant.charFn ℝ (D.plaques.clopen_extend hu)) :=
  a U hu _ (by rw [LocallyConstant.coe_charFn]; rfl)

lemma Amounts.nn (bal : D.Average ν) (U) (hu : U ∈ D.plaques.large) : 0 ≤ μ U := by
  rw [a.eval hu]
  apply bal.nonneg
  rw [LocallyConstant.coe_charFn]
  intro i
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) i

lemma Amounts.rate {U} (hu : U ∈ D.plaques.large)
    (g : LocallyConstant D.Stone ℝ) (x : ℝ)
    (dry : ∀ i ∉ D.plaques.extend U, g i = 0)
    (wet : ∀ i ∈ D.plaques.extend U, g i = x) :
    ν g = x * μ U := by
  rw [a.eval hu,← smul_eq_mul,← map_smul]
  apply congrArg
  ext i
  change g i = x * (LocallyConstant.charFn ℝ _) i
  rw [LocallyConstant.coe_charFn]
  by_cases m : i ∈ D.plaques.extend U
  · simpa [m] using wet i m
  · simpa [m] using dry i m

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.Trace

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
variable {R : Roster} {S : Shape R} {A : Ordnance S}

def chords (S : Shape R) (u : ℝ) (k : ℕ) : List ℝ :=
  List.replicate (S.dim-k) 0 ++ List.replicate k u

variable {b : Basin A.D S} {m : ℕ} {N}
lemma Splashes.photo (s : A.Splashes b m N)
    (μ : Set A.D.D → ℝ) (t x : ℝ) (k : ℕ) (hk : k ≤ S.dim)
    (h : m * x = A.depth *
      (((chords S (t/m) k).prod * (∏ i, (N i : ℝ)) * μ b.U / R.wellVol b.y.stab) /
        S.dim.factorial)) :
    x = if k = S.dim then b.cap * b.rank μ R.wellVol t else 0 := by
  apply mul_left_cancel₀ s.real_pos.ne'
  rw [h, chords, List.prod_append,List.prod_replicate,List.prod_replicate,s.prod]
  rcases hk.eq_or_lt with rfl|lt
  · rw [ite_eq_left rfl,Nat.sub_self,pow_zero,one_mul,Basin.rank,Basin.mass,pow_succ,div_pow]
    have := s.real_pos
    have := A.positive
    field_simp
  · simp [lt.ne, zero_pow (Nat.sub_pos_of_lt lt).ne']
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
