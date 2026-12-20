/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Spectral.Pool
public import OAI.NumberTheory.RankCircuits.Spectral.Bank

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral.Bank

open EC
variable {E : Env} {X : Type} (J : Job E)

open Pattern Exterior

private def pair (s : X → Grid J.d) :=
  cell (J.incl ∘ (basic J true).read ∘ s) *
    cell (J.incl ∘ (basic J false).read ∘ s)

variable {J} {p N ℓ k : ℕ}

private theorem pair_swept [Finite X]
    (s : X → Grid J.d) (pos : 0 < ℓ) (hp : p ≤ N)
    (le : 4 * k ≤ 2 * (ℓ ^ p)^2) :
    Below (pair J s ^ k) (sweep J ℓ N p s) := by
  have rs (b) := ((basic J b).reads s _ (fun _ => pr_up _)).below
  apply (((rs true).mul (rs false)).pow k).trans
  unfold series
  rw [← map_mul, ← map_pow,
    Pencil.pairs _ _ (basic_label_ne J).symm]
  have h := keys_cover (J:=J) (k:=0) (d:=4*k) s pos hp (by simpa using le)
  simp only [Nat.cast_mul,Nat.cast_ofNat,pow_zero,mul_one] at h
  exact h _

variable {C I : Type} (P : Pool J X C I) (v : C → I → ℤ) (L : I → ℕ)
  [Fintype I] [Finite X] [Finite C]

private def prices :=
  (∏ i, pair J (P.root i) ^ copies L i) * pull P.color ⊤

private theorem below (small : ∀ b i, |v b i|+1 ≤ (L i : ℤ)) :
    Below (cell (J.incl ∘ P.flaw v)) (prices P L) := by
  apply Below.by_color
  intro b p
  have e (i z) : P.bases b z i = J.incl ∘ (basic J z).read ∘ P.root i ∘ p := by
    rw [Pool.bases,Pool.read,Pool.line,Pool.peg_rod]; rfl
  have g := P.below_flaw L v small b
  simp only [e] at g
  simp only [pair,map_prod,map_pow,map_mul,pull_cell]
  exact g

private theorem drop_draw (small : ∀ b i, |v b i|+1 ≤ (L i : ℤ)) :
    Draw (J.incl ∘ J.drop ∘ P.rod v)
      (prices P L) (grade J.incl (dew J P.root)) 0 1 := by
  obtain ⟨b,nz,den,num⟩ := below_cell.mp (below P v L small)
  unfold Draw
  rw [pow_zero,mul_one,pow_one]
  refine ⟨b,nz,den,?_⟩
  let c (i : I) (x : X) : ℂ := v (P.color x) i
  rw [show J.incl ∘ J.drop ∘ P.rod v =
      J.incl ∘ P.flaw v + ∑ i, c i * (J.incl ∘ dew J P.root i) by
    funext; simp [Pool.flaw, finsum_eq_sum_of_fintype,Finset.sum_apply,c,dew],
    mul_add,Finset.mul_sum]
  apply Submodule.add_mem
  · rw [← mul_one (b * _)]
    exact Submodule.mul_mem_mul num
      (Submodule.one_le.mp le_sup_left)
  apply Submodule.sum_mem
  intro i _
  have cm : c i ∈ pull P.color ⊤ :=
    mem_pull.mpr ⟨fun x => v x i, Submodule.mem_top, rfl⟩
  have inc : prices P L * pull P.color ⊤ ≤ prices P L := by
    unfold prices
    rw [mul_assoc, ← map_mul]
    exact mul_le_mul' le_rfl (pull_mono _ le_top)
  have dewLe : cell (J.incl ∘ dew J P.root i) ≤ grade J.incl (dew J P.root) :=
    le_sup_of_le_right (le_iSup_of_le i le_rfl)
  rw [← mul_assoc]
  exact Submodule.mul_mem_mul (inc (Submodule.mul_mem_mul den cm)) (dewLe (mem_cell _))

private theorem drop_pow (small : ∀ b i, |v b i|+1 ≤ (L i : ℤ)) (m : ℕ) :
    Draw ((J.incl ∘ J.drop ∘ P.rod v) ^ m) ((prices P L) ^ m)
      (grade J.incl (dew J P.root)) 0 m := by
  induction m with
  | zero =>
    simp only [pow_zero,Draw,mul_one]
    exact ⟨1,fun _ => one_ne_zero,Submodule.one_le.mp le_rfl,Submodule.one_le.mp le_rfl⟩
  | succ m ih =>
    rw [pow_succ,pow_succ]
    have g := ih.mul (drop_draw P v L small)
    exact g

/-- Cover the slant dew power `m`, allowing no dew in
denominator and through degree `m` in numerator. -/
theorem mist {B D : ℕ} (p : I → ℕ) (pos : 0 < ℓ) (hp : ∀ i, p i ≤ N)
    (small : ∀ b i, |v b i|+1 ≤ (L i : ℤ))
    (m : ℕ) (deep : ∀ i, 4 * (copies L i * m) ≤ 2 * (ℓ ^ p i)^2)
    (le : m ≤ limit B D) :
    ReadsWith J.incl (fun _ : Unit => (J.drop ∘ P.rod v) ^ m)
      (documents J P.color (cable J 1 1 0 0) ℓ N B D p P.root 0)
      (documents J P.color (cable J 1 1 0 0) ℓ N B D p P.root m) := by
  apply withdraw _ (Nat.zero_le _) le
  rw [show J.incl ∘ ((J.drop ∘ P.rod v) ^ m) =
      (J.incl ∘ J.drop ∘ P.rod v) ^ m by funext; simp]
  apply (drop_pow P v L small m).mono
  rw [prices,mul_pow,← Finset.prod_pow,← map_pow,base]
  apply Below.mul _ (Below.of_le (pull_mono _ le_top))
  have hv : 1 ≤ sheets J.incl (cable J (X:=X) 1 1 0 0) := by
    rw [cable,sheets_overlays]
    have r := cell_pow_le_sheets J.incl (1 : X → J.K) 0
    rw [pow_zero] at r
    exact (mul_one _).symm.le.trans (mul_le_mul' r r)
  refine Below.trans ?_ (Below.of_le
    ((mul_one _).symm.le.trans (mul_le_mul' le_rfl hv)))
  exact Below.prod fun i _ => by
    rw [← pow_mul]
    exact pair_swept _ pos (hp i) (deep i)

end OAI.NumberTheory.RankCircuits.Spectral.Bank
