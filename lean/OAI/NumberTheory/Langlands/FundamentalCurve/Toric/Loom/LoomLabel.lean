module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Loom.LoomWord
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Chime
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Labels and local compression
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

namespace Loom
variable (p : Loom)

abbrev N := 2^p.s.d
abbrev Index := Fin p.N

def bits : p.Index ≃ (p.Col → Fin 2) :=
  (Fintype.equivFinOfCardEq (by simp [Col,N])).symm

def vec (i : p.Index) : p.Vec := fun j => (p.bits i j).val

lemma bit_bound (i : p.Index) (j) : p.vec i j ∈ Set.Icc (0:ℤ) 1 := by
  have := (p.bits i j).isLt
  unfold vec
  constructor <;> omega

lemma diff_bound (i k : p.Index) (j) : |(p.vec i - p.vec k) j| ≤ 1 := by
  obtain ⟨x,y⟩ := p.bit_bound i j
  obtain ⟨z,w⟩ := p.bit_bound k j
  rw [abs_le,Pi.sub_apply]
  omega

lemma diff_signed {i k : p.Index} (h : i ≠ k) :
    Signed (s := p.s) (p.vec i - p.vec k) := by
  refine ⟨p.diff_bound i k, ?_⟩
  by_contra! hf
  apply h
  apply p.bits.injective
  ext j
  exact Int.ofNat_inj.mp (sub_eq_zero.mp (hf j))

lemma short_vec (i : p.Index) : p.Short (p.vec i) := by
  intro j
  apply le_trans _ p.one_le
  exact_mod_cast ((abs_of_nonneg (p.bit_bound i j).1).trans_le (p.bit_bound i j).2)

lemma short_diff (i k : p.Index) : p.Short (p.vec i - p.vec k) := by
  intro j
  apply le_trans _ p.one_le
  exact_mod_cast p.diff_bound i k j


lemma short_mult {v : p.Vec} (hv : Signed (s:=p.s) v)
    {n : ℕ} (hn : (n:ℝ) ≤ p.s.u) : p.Short (n • v) := by
  intro j
  rw [Pi.smul_apply,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg n)]
  have : |(v j : ℝ)| ≤ 1 := by exact_mod_cast hv.1 j
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) this).trans hn

def tag (a : p.s.posn) (i : p.Index) := key (p.vec i) (sameRow.rep a)

def rep (a : p.s.posn) (i : p.Index) :=
  Function.invFun (p.tag a) (p.tag a i)

lemma rep_spec (a : p.s.posn) (i : p.Index) :
    p.tag a (p.rep a i) = p.tag a i :=
  Function.invFun_eq ⟨i,rfl⟩

lemma key_rep (a : p.s.posn) (i : p.Index) :
    key (p.vec (p.rep a i) - p.vec i) (sameRow.rep a) = 1 := by
  rw [key_sub]
  exact div_eq_one.mpr (p.rep_spec ..)

lemma rep_card (a : p.s.posn) :
    Nat.card (Set.range (p.rep a)) ≤ Nat.card p.Grid' := by
  apply Nat.card_le_card_of_injective (fun x => p.tag a x.val)
  rintro ⟨-,i,rfl⟩ ⟨-,j,rfl⟩ h
  dsimp only at h
  rw [rep_spec,rep_spec] at h
  apply Subtype.ext
  exact congrArg (Function.invFun (p.tag a)) h


lemma size : Chime.Size p.P p.rep where
  large := p.large
  count := congrArg (2^·) p.stack
  labels a := by growth [p.rep_card a, p.log_grid, p.huge, p.brick]
end Loom
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
