module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Rive.Yard
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Faces
public import OAI.NumberTheory.Langlands.AG.EOCut
public import OAI.NumberTheory.Langlands.AG.EO.CutCharge

/-! # Dilated stamps for the defect -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Rive
open _root_.CategoryTheory AG Space

variable {k : Type} [Field k] {X Y Z : Node k}

open locus

abbrev onto (s : Set X.space.Pt) : Map (X.onSet s) X := X.fromRestrict _

abbrev Into (u : Map Y X) (s : Set X.space.Pt) := ∀ y, ptMap u.f y ∈ s

def there {u : Map Y X} {s} (a : Into u s) : Map Y (X.onSet s) :=
  via u (locus.lift u.f a) rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Rive

end

/-! # Dilation of stamps -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Rive
open _root_.CategoryTheory AG Space

variable {k : Type} [Field k] {X Y Z : Node k}

lemma pow_range (s : EStamp X.gd) (m : ℕ) (p : 0 < m) :
    (s.pow m).supp = s.supp := by
  induction m with
  | zero => contradiction
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ _ => rw [EStamp.pow_succ_succ,EStamp.mul_supp,ih (Nat.succ_pos _),Set.union_self]

/-- s is c times t, for a positive rational c. -/
def Dilates (s t : EStamp X.gd) (c : ℚ) :=
  ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ (s.pow m).Same (t.pow n) ∧ c = n / m

variable {s t : EStamp X.gd} {c : ℚ}

lemma Dilates.range (h : Dilates s t c) : s.supp = t.supp := by
  obtain ⟨m,n,p,q,e,-⟩ := h
  rw [← pow_range s m p,e.supp,pow_range t n q]

section

open Filter
variable [ChartedAPI k] (x : Yard X)
variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
variable (s : EStamp X.gd)

lemma dilates_drop (m : ℕ) (q : 0 < m) (r) :
    Dilates s (x.drop p (s.pow m) r) ((p:ℚ)^r/m) :=
  ⟨_,_,q,pow_pos (Fact.out (p:=p.Prime)).pos _, (x.undrop p r).symm,by rw [Nat.cast_pow]⟩

end
variable [ChowBM k] [Biv (Space k)] [ChowCharge k]
  {n : ℕ}
variable [ChargeAPI k] [WK.StackAPI k]
variable [BMLaws (Space k)] [CycleAPI k]
  [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]
  [Orientation k] [StampChargeAPI k]

variable {v : Set X.space.Pt}

lemma euler_power (h : EO.Support X.gd v) (a : s.supp ⊆ v) (m : ℕ) (p : 0 < m) :
    EO.euler (s.pow m) ((pow_range s m p).subset.trans a) =
      (m:ℚ) • EO.euler s a := by
  induction m with
  | zero => contradiction
  | succ m ih =>
    cases m with
    | zero => rw [Nat.cast_one,one_smul]; rfl
    | succ j =>
      have u := (pow_range s _ (Nat.succ_pos j)).subset.trans a
      rw [Nat.cast_succ,add_smul,one_smul,← ih (Nat.succ_pos _)]
      exact EO.euler_mul h _ _ u a

lemma Dilates.euler (e : Dilates s t c)
    (h : EO.Support X.gd v) (a : s.supp ⊆ v) (b : t.supp ⊆ v) :
    EO.euler s a = c • EO.euler t b := by
  obtain ⟨m,n,p,q,f,rfl⟩ := e
  have z : (m:ℚ) ≠ 0 := by positivity
  apply smul_right_injective _ z
  dsimp only
  rw [smul_smul,mul_div_cancel₀ _ z,← euler_power h a _ p,← euler_power h b _ q]
  exact EO.euler_same f _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Rive

end
