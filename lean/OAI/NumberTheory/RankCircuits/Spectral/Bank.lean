/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Spectral.DewBank
public import OAI.NumberTheory.RankCircuits.Spectral.Keys
public import OAI.NumberTheory.RankCircuits.Spectral.Color

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral.Bank

open EC
variable {E : Env} {X : Type} (J : Job E)

open Pattern
variable {I C H : Type}

abbrev Slots (I : Type) (ℓ N D : ℕ) := Shelves (I × Flat ℓ N) I D

variable (c : X → C) (h : H → X → J.K)
  (ℓ N B D : ℕ) (p : I → ℕ) (s : I → X → Grid J.d)

def dew (i : I) := J.drop ∘ s i

/-- Keys and dew bits. -/
def reserve : Slots I ℓ N D → X → J.K :=
  stock (dew J s)
    (fun t => key J ℓ N (p t.1) (s t.1) t.2) B D

def documents (m : ℕ) :=
  score c h (reserve J ℓ N B D p s) (permit B m)

section
variable [Fintype I]

def base :=
  (∏ i, sweep J ℓ N (p i) (s i)) *
  sheets J.incl h * pull c ⊤

variable [Finite X]

theorem base_le {m : ℕ} (lm : m ≤ limit B D) :
    base J c h ℓ N p s * grade J.incl (dew J s) ^ m ≤
      sheets J.incl (documents J c h ℓ N B D p s m) := by
  let f := fun t : I × Flat ℓ N => key J ℓ N (p t.1) (s t.1) t.2
  rw [documents,score,sheets_overlays,sheets_overlays]
  refine le_trans ?_ (mul_le_mul' (le_refl _) (mul_le_mul'
    (sheets_stock J.incl (dew J s) f lm)
    (pull_le_sheets J.incl (map_one _) (map_zero _) c)))
  rw [Fintype.prod_prod_type]
  unfold base sweep
  dsimp only [f]
  exact le_of_eq (by ac_rfl)

variable {J c h ℓ N p s B D}

/-- Cash in a draw already budgeted from `base` and dew. -/
theorem withdraw {u : X → J.K} {m n : ℕ}
    (g : Draw (J.incl ∘ u) (base J c h ℓ N p s)
      (grade J.incl (dew J s)) m n)
    (lm : m ≤ limit B D) (ln : n ≤ limit B D) :
    ReadsWith J.incl (fun _ : Unit => u)
      (documents J c h ℓ N B D p s m)
      (documents J c h ℓ N B D p s n) := by
  obtain ⟨b,nz,den,num⟩ := g
  exact ⟨b, nz, base_le _ _ _ _ _ _ _ _ _ lm den,
    fun _ => base_le _ _ _ _ _ _ _ _ _ ln num⟩
end

def cable (a b : X → J.K) (k l : ℕ) :=
  overlays (fun i : Fin (k+1) => a ^ i.val)
    (fun j : Fin (l+1) => b ^ j.val)

/-- `true` = first rod. -/
def split (p : Bool → ℕ) (s : Bool → X → Grid J.d) (k l : ℕ) :=
  cable J (last J ℓ (p true) (s true)) (last J ℓ (p false) (s false)) k l

variable {J c ℓ N B D}

theorem redeem [Finite X] (p : Bool → ℕ) (s : Bool → X → Grid J.d)
    {u : X → J.K} {d e m n k l : ℕ}
    (claim : ColoredDraw J c (s true) (s false) d e m n u)
    (pos : 0 < ℓ) (hp : ∀ i, p i ≤ N)
    (ld : d ≤ (k+1)*(2 * (ℓ ^ p true)^2))
    (le : e ≤ (l+1)*(2 * (ℓ ^ p false)^2))
    (lm : m ≤ limit B D) (ln : n ≤ limit B D) :
    ReadsWith J.incl (fun _ : Unit => u)
      (documents J c (split J ℓ p s k l) ℓ N B D p s m)
      (documents J c (split J ℓ p s k l) ℓ N B D p s n) := by
  have g : dewCell J (s true) ⊔ dewCell J (s false) ≤ grade J.incl (dew J s) := by
    rw [dewCell_eq,dewCell_eq]
    exact le_sup_of_le_right (sup_le (le_iSup_of_le true le_rfl) (le_iSup_of_le false le_rfl))
  obtain ⟨z,w,draw⟩ := claim
  have below := (keys_cover pos (hp true) ld z (s:=s true)).mul
    (keys_cover pos (hp false) le w (s:=s false))
  rw [mul_mul_mul_comm (sweep ..)] at below
  let V := base J c (split J ℓ p s k l) ℓ N p s
  obtain ⟨b,nz,den,num⟩ := draw.mono (V:=V) (by
    unfold V base split cable
    rw [Fintype.prod_bool,sheets_overlays]
    exact (below.trans (Below.of_le (mul_le_mul' le_rfl
      (mul_le_mul' (cell_pow_le_sheets ..) (cell_pow_le_sheets ..))))).mul
      (Below.refl _))
  exact withdraw ⟨b,nz,
    (mul_le_mul' le_rfl (pow_le_pow_left' g _)) den,
    (mul_le_mul' le_rfl (pow_le_pow_left' g _)) num⟩ lm ln

end OAI.NumberTheory.RankCircuits.Spectral.Bank
