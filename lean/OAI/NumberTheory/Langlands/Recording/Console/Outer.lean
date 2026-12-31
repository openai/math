module

public import OAI.NumberTheory.Langlands.Recording.Console.Decay
public import OAI.NumberTheory.Langlands.Recording.Console.Strip

/-! Thin arrays and the Toeplitz rank trick. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Console

open scoped Ac

section

variable {C : Ac.{0}} [Abel C] [Measured C] {X U : C} {J : Type} [Finite J]

private theorem outer_bound (p : BiproData (fun _ : J => X)) (a : J → Mor X U) (b : J → Mor U X) :
    (len C).rk (p.matrix p fun r c => a c ≫ₐ b r) ≤ len C U := by
  let i := p.iso.hom ≫ₐ bipro.desc a
  let j := bipro.lift b ≫ₐ p.iso.inv
  have m : p.matrix p (fun r c => a c ≫ₐ b r) = i ≫ₐ j := by
    apply p.entry_ext p
    intro r c
    rw [p.entry_matrix]
    have v : p.incl c ≫ₐ i = a c := by
      unfold i; rw [← Mor.seq_assoc,p.incl_iso_hom,bipro.incl_desc]
    have w : j ≫ₐ p.proj r = b r := by
      simp [j,p.iso_inv_proj]
    rw [BiproData.entry,Mor.seq_assoc,w, ← Mor.seq_assoc,v]
  rw [m]
  exact ((len C).rk_seq_le_left ..).trans ((len C).rk_le_tgt i)

end

variable {I : Type} {C : Ac.{0}} [Tensor C]
    {A : Room I C}

def song (d t : A.End) (n : ℕ) : A.End :=
  fun i j => Decay.word (d i j) (t i j) n

variable [Abel C] [Measured C]

/-- Mixed approximately per position. -/
def Mixed (d t : A.End) (e : ℝ) : Prop :=
  ∀ i j, (len C).rk (d i j) - (len C).rk (d i j ≫ₐ t i j ≫ₐ d i j) ≤
    e * len C (A.pair i j)

theorem Mixed.toeplitz [Flex C] {d t : A.End} {e : ℝ} (h : Mixed d t e) (he : 0 ≤ e)
    {n : ℕ} (hn : 0 < n) (s : Strip A (Fin n)) :
    ∃ (y : A.End) (f : s.rack.End),
      d ≫ₛ y ≫ₛ d = d ∧
      s.rack.Small f (1 / n) ∧
      (∀ c, A.Small (s.cell f c c - y) (n * (2*e))) ∧
      ∀ c r, c < r → ∃ k < n, A.Small (s.cell f r c - song d t k) (n * (2*e)) := by
  let p i j := (Decay.net _ _ (h i j)).some
  let f := s.matrix fun r c i j => (p i j).col c ≫ₐ (p i j).row r
  have pos : 0 < (n : ℝ) := by positivity
  have bound (c : Fin n) {l : ℝ} (hl : 0 ≤ l) :
      (c.val+1 : ℝ) * (2 * (e*l)) ≤ n * (2*e) * l := by
    simp only [mul_assoc]
    gcongr
    exact_mod_cast (show c.val + 1 ≤ n from c.isLt)
  refine ⟨fun i j => (p i j).y,f,funext fun i => funext fun j => (p i j).solves, ?_,?_,?_⟩
  · intro i j
    have b : (len C).rk (f i j) ≤ len C (A.pair i j) :=
      (outer_bound (s.pairing i j) (fun c => (p i j).col c) (fun r => (p i j).row r)).trans (p i j).small
    change _ ≤ 1 / (n:ℝ) * len C (s.pairing i j).obj
    rw [copylen,Nat.card_fin,one_div,inv_mul_cancel_left₀ pos.ne']
    exact b
  · intro c
    unfold f
    rw [s.cell_matrix]
    exact fun i j => ((p i j).diagonal c).trans (bound c ((len C).nonneg _))
  · intro c r l
    refine ⟨r.val - (c.val+1),lt_of_le_of_lt (Nat.sub_le ..) r.isLt,?_⟩
    unfold f
    rw [s.cell_matrix]
    exact fun i j => ((p i j).lower c r l).trans (bound c ((len C).nonneg _))

end OAI.NumberTheory.Langlands.Recording.Console
