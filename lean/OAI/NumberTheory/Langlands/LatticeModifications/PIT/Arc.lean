module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rail
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-!
# Geometry of rail intervals
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT


open Supply Cube Finset

namespace Arc

variable {n : ℕ}
variable (k : ℕ) (t : ℚ) (b : Fin n → ℕ)

def part (j : Fin n) : Finset (Keys n k) :=
  univ.filter fun z => z.1 = j ∧ b j ≤ z.2.val ∧ z.2.val < b j + count k t

lemma mem (j z) :
    z ∈ part k t b j ↔ z.1 = j ∧ b j ≤ z.2.val ∧ z.2.val < b j + count k t := by simp [part]

lemma disj : Pairwise fun j l => Disjoint (part k t b j) (part k t b l) :=
  fun _ _ ne => disjoint_left.mpr fun _ x y =>
    ne (((mem ..).mp x).1.symm.trans ((mem ..).mp y).1)

lemma bot : sectionAt k t b ⊥ = ∅ := by
  ext z; simp [sectionAt]

lemma mono {v w} (h : v ≤ w) : sectionAt k t b v ⊆ sectionAt k t b w := by
  intro z x
  simp only [sectionAt,mem_filter] at *
  exact ⟨x.1,(h z.1) x.2.1,x.2.2⟩

lemma entire (v) :
    sectionAt k t b v = (univ.filter fun j => v j).biUnion (part k t b) := by
  ext z
  simp [sectionAt,mem]

structure Fits : Prop where
  pos : 0 < t
  align : Aligned k t
  fits j : b j + count k t ≤ span k

variable {k t b}

lemma fits_one (h : 1 ≤ k) : Fits k 1 (0 : Fin n → ℕ) :=
  ⟨one_pos,.one _,fun j => by
    simpa [count,span] using Nat.mul_le_mul_right k.factorial h⟩

lemma Fits.mul (f : Fits k t b) : count k t * mesh k = t := f.align.floor f.pos.le

lemma Fits.count_pos (f : Fits k t b) : 0 < count k t := by
  by_contra! h
  exact f.pos.ne (by simpa [Nat.eq_zero_of_le_zero h] using f.mul)

lemma Fits.card (f : Fits k t b) (j) : (part k t b j).card = count k t := by
  refine Eq.trans ?_ (card_range _)
  refine card_bij (fun z _ => z.2.val - b j) ?_ ?_ ?_
  · intro z x
    rw [mem] at x; rw [mem_range]; omega
  · intro z x y h e
    rw [mem] at x h
    exact Prod.ext (x.1.trans h.1.symm) (Fin.ext (by omega))
  · intro l h
    rw [mem_range] at h
    exact ⟨(j,⟨b j + l,by have := f.fits j; omega⟩),
      (mem ..).mpr ⟨rfl,Nat.le_add_right ..,Nat.add_lt_add_left h _⟩,by simp⟩

lemma Fits.card_section (f : Fits k t b) (v) :
    (sectionAt k t b v).card = level v * count k t := by
  rw [entire,card_biUnion (t := part k t b) (fun _ _ _ _ h => disj k t b h)]
  simp only [f.card,sum_const,smul_eq_mul,level,← sum_filter]
  simp

lemma uniform_width {J : Type} {W : J → Tokens} (pw : Pairwise fun j k => Disjoint (W j) (W k))
    {x} (a : ∀ j, (W j).width = x) (s : Finset J) :
    Tokens.width (s.biUnion W) = s.card • x := by
  ext i
  rw [Tokens.width, sum_biUnion (t := W) (fun _ _ _ _ h => pw h)]
  change ∑ j ∈ s, (W j).width i = s.card • x i
  simp only [a,sum_const]

variable {W : Keys n k → Tokens} {x : Col → ℚ}

lemma Fits.smul (f : Fits k t b) : count k t • mesh k • x = t • x := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, f.mul]

lemma Fits.width (f : Fits k t b) (pw : Pairwise fun j l => Disjoint (W j) (W l))
    (a : ∀ j, (W j).width = mesh k • x) (j) :
    Tokens.width ((part k t b j).biUnion W) = t • x := by
  rw [uniform_width pw a, f.card, f.smul]

lemma Fits.width_section (f : Fits k t b) (pw : Pairwise fun j l => Disjoint (W j) (W l))
    (a : ∀ j, (W j).width = mesh k • x) (v) :
    Tokens.width ((sectionAt k t b v).biUnion W) = level v • t • x := by
  rw [uniform_width pw a, f.card_section, mul_smul, f.smul]

variable (k t b)
lemma diff {v w} (e : Edge v w) :
    sectionAt k t b w \ sectionAt k t b v = part k t b e.step.choose := by
  have s := e.step.choose_spec
  ext z
  by_cases h : z.1 = e.step.choose
  · simp [sectionAt,mem,h,s.src,s.tgt]
  · simp [sectionAt,mem,h,s.same _ h]

end Arc
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
