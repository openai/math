module

public import OAI.NumberTheory.Langlands.GM.Sled
public import OAI.NumberTheory.Langlands.GM.RayMap

/-!
# Parameters over field.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open _root_.Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)

variable {G}
variable {α β : Weight G} {X Y : Matrix ι ι ℂ}

variable {a b : (Matrix ι ι ℂ)ˣ} {θ φ : Whirl G}


variable {D : Subfield ℂ}
local notation "R" => D.toSubring.matrix (n := ι)

private lemma uexp_over (hx : Ray α X) (ha : α ≠ 0) (hm : X ∈ R) :
    Over D (uexp X) := by
  obtain ⟨n,h⟩ := hx.nilpotent ha
  change NormedSpace.exp X ∈ R
  rw [NormedSpace.exp_eq_tsum ℂ]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range n)]
  · apply (R).sum_mem
    intro j _
    have hj := (R).pow_mem hm j
    exact fun _ _ => D.mul_mem (D.inv_mem (natCast_mem D _)) (hj _ _)
  intro j hj
  rw [pow_eq_zero_of_le (by simpa using hj : n ≤ j) h, smul_zero]

open scoped ComplexOrder in
private lemma twin_rational (hd : Diadem G) (hg : Stable D G) (ha : Root α) :
    ∃ q : Twin α, q.X ∈ R ∧ q.Y ∈ R := by
  obtain ⟨X,hx,mx,nx⟩ : ∃ X, Ray α X ∧ X ∈ R ∧ X ≠ 0 := by
    by_contra! h
    obtain ⟨X,hx,nx⟩ := ha.vector
    exact nx (Submodule.mem_bot ℂ |>.mp (ray_rational_test hd.cut hg α ⊥
      (fun X hX mX => h X hX mX ▸ Submodule.zero_mem _) hx))
  let V : Submodule ℂ A := {
    carrier := {Y | trace (X*Y) = 0}
    add_mem' := fun hy hz => show trace (_ * _) = 0 by rw [mul_add, trace_add,hy,hz,add_zero]
    zero_mem' := show trace (X*0) = 0 by simp
    smul_mem' := fun _ _ hy => show trace (_ * _) = 0 by rw [mul_smul_comm,trace_smul,hy,smul_zero] }
  obtain ⟨Y,hy,my,t⟩ : ∃ Y, Ray (-α) Y ∧ Y ∈ R ∧ trace (X*Y) ≠ 0 := by
    by_contra! h
    exact (trace_pos nx).ne' (ray_rational_test hd.cut hg (-α) V h (hx.adj hd))
  let s := (2 / (wdot α α : ℂ)) / trace (X*Y)
  have ms : s ∈ D := D.div_mem (D.div_mem (ofNat_mem D _) (by rw [Rat.cast_def]; exact D.div_mem (intCast_mem _ _) (natCast_mem _ _)))
    (D.sum_mem (fun i _ => (R).mul_mem mx my i i))
  refine ⟨⟨_,_,hx,hy.smul s,ha.ne,?_⟩,mx, fun i j => D.mul_mem ms (my i j)⟩
  dsimp only [s]
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hx.bracket_opposite hd hy,
    smul_smul, div_mul_cancel₀ _ t, cor, map_smul]

lemma sled_over (hd : Diadem G) (hg : Stable D G) :
    ∃ p : Rig G, ∀ l z, (∀ i, z i ∈ D) → Over D (sled p l z) := by
  choose p hx hy using fun i : Key G => twin_rational hd hg i.property.toRoot
  refine ⟨p, ?_⟩
  intro l z hz
  induction l with
  | nil => rw [sled_nil]; exact Over.one
  | cons i l ih =>
    rw [sled_cons, Twin.n]
    have hh (t) (ht : t ∈ D) : Over D ((p i).x t) :=
      uexp_over ((p i).left.smul _) (p i).ne (fun j k => D.mul_mem ht (hx i j k))
    have hk : Over D ((p i).y 1) := by
      rw [Twin.y, one_smul]
      exact uexp_over (p i).right (neg_ne_zero.mpr (p i).ne) (hy i)
    have hm := hh _ (D.neg_mem D.one_mem)
    exact ((hh _ (hz i)).mul ((hm.mul hk).mul hm)).mul ih
