module

public import OAI.NumberTheory.Langlands.WD.Sub
public import OAI.NumberTheory.Langlands.FRep.FRepSubquot

/-!
# Monodromy filtration

We define it explicitly in terms of kernels and images. Also `D.gr` (grade)
and `D.top` (primitive quotient), both with full Weil action.
See P7 def:M.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  (D : WD k W)

/-- Increasing monodromy filtration centered at zero. A vector killed by
`N^(m+1)` is in filtration m, so its `N^i` image is in filtration m - 2i.
Span these. -/
def fil (j : ℤ) : Submodule k D :=
  ⨆ m : ℕ, ⨆ i : ℕ, ⨆ _ : (m : ℤ) - 2 * i ≤ j,
    (LinearMap.ker (D.N ^ (m + 1))).map (D.N ^ i)

/-- Criterion for a submodule to contain a filtration step. -/
theorem fil_le_iff {j : ℤ} {S : Submodule k D} :
    D.fil j ≤ S ↔
      ∀ m i : ℕ, (m : ℤ) - 2 * i ≤ j → ∀ x : D, (D.N ^ (m + 1)) x = 0 →
        (D.N ^ i) x ∈ S := by
  simp only [fil, iSup_le_iff, Submodule.map_le_iff_le_comap]
  rfl

theorem mem_fil {j : ℤ} {m i : ℕ} (h : (m : ℤ) - 2 * i ≤ j)
    {x : D} (hx : (D.N ^ (m + 1)) x = 0) :
    (D.N ^ i) x ∈ D.fil j :=
  (D.fil_le_iff.mp le_rfl) m i h x hx

theorem monotone_fil : Monotone D.fil := by
  intro a b h
  exact D.fil_le_iff.mpr fun _ _ hi _ => D.mem_fil (hi.trans h)

theorem N_mem_fil {j : ℤ} {x : D} (hx : x ∈ D.fil j) :
    D.N x ∈ D.fil (j - 2) := by
  suffices D.fil j ≤ (D.fil (j - 2)).comap D.N from this hx
  refine D.fil_le_iff.mpr fun m i hi x hx => ?_
  rw [Submodule.mem_comap, ← Module.End.mul_apply, ← pow_succ']
  exact D.mem_fil (by omega) hx

theorem act_mem_fil (g : W) {j : ℤ} {x : D} (hx : x ∈ D.fil j) :
    D.r.ρ g x ∈ D.fil j := by
  suffices D.fil j ≤ (D.fil j).comap (D.r.ρ g) from this hx
  refine D.fil_le_iff.mpr fun m i hi x hx => ?_
  rw [Submodule.mem_comap, D.relation_power]
  exact Submodule.smul_mem _ _ <|
    D.mem_fil hi ((D.kerPow _).apply_mem_toSubmodule g hx)

/-- Monodromy filtration as Weil subrepresentation. -/
def filSub (j : ℤ) : D.r.Subrep where
  toSubmodule := D.fil j
  apply_mem_toSubmodule g _ := D.act_mem_fil g

/-- Monodromy grade j. -/
@[instance_reducible]
def gr (j : ℤ) : FRep k W := D.r.subquot (D.filSub j) (D.filSub (j - 1))

theorem openKer_gr (j : ℤ) : (D.gr j).OpenKer :=
  (D.openKer.sub _).quot _

/-- Primitive quotient in length m + 1: strings' initial vectors, filtering
coinvariants by length and taking associated graded. -/
@[instance_reducible]
def top (m : ℕ) : FRep k W :=
  D.coinv.subquot (D.coinvFil (m + 1)) (D.coinvFil m)

theorem openKer_top (m : ℕ) : (D.top m).OpenKer :=
  (D.openKer_coinv.sub _).quot _

end OAI.NumberTheory.Langlands.WD
