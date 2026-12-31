module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallRainy
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Chip

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG

variable {R : Roster} {S : Shape R}


open MulOpposite Topology

def Beacon (S : Shape R) : Prop :=
  ∀ (b : Badge S R.home) (V : Set R.JAll), V ∈ 𝓝 1 →
    ∃ (l : ℕ) (Z : Space R.k) (f : Z ⟶ S.atlas l) (P : (S.gd l).Action f)
      (U : Subgroup R.JAll) (e : Detect P U),
      ↑U ⊆ V ∧ Branch f ∧ ∃ z, e.rel b z

private lemma stable {D : Setting R} (c : D.Stone → Bool) (hc : Continuous c) :
    {j : R.JAll | ∀ d, c (op j • d) = c d} ∈ 𝓝 1 := by
  let V : Set (R.JAll × D.Stone) := {x | c (op x.1 • x.2) = c x.2}
  have hv : IsOpen V :=
    (isOpen_discrete {p : Bool × Bool | p.1 = p.2}).preimage
      ((hc.comp ((continuous_op.comp continuous_fst).smul continuous_snd)).prodMk
        (hc.comp continuous_snd))
  obtain ⟨W, U, hw, _, hw1, hu, s⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := 1)) isCompact_univ hv
      (by rintro ⟨_, d⟩ ⟨rfl : _ = 1, -⟩; simp [V])
  exact Filter.mem_of_superset (hw.mem_nhds (hw1 rfl))
    fun j hj d => @s (j, d) ⟨hj, hu (Set.mem_univ _)⟩


lemma exhibit_of_beacon (R : Roster) [ColorAPI R] [Rainy R] (H : ∀ S : Shape R, Beacon S) :
    ExhibitAPI R := by
  classical
  constructor
  intro D S b A h
  let c : D.Stone → Bool := fun d => if d ∈ D.plaques.extend A then true else false
  have hc : IsLocallyConstant c := by
    have ha := D.plaques.clopen_extend h
    apply IsLocallyConstant.iff_isOpen_fiber.mpr
    intro v
    change IsOpen {d | c d = v}
    cases v
    · simp [c]
      exact ha.compl.isOpen
    · simpa [c] using ha.isOpen
  obtain ⟨l, Z, f, P, U, e, sub, branch, z, hz⟩ := H S b _ (stable c hc.continuous)
  have clear := ColorAPI.clear branch P
  obtain ⟨p, dye, -⟩ := (clear.law e).dye
    (show Coded U c from ⟨hc, fun _ hj => sub hj⟩)
  obtain ⟨X, hx, ⟨g, hg⟩, -⟩ := Rainy.realize p (clear.colors Bool)
  refine ⟨X, hx, fun d d' ed => ?_⟩
  have eq : p.pick b.inspector d = p.pick b.inspector d' :=
    (hg _ d).symm.trans ((congrArg g.f.app ed).trans (hg _ d'))
  have dy := dye (Field.toIsField R.k) b z hz d
  rw [eq] at dy
  have ce : c d = c d' :=
    (dy (by rw [Space.map_id]; exact (p.base _ _).trans (e.over b z hz))
      (⊥ : PrimeSpectrum R.k)).symm.trans (dye (Field.toIsField R.k) b z hz d' _ _)
  simpa [c] using ce

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
