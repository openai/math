module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Light
public import OAI.NumberTheory.Langlands.AG.SpaceScheme
import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Patch

/-!
# Gluing lines along k-points
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space QC _root_.CategoryTheory

variable {k : Type} [Field k] {X : Space k}

def Sharp (X : Space k) : Prop :=
  ∀ (c : Chart X) (a b : c.A), (∀ φ : c.A ⟶ baseAlg k, φ a = φ b) → a = b

namespace DotRule

variable {L : Line X} (P : (x : Dot X) → L.sheaf.obj x → Prop)

def Local (c : Chart X) : Prop :=
  Nonempty (L.Frame c.x) ∧
  ∃ m, ∀ x φ (e : X.map φ c.x = x), P x (L.sheaf.map φ e m)

/-- A k-point factors through any chart containing its image. -/
theorem factors (x : Dot X) (c : Chart X)
    (h : point x ⊥ ∈ c.range) : ∃ φ, X.map φ c.x = x := by
  apply c.isChart.factor
  rintro _ ⟨p,rfl⟩
  rwa [Subsingleton.elim p ⊥]

theorem glue (dense : Sharp X)
    (uniq : ∀ x m n, P x m → P x n → m = n)
    (cover : ∀ p : X.Pt, ∃ c : Chart X, p ∈ c.range ∧ Local P c) :
    ∃ s : L.sheaf.Sec, ∀ x, P x (s.eval x) := by
  choose c hc h using cover
  choose m hm using fun p => (h p).2
  refine Exists.imp ?_ (patch c (fun p => ⟨p, hc p⟩) m ?_)
  · intro s hs x
    obtain ⟨φ,e⟩ := factors x _ (hc (point x ⊥))
    rw [hs _ _ φ e]
    exact hm _ _ _ e
  · intro i j a f ef g eg
    obtain ⟨fr⟩ := (h i).1
    let t := fr.map f ef
    refine t.coeff_injective (dense a _ _ ?_)
    intro φ
    rw [← t.coeff_map φ rfl, ← t.coeff_map φ rfl, L.sheaf.map_map, L.sheaf.map_map]
    exact congrArg _ (uniq _ _ _ (hm i ..) (hm j ..))

end DotRule

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
