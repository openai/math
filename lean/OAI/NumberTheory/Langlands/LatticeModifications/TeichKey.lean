module

public import OAI.NumberTheory.Langlands.LatticeModifications.TeichOrientation
public import OAI.NumberTheory.Langlands.LatticeModifications.GhostJet
public import OAI.NumberTheory.Langlands.LatticeModifications.Affine
public import OAI.NumberTheory.Langlands.AG.PerfectionScheme
public import OAI.NumberTheory.Langlands.LatticeModifications.GaugeLaws

/-! # Actor jet from a Teichmüller increment -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.teich
open AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p]
    [PerfectRing k p] (n : ℕ) (E : Type) (l : ℕ)

lemma emit_origin (m : ℕ∞) {A : CommAlgCat.{0} k} (x : pt k A) :
    (emit p k n E l m).app ((origin ..).app x) = 1 := by
  let a : pt k ⟶ (jet p k n E m).perfection p :=
    ⟨fun _ => 1, fun φ _ => (Gr.base_one _ φ).symm⟩
  have h : origin .. ≫ emit p k n E l m = a := by
    have : IsPerfect p (pt k) := ⟨fun _ => ⟨fun _ _ _ => rfl,fun _ => ⟨(),rfl⟩⟩⟩
    apply perfection.hom_ext
    refine hom_ext fun B _ => ?_
    change Gauge.trunc m (Teich.gauge p (Teich.valid_zero (l := l))) = (1 : jet p k n E m B)
    rw [Teich.gauge_zero,map_one]
    rfl
  exact congrArg (·.app x) h

variable [Finite E]

/-- Actor iso-jet of any level. Inverse Teich gauge on the standard lattice. -/
def arrow (m : ℕ∞) : teich p k n E l ⟶ isoJet p k n E m where
  app u := isoJet.ofGauge m (latSpace.std p n E _)
    ((ghostGauge.ofJet ..).app (((emit p k n E l ⊤).app u)⁻¹))
  naturality φ _ := by
    rw [isoJet.map_ofGauge, latSpace.map_std, ← Hom.naturality, Gr.base_inv, Hom.naturality]

variable {p k n E l}
variable (m : ℕ∞) {A : CommAlgCat.{0} k} (x : teich p k n E l A)

lemma src_arrow : (isoJet.src ..).app ((arrow _ _ _ _ _ m).app x) = latSpace.std p n E _ :=
  isoJet.src_ofGauge ..

lemma tgt_arrow : (isoJet.tgt ..).app ((arrow _ _ _ _ _ m).app x) = latSpace.std p n E _ := by
  simp only [arrow]
  rw [isoJet.tgt_ofGauge]
  exact ghostGauge.ofJet_std _

lemma lower_arrow {m' : ℕ∞} (h : m' ≤ m) :
    (isoJet.lower h).app ((arrow ..).app x) = (arrow ..).app x :=
  isoJet.lower_ofGauge _ _ _

variable (p k n E l) in
lemma arrow_origin (x : pt k A) :
    (arrow p k n E l m).app ((origin ..).app x) =
      (isoJet.refl ..).app (latSpace.std p n E _) := by
  simp only [arrow]
  rw [emit_origin, inv_one, ghostGauge.isHom_ofJet.one, isoJet.ofGauge_one]

end OAI.NumberTheory.Langlands.LatticeModifications.teich
