module

public import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetFrob
public import OAI.NumberTheory.Langlands.LatticeModifications.GaugeLaws
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPerfect
import OAI.NumberTheory.Langlands.LatticeModifications.FrameGhost
import OAI.NumberTheory.Langlands.AG.PerfectLocal.Equal

/-! # Frobenius compatibility with gauges -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {l m : ℕ∞} {A B : CommAlgCat.{0} k}
  {E' E'' : Type} (d : ℤ) (σ : E ≃ E')

namespace ghostGauge

lemma isHom_F : Gr.IsHom (F p k n d σ) := by
  constructor
  intro A g h
  refine PerfectLocal.check p (X := ghostGauge p k n E ×ₛ ghostGauge p k n E) (g,h)
    (fun x => (F p k n d σ).app (x.1*x.2))
    (fun x => (F p k n d σ).app x.1 * (F p k n d σ).app x.2) ?_ ?_ ?_
  · intros; rw [← Hom.naturality, Gr.base_mul]; rfl
  · intros; rw [Gr.base_mul, ← Hom.naturality, ← Hom.naturality]; rfl
  · rintro B _ ⟨g,h⟩
    obtain ⟨g,rfl⟩ := pt_bijective.surjective g
    obtain ⟨h,rfl⟩ := pt_bijective.surjective h
    dsimp only
    rw [← map_mul, F_pt, F_pt, F_pt, map_mul, map_mul]


end ghostGauge

variable [Finite E] [Finite E']

namespace isoJet

@[simp] lemma F_ofGauge (L : latSpace p k n E A) (g : ghostGauge p k n E A) :
    (F p k n l d σ).app (ofGauge l L g) =
      ofGauge l ((latSpace.F p k n d σ).app L) ((ghostGauge.F p k n d σ).app g) := by
  refine checkGauge L g (fun L g => (F p k n l d σ).app (ofGauge l L g))
    (fun L g => ofGauge l ((latSpace.F p k n d σ).app L) ((ghostGauge.F p k n d σ).app g))
    ?_ ?_ ?_
  · intros; rw [← Hom.naturality, map_ofGauge]
  · intros; rw [map_ofGauge, ← Hom.naturality, ← Hom.naturality]
  · intros; simp

end isoJet

@[simp] lemma latSpace.F_gauge (L : latSpace p k n E A) (g : ghostGauge p k n E A) :
    (F p k n d σ).app ((ghostAc ..).act g L) =
      (ghostAc ..).act ((ghostGauge.F p k n d σ).app g) ((F p k n d σ).app L) := by
  simpa only [Space.comp_app, isoJet.F_ofGauge, isoJet.tgt_ofGauge] using (congrArg (·.app (isoJet.ofGauge 0 L g))
    (isoJet.F_tgt (p := p) (k := k) (n := n) d σ).symm)

lemma latSpace.SameJet.F {L : latSpace p k n E A} {g g'}
    (h : SameJet l L g g') :
    SameJet l ((F p k n d σ).app L)
      ((ghostGauge.F p k n d σ).app g) ((ghostGauge.F p k n d σ).app g') := by
  rw [SameJet, ← isoJet.F_ofGauge, ← isoJet.F_ofGauge, h]

end OAI.NumberTheory.Langlands.LatticeModifications
