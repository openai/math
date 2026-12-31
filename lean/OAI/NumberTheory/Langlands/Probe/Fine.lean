module

public import OAI.NumberTheory.Langlands.Probe.MeshPlans
import OAI.NumberTheory.Langlands.Probe.MeshTail
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.PriceSector

/-!
# Eval estimates and funding from fine projections
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open CategoryTheory

variable {ι : Type} [Fintype ι] {C A : TriCat.{0}}

/-- Availability of fine projections in all zooms. -/
def Fine (d : ι → ℕ) (B : MeshTable) (Γ : (ι → ℚ) → C ⥤ A)
    (P : Price A) (V : Price C) (z : ι → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ u : Zoom ι, (∀ i, B.height ε ≤ (u.param z i).im) →
    ∃ (D : TriCat.{0}) (Δ : (ι → ℤ) → D ⥤ A) (Q : Price D) (F : C ⥤ D),
      Boxed d Δ ∧ MeshAccuracy d Δ P Q (u.param z) ε (B.cost ε) ∧ MeshMatch V Q F ε ∧
        ∀ j X, Nonempty ((Δ j).obj (F.obj X) ≅ (Γ (u.index j)).obj X)

namespace Fine

variable {d : ι → ℕ} {B : MeshTable} {Γ : (ι → ℚ) → C ⥤ A}
  {P : Price A} {V : Price C} {z : ι → ℂ}
  (h : Fine d B Γ P V z) (hz : z ∈ upper)

include h hz

lemma eval_ge {p X} (x) (a : V.Ge p X) :
    P.Ge (p - right d z (real x)) ((Γ x).obj X) := by
  intro q l
  let ε := (p - right d z (real x) - q) / 3
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨u,o,ht,-⟩ := Zoom.exists_at hz x (B.height_pos ε)
  obtain ⟨_,_,_,_,_,m,pr,iso⟩ := h ε he u ht
  have g := m.eval_ge 0 (pr.sends.ge a)
  rw [u.param_right_zero, o] at g
  have G := P.high_iso (g (a := q) (by unfold ε; linarith)) (iso 0 X).some
  rwa [u.index_zero, o] at G

lemma eval_low {p X} (x) (a : V.Low p X) :
    P.Low (p + left d z (real x)) ((Γ x).obj X) := by
  refine P.low_of_forall fun q l => ?_
  let ε := (q - (p + left d z (real x))) / 2
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨u,o,ht,-⟩ := Zoom.exists_at hz x (B.height_pos ε)
  obtain ⟨_,_,_,_,_,m,pr,iso⟩ := h ε he u ht
  have g := m.eval_low 0 (pr.sends.low a)
  rw [u.param_left_zero, o] at g
  have G := P.low_iso (P.low_mono (q := q) g (by unfold ε; linarith)) (iso 0 X).some
  rwa [u.index_zero, o] at G

lemma funded : Funded d (B.gauge d) Γ P V z where
  eval {x R} b X := by
    obtain ⟨u,o,ht,n⟩ := Zoom.exists_at hz x (B.height_pos 1)
    obtain ⟨_,_,_,_,_,m,pr,iso⟩ := h 1 one_pos u ht
    have g := (m.eval_mass (n R b) _).trans
      (mul_le_mul_of_nonneg_left (pr.cost X) (B.cost_pos ..).le)
    rw [P.mass_iso (iso 0 X).some, u.index_zero, o, ← mul_assoc] at g
    exact g
  near x {_ _} hr hd t ht := by
    obtain ⟨j,b,rfl⟩ := (B.mem_tests ..).mp ht
    exact (B.plan_good _ _ _ _ _ hz hr hd).in_box j b
  recover_lower x {r δ} hr hd X p {e} he b := by
    let a := B.plan d z x r δ
    have g : B.Good d z x r δ a := B.plan_good d z x r δ hz hr hd
    obtain ⟨_,_,_,_,c,m,pr,iso⟩ := h a.ε a.pos a.u g.height
    have t := m.lower (X := X) (p := p) c pr a.pos a.le g.near he (fun j hj => by
      rw [P.mass_iso (P.lower_iso p (iso j X).some).some]
      exact b _ ((B.mem_tests ..).mpr ⟨j,hj,rfl⟩))
    refine le_trans (V.monotone_mass_lower X ?_) t
    linarith [g.left']

  recover_upper x {r δ} hr hd X p {e} he b := by
    let a := B.plan d z x r δ
    have g : B.Good d z x r δ a := B.plan_good d z x r δ hz hr hd
    obtain ⟨_,_,_,_,c,m,pr,iso⟩ := h a.ε a.pos a.u g.height
    have t := m.upper (X := X) (p := p) c pr a.pos a.le g.near he (fun j hj => by
      rw [P.mass_iso (P.upper_iso p (iso j X).some).some]
      exact b _ ((B.mem_tests ..).mpr ⟨j,hj,rfl⟩))
    refine le_trans (V.antitone_mass_upper X ?_) t
    linarith [g.right']

end Fine
end OAI.NumberTheory.Langlands.Probe
