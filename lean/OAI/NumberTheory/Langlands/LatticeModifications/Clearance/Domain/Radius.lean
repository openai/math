module

public import OAI.NumberTheory.Langlands.LatticeModifications.Site
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Head.Loom
import OAI.NumberTheory.Langlands.LatticeModifications.Clearance.Rate

/-!
# Uniform center-lifting radius

The shapes in this claim already represent Kronecker vectors. Thus
one can in fact fix the reserve downpayment *before* any center
choices (provided the aperture lower bound is uniform).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clearance

open Wall Mandate Supply Filter _root_.Topology

section
variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}

/-- A radius supported at apertures ≥ k. -/
structure Domain.Radius (D : Domain c) (k r : ℝ) : Prop where
  domain : D.Good
  aperture : 0 < k
  pos : 0 < r
  le : r ≤ D.σ
  room : ∃ δ > 0, D.Buffered δ ∧ r / k * panelFactor Leg ≤ D.σ * δ

end

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {D : Domain S.clock}
variable {k r κ : ℝ}

lemma Domain.Good.radius (d : D.Good) (hk : 0 < k) :
    ∀ᶠ r in 𝓝[>] 0, D.Radius k r := by
  obtain ⟨δ,dp,b⟩ := Domain.Good.buffer d (fun _ => Nat.zero_lt_succ _)
  have room : ∀ᶠ r in 𝓝 (0:ℝ), r / k * panelFactor S.Leg ≤ D.σ * δ :=
    ((continuousAt_id.div_const k).mul continuousAt_const).eventually
      (ge_mem_nhds (by simpa using mul_pos d.pos dp))
  filter_upwards [self_mem_nhdsWithin,
    ((eventually_le_nhds d.pos).and room).filter_mono nhdsWithin_le_nhds]
    with r pos ⟨e,g⟩
  exact ⟨d,hk,pos,e,δ,dp,b,g⟩

namespace Domain.Radius

variable (R : D.Radius k r) (bound : k ≤ κ)
include R bound

private lemma rate (s : Stage l) :
    Rate D s Regalia.kronecker κ r where
  pos := R.pos
  aperture := lt_of_lt_of_le R.aperture bound
  cost i := by
    have : (∑ j, |Regalia.kronecker i (s.panel.symm j)|) = 1 := by
      classical
      rw [← Equiv.sum_comp s.panel]
      simp [Regalia.kronecker, apply_ite abs]
    rw [this,mul_one]
    exact R.le
  room := by
    obtain ⟨δ,dp,b,c⟩ := R.room
    exact ⟨δ,dp,b,le_trans
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left R.pos.le R.aperture bound)
        panelFactor_pos.le) c⟩

variable {P : Site l y} (g : P.Good)
include g

lemma covers (H : Head P) {G : Face} (sub : G ⊆ P.F) (ne : G.Nonempty)
    (colors : ∀ i ∈ G, P.t.colors i ∈ D.K) {w : G → ℚ}
    (load : Load S.clock D.σ (fun i => P.t.colors i.val) w) :
    H.Covers w κ r := by
  obtain ⟨i,hi⟩ := ne
  apply H.cover g (s := H.scene g) rfl R.pos
  exact (rate R bound _).pay R.domain g rfl sub colors ⟨i,hi⟩ load

lemma both (H : Head P) {L : Layout P} (red : L.Red D) :
    H.Covers L.hx κ r ∧ H.Covers L.hy κ r := by
  have x : P.X ⊆ P.F := Finset.subset_union_left
  have y : P.Y ⊆ P.F := Finset.subset_union_right
  exact ⟨R.covers bound g H x ⟨_,P.i.2⟩ (fun i h => red.colors i (x h)) red.left,
    R.covers bound g H y ⟨_,P.j.2⟩ (fun i h => red.colors i (y h)) red.right⟩

end Domain.Radius

end OAI.NumberTheory.Langlands.LatticeModifications.Clearance
