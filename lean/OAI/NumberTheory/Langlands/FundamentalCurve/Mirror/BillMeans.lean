module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Bill
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Graded
public import OAI.NumberTheory.Langlands.DegreeFuel

/-! Bill from chart. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

set_option autoImplicit false
open Entangle
open scoped Matrix.Norms.Elementwise ENNReal

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {ι : Type} [Fintype ι]
variable {c : Chart L ι} {n : ℕ} {F : FlagChain L n}


lemma bill_at_means (h : c.Good F) {X} (hx : X ∈ tests ι) {D : Degree L}
    (on : ∀ {u}, c.reg u → D u = c.deg u X)
    (cell : ∀ {u v} (h : u ≤ v), c.reg u → c.reg v →
      cellFuel c.reg (c.d X) h = cellFuel D.rawP D.rawD h)
    {w} (hw : (c.gW F X).toReal - c.g F X X ≤ rk (⊤ : L) * w) :
    Bill D F.lo F.hi (fun i => c.θ F i X) w := by
  have ne {u} (hu : c.reg u) : D u ≠ ⊥ := by rw [on hu]; simp
  let E i := D.slice (F.le i) (ne (h.reg _)) (ne (h.reg _))
  have sum : c.gW F X = ∑ i, (E i).energy := by
    unfold Chart.gW FlagChain.chainFuel
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact (cell (F.le i) (h.reg _) (h.reg _)).trans
      (D.cellFuel_eq_energy _ (ne (h.reg _)) (ne (h.reg _)))
  have fin : ∀ i ∈ Finset.univ, (E i).energy ≠ ∞ := by
    have hf := h.finite X hx
    rwa [sum,ENNReal.sum_ne_top] at hf
  let t i := c.θ F i X
  have total i : (E i).total = t i * F.mass i := by
    rw [Degree.total_slice,on (u:=F.hi i) (h.reg _),on (u:=F.lo i) (h.reg _),EReal.toReal_coe,EReal.toReal_coe]
    rcases (F.le i).eq_or_lt with he|hl
    · simp [he,FlagChain.mass]
    · have := (F.mass_pos.mpr hl).ne'
      simp [t,Chart.θ]
      field_simp
  refine ⟨F.mass,0,fun i => (E i).energy.toReal - F.mass i * (t i * t i),
    F.sum_mass,by simp,?_,fun i => ⟨F.le i,ne (h.reg _),ne (h.reg _),?_⟩⟩
  · rw [Finset.sum_sub_distrib,← ENNReal.toReal_sum fin,← sum]
    exact hw
  · change RMS (E i) (t i) _ 0 _
    refine ⟨(E i).energy_lt_top.mp (fin _ (Finset.mem_univ _)).lt_top,rfl, ?_,?_⟩
    · rw [total,sub_self]
    · rw [total]; ring


end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
