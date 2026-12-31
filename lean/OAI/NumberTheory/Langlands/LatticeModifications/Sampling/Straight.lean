module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Chimes

/-! # Sweeping straight -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s₀ : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s₀ d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}
    {I : Type} {U : UFrame I} (T : TwoStage F U)

open UFrame Filter
open scoped Ultra
open MulOpposite _root_.Topology

variable {i : Fin d}

open Touch
variable {c : Alto B i} {δ e : ℝ} {V : Finset c.K.Places}

def Straight (a : c.chart.Arc ct V e) (g : Fin d → F.K) : Prop :=
  ∀ j, j < i → a.y (c.a.wire.val j) =
    algebraMap F.K (F.perf a.A).B (g j) * F.evalReg c.K a.Γ a.sub c.foot

variable {L : Filter (Touch ct c δ)} (cr : Crown L)
  (v : Atrium H)
include v cr

lemma Touch.Crown.straight [MotionAPI] [ReadingAPI] [JetLiftAPI] :
    ∀ᶠ V in (atTop : Filter (Finset c.K.Places)),
      ∀ᶠ e in 𝓝[>] (0 : ℝ),
        ∃ r > 0, ∀ᶠ x in L, ∀ (J : Fount F) (Γ : CFF.Frame F.K V J.A),
          Strike x J Γ → LegsBound Γ V r →
          ∃ (J' : Fount F) (f : J.Cover J') (q : Quill x J' (Γ.pull f.map) e),
            Straight q.arc x.chord := by
  filter_upwards [cr.chimes v] with V h
  obtain ⟨r,pos,b⟩ := h
  have near (a : ℝ) {y : ℝ} (hy : 0 < y) :
      ∀ᶠ e in 𝓝[>] (0 : ℝ), a * e ≤ y :=
    (tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_const.mul continuous_id).tendsto _)).eventually
        (ge_mem_nhds (by simpa))
  filter_upwards [near 2 cr.pos,near 1 pos,near (3 * (R.p : ℝ)^O.level) pos,
    eventually_mem_nhdsWithin] with e he l m ep
  obtain ⟨k,kp,ready⟩ := c.b.backdrop.short_ready F (δ := e) ep
  refine ⟨_,lt_min pos kp,?_⟩
  filter_upwards [b] with x h J Γ s short
  obtain ⟨J',f,y,ch⟩ := h J Γ s (fun w hw z => le_of_le_min_left (short w hw z))
  obtain ⟨q,g⟩ := x.quill s.sub he (by simpa using l) m (s.pull f).ctr
    (ready _ _ (fun w hw z => by
      rw [Γ.leg_pull]; exact le_of_le_min_right (short w (s.sub hw) _)))
    y ch.lift ch.time ch.close
  subst y
  exact ⟨_,_,q,ch.front⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
