module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Straight
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Touch.CrownsBranch
import OAI.AlgebraicGeometry.Langlands.Berk.Inner
import OAI.AlgebraicGeometry.Langlands.Berk.FinitePush

/-! # Straight arcs realizing near-central values -/

@[expose] public section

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
open Touch CFF

variable {c : Alto B i} {t : Fin d → ℝ} {k : ℝ}

/-- Earlier chords are proportional to the next wire. -/
def Bowed {V} {e} (a : c.chart.Arc ct V e) (t : Fin d → ℝ) : Prop :=
  ∃ g, Straight a g ∧ ∀ j, j < i → ‖g j‖ ≤ Real.exp (-t j)

variable (ct W ℓ u) in
def Sounds (t : Fin d → ℝ) (k : ℝ) (c : Alto B i) (V : Finset c.K.Places)
    (e a : ℝ) : Prop :=
  ∀ b, Strict F.K V b → (∀ w ∈ V, b w ≤ a) →
    ∀ ε : ℝ, 0 < ε → ∀ k', k < k' →
      ∃ a : c.chart.Arc ct V e,
        a.Γ.Full b ∧
        Bowed a t ∧ ∃ (z : a.Spot) (j : R.JAll) (y : X),
          op j • ℓ ∈ c.b.event r ∧
          W.Through a (op j • ℓ) z y ∧ u (j • y) < k' ∧
          ∀ w ∈ V, a.Γ.leg w (Berk.pt z) < ε


lemma Gleaming.sounds [Frames R.k F.K] [MotionAPI] [ReadingAPI] [JetLiftAPI]
    (v : Atrium H) (g : Gleaming ct W ℓ u t c k) :
    ∀ᶠ V in (atTop : Filter (Finset c.K.Places)), ∀ᶠ e in 𝓝[>] (0 : ℝ),
      ∃ r > 0, Sounds ct W ℓ u t k c V e r := by
  obtain ⟨δ,L,cr,seed⟩ := g
  have := cr.ne
  filter_upwards [cr.straight v,eventually_ge_atTop c.L] with V h sub
  filter_upwards [h] with e h
  obtain ⟨r,pos,h⟩ := h
  refine ⟨r,pos,fun b hb br ε hp k' hk => ?_⟩
  obtain ⟨x,get,low,J,Γ,s,full,-,hub⟩ :=
    (h.and ((seed k' hk).and (cr.strike v sub hb hp))).exists
  obtain ⟨J',f,q,eq⟩ := get J Γ s (fun w hw z => by
    have m : z ∈ Γ.star b := full.star.symm ▸ Set.mem_univ _
    exact (m _ hw).trans (br _ hw))
  obtain ⟨j,je,y,p,m⟩ := low.2.1
  refine ⟨q.arc,⟨J'.curve,?_,?_,?_⟩,⟨_,eq,fun _ => x.chord_le low s.head⟩,J'.z,j,y,
    je.symm ▸ low.1,je.symm ▸ ?_,m,?_⟩
  · change (Γ.pull f.map).star b = _
    rw [Γ.star_pull,full.star,Set.preimage_univ]
    rfl
  · change (Γ.pull f.map).inside b ⊆ Berk.inner F.K J'.A
    rw [Γ.inside_pull]
    exact fun z hz => (Berk.map_mem_inner_iff f.map f.finite z).mp (full.inside hz)
  · intro w hw
    obtain ⟨z,hz⟩ := full.lift w hw
    have fib := Berk.fullFibers_finite f.map f.finite f.inj
    obtain ⟨x,hx⟩ := fib.surj (Berk.pt z)
    obtain ⟨y,rfl⟩ := fib.classical_fiber hx
    refine ⟨y,?_⟩
    change Γ.branch (y.comp f.map) = w
    rw [Berk.map_pt] at hx
    rwa [Berk.pt_injective hx]
  · exact ⟨_,_,p,q.through⟩
  intro w hw
  change (Γ.pull f.map).leg w (Berk.pt J'.z) < ε
  rw [Γ.leg_pull,Berk.map_pt,f.over]
  exact hub _ hw

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
