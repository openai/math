module

public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Pair
public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Writes

/-!
# One-word price
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Easel

open Supply


namespace Scheme

open Vacuum Dust Finset

variable {S : Scheme} {d : Draft} {T : Tray} {A B C : Tokens} {m : Marker}

open Filter

variable {I : Type} {U : UFrame I} {N : I → Ac.{0}} [∀ i, Tensor (N i)]
    {r : I → RateCard} {c : ∀ i, Cost (N i)}

    {w : ∀ i, Weave (N i) Badge} {V : ℕ → (Col → ℝ) → ℝ}
    {vol : (Col → ℝ) → ℝ} {j : Job} {t : Tune}

open scoped Topology

def Aligned (S : Scheme) (d : Draft) (T : Tray)
    (V : ℕ → (Col → ℝ) → ℝ) (vol : (Col → ℝ) → ℝ) (j : Job) :=
  ∀ A, Box S.face T.kit j.R' A →
    |V S.col.1 (ray S.face (S.net d A)) - vol A.widthR| ≤ g j / 2

lemma measure (p : S.Legible d T)
    (a : S.Aligned d T V vol j)
    {w₀ : ∀ i, Weave (N i) Badge}
    (h : Soot.Yield U (T.shelf S.face) t r c w S.arity V)
    (q : Oracle U (T.shelf S.face) j.t r c w₀ V)
    (k : ∀ᶠ i in U.f, (w₀ i).b = (w i).b)
    (s : ∀ᶠ i in U.f, Installation T.badges (c i) (w i))
    (A : Tokens) :
    ∀ᶠ i in U.f, S.Measure d T (r i) (c i) (w i) vol j A := by
  by_cases b : Box S.face T.kit j.R' A ∧ A.Nonempty ∧ S.Coat A
  swap
  · exact Eventually.of_forall fun _ => ⟨fun x y z => (b ⟨x,y,z⟩).elim⟩
  obtain ⟨b,n,m⟩ := b
  have v := abs_le.mp (a A b)
  by_cases z : A.Plain
  · have u := stroke S d n
    have e := q.core.rank (u.unary (p.base b.valid))
    rw [u.width_eq, show ((S.base d A).width S.col) = S.net d A from (net_plain z).symm] at e
    filter_upwards [k,s,Metric.tendsto_nhds.mp e _ (half_pos (g_pos j))] with i k s g
    change dist ((c i).rank ((w₀ i).b.v _) / _) _ < _ at g
    rw [Real.dist_eq,abs_lt,k] at g
    constructor
    intro _ _ _
    dsimp only
    rw [(p.writes s.valid s.flat).page b.valid z]
    exact ⟨by linarith only [v.2,g.2],fun _ => by linarith only [v.1,g.1]⟩
  have fee := p.fee b.valid (b.nonneg _) m z
  have e := h.fee (fun _ _ => rfl) fee _ (half_pos (g_pos j))
  rw [← net_tune] at e
  filter_upwards [s,e] with i s e
  constructor
  intro _ _ _
  refine ⟨le_trans (le_trans ?_ e) (by linarith only [v.2]),fun x => (z x).elim⟩
  apply div_le_div_of_nonneg_right _ ((r i).unit_pos _).le
  change (c i).rank ((w i).v _) ≤ _
  have f := p.fits b.valid
  rw [←s.workshop.toMeter.split_mono (s.valid.split f)]
  exact s.workshop.toMeter.complex (s.valid.complex f)

end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.Easel
