module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Basis
public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsPalette
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology

/-!
# Uniform spanning on a ramp
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Topology Supply

variable {Leg I : Type} {c : ClockData Leg}

def ClockData.ShowAxes (c : ClockData Leg) [DecidableEq c.Panel]
    {C : Type} [Fintype C] (cols : C → c.Color) (M : ℝ) :=
  ∀ p : c.Panel, ∃ x, c.span (c.polar cols x) = Pi.single p 1 ∧ ∀ a, |x a| ≤ M

variable [Fintype Leg]

private theorem lower {l : Filter I} {t : I → c.Color} (h : ∃ x, Tendsto t l (𝓝 x)) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ i in l, ∀ j, d ≤ c.len (t i) j := by
  obtain ⟨x,h⟩ := h
  suffices ∀ s : Finset c.Jump, ∃ d : ℝ, 0 < d ∧ ∀ j ∈ s, d < c.len x j by
    obtain ⟨d,p,n⟩ := this .univ
    refine ⟨d,p,eventually_all.mpr fun j => ?_⟩
    exact (tendsto_pi_nhds.mp ((c.continuous_len.tendsto _).comp h) j).eventually
      (le_mem_nhds (n j (Finset.mem_univ j)))
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert j s _ ih =>
    obtain ⟨d,p,n⟩ := ih
    obtain ⟨e,q,r⟩ := exists_between (c.len_pos x j)
    refine ⟨min d e,lt_min p q,fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl|hm
    · exact lt_of_le_of_lt (min_le_right ..) r
    · exact lt_of_le_of_lt (min_le_left ..) (n k hm)

variable [DecidableEq c.Panel]

theorem Ramp.Stars.show {x : Ramp c I} {u : UFrame I} {b}
    (h : x.Stars u b) (k : x.All fun t => ∃ z, Tendsto t u.f (𝓝 z)) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ i in u.f, c.ShowAxes (fun a : x.shape => x.colors i a) M := by
  obtain ⟨s,t,e⟩ := h
  have ha := s.hub_mem_face b
  obtain ⟨d,p,v⟩ := lower (k _ (e.sub ha))
  have q : (0 : ℝ) < s.δ := by exact_mod_cast s.pos
  refine ⟨(d * s.δ)⁻¹,inv_pos.mpr (mul_pos p q), ?_⟩
  filter_upwards [e.eq,v] with i eq l
  have hub : x.colors i (b,s.hub) = t i :=
    (eq _ ha).symm.trans (s.nameColor_hub _)
  apply c.lifts_axis _ (t i) _ s.pos ⟨⟨_, e.sub ha⟩,hub⟩ _ p
  · rw [← hub]
    exact l
  · intro j
    have hj := s.name_mem_face b (some j)
    exact ⟨⟨_,e.sub hj⟩,(eq _ hj).symm.trans (s.nameColor_name _ (some j))⟩

end OAI.NumberTheory.Langlands.LatticeModifications
