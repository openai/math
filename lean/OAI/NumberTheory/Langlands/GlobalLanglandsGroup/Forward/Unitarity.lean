module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Preliminary
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Poles
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Exists
public import OAI.NumberTheory.Langlands.UnitaryDefs
public import OAI.NumberTheory.Langlands.UCusp.SatakeLaws
public import OAI.NumberTheory.Langlands.RS.RSFinitePoles

import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.PairPole
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.Param.Factors
import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.PlacesRational

/-! Use real-axis pole bound to force unitarity and irreducibility
(P6 ex:order). -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward

open _root_.Filter HasTime
open scoped ComplexConjugate

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  [Stabilizers K]
  {n : ℕ} {π : UCusp F n} {P : Param (ZF K ι)}

variable [HasFlath] [Satake.Law]

private lemma at_one (m : MatchesParam K ι π P) :
    ∃ z, 0 < time z ∧ (P.roots z).card = n ∧
      (P.roots z).map conj = (P.roots z).map (·⁻¹) := by
  obtain ⟨v,h,hπ⟩ := (m.and π.eventually_spherical).exists
  obtain ⟨z,hz⟩ := nonempty_frobs K ι v
  have ht : time z = _ := hz.1
  refine ⟨z,?_⟩
  rw [ht, h z hz]
  exact ⟨Real.log_pos (by exact_mod_cast v.one_lt_q), π.satake_card hπ, hπ.laws.unitary⟩

lemma MatchesParam.dim (m : MatchesParam K ι π P) : P.dim = n := by
  obtain ⟨z, -, e, -⟩ := at_one m
  rwa [← P.card_roots z]

private lemma unitary_of_rate_zero (m : MatchesParam K ι π P)
    {U : Param (ZF K ι)} (h : TopRate 0 P U) : P.Unitary := by
  obtain ⟨z,t,-,e⟩ := at_one m
  rw [P.unitary_iff z t.ne']
  intro a ha
  have : a⁻¹ ∈ (P.roots z).map conj := by rw [e]; exact Multiset.mem_map.mpr ⟨_,ha,rfl⟩
  obtain ⟨b,hb,hb'⟩ := Multiset.mem_map.mp this
  have hb'' : ‖a‖⁻¹ ≤ 1 := by
    rw [← norm_inv, ← hb', Complex.norm_conj]
    exact h.norm t.le b hb
  exact (h.norm t.le a ha).antisymm
    ((inv_le_one₀ (norm_pos_iff.mpr (Param.root_ne_zero ha))).mp hb'')

variable [RS.FiniteUpper F] [NeZero n]

private lemma boundary (poles : Poles K ι) (m : MatchesParam K ι π P)
    {U : Param (ZF K ι)} {d} (h : TopRate d P U) (hd : 0 ≤ d) :
    U.homDim U ≤ if d + d = 0 then 1 else 0 :=
  (h.pairPole poles h).bound π
    (m.mono fun _ e f hf ↦ by rw [e f hf]) (add_nonneg hd hd)

theorem MatchesParam.unitary (poles : Poles K ι) (m : MatchesParam K ι π P) :
    P.Unitary := by
  obtain ⟨d,U,h,hd,hu⟩ := exists_topRate P
  rcases hd.eq_or_lt with e|pos
  · exact unitary_of_rate_zero m (e.symm ▸ h)
  have b := boundary poles m h hd
  rw [ite_eq_right (add_pos pos pos).ne'] at b
  exact False.elim ((U.homDim_self_pos_iff.mpr (hu pos)).not_ge b)

theorem MatchesParam.simple (poles : Poles K ι) (m : MatchesParam K ι π P) :
    P.Simple := by
  have b := boundary poles m (topRate_of_unitary (m.unitary poles)) le_rfl
  rw [ite_eq_left (zero_add _)] at b
  have hp : P ≠ 0 := P.dim_pos_iff.mp (by rw [m.dim]; exact NeZero.pos _)
  exact P.simple_iff_homDim.mpr (b.antisymm (P.homDim_self_pos_iff.mpr hp))

theorem Preliminary.hasMatches (poles : Poles K ι) (h : Preliminary K ι) : HasMatches K ι := by
  intro k hk π
  obtain ⟨P,m⟩ := h π
  obtain ⟨x,rfl⟩ := P.unitary_iff_exists.mp (m.unitary poles)
  refine ⟨x, ?_, by simpa using m.simple poles, by simpa using m.dim⟩
  simpa [MatchesParam, MatchesX] using m

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward
