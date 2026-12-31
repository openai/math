module

public import OAI.NumberTheory.Langlands.RankQuot
public import OAI.NumberTheory.Langlands.RankUL
import OAI.NumberTheory.Langlands.CutsPi
import OAI.NumberTheory.Langlands.CutsGap

/-!
# Existence of rank ultraproducts

For monotone uniformly bounded lengths the pointwise ultralimit defines a length on the
product. Now use existence of rank quotients there.
-/

public section

namespace OAI.NumberTheory.Langlands

universe u

open Filter Topology

variable {C : Ac.{u}} {I : Type} {U : UFrame I}

namespace RankUL

variable {S : I → PP C} {L : ∀ i, (S i).Length ℝ}

theorem Bdd.exists_ul_of_eventually [RankQuotients.{u}] (hb : Bdd U L)
    (hm : ∀ᶠ i in U.f, (L i).Mono) : ∃ T, Nonempty (RankUL U L T) := by
  let v {X} (p : (PP.pi S).pred X) := limUnder U.f fun i => L i (p i)
  have tv {X} (p : (PP.pi S).pred X) : Tendsto (fun i => L i (p i)) U.f (𝓝 (v p)) := by
    apply tendsto_nhds_limUnder
    obtain ⟨c, hc⟩ := hb X
    have k : IsCompact (Set.Icc 0 c) := isCompact_Icc
    obtain ⟨x, -, hx⟩ := isCompact_iff_ultrafilter_le_nhds.mp k
      (U.ultra.map (fun i => L i (p i))) (le_principal_iff.mpr (show
        (∀ᶠ i in U.f, L i (p i) ∈ Set.Icc 0 c) from (hm.and hc).mono fun i hi =>
          ⟨hi.1.nonneg _, (hi.1 le_top).trans hi.2⟩))
    exact ⟨x,hx⟩
  let l : (PP.pi S).Length ℝ :=
    { val := v
      bot := fun {_} => tendsto_nhds_unique (tv _) (by simp)
      add := fun f p => tendsto_nhds_unique (tv _) (by
        apply ((tv _).add (tv _)).congr
        intro i
        exact ((L i).add f (p i)).symm) }
  have ml : l.Mono := fun _ p q hp =>
    le_of_tendsto_of_tendsto (tv p) (tv q) (hm.mono fun i hi => hi (hp i))
  obtain ⟨T, Q⟩ := ml.exists_quot
  obtain ⟨Q⟩ := Q
  exact ⟨T, ⟨{
    cls := Q.app
    surj := Q.surj
    cls_top := Q.app_top
    cls_bot := Q.app_bot
    cls_sup := Q.app_sup
    cls_inf := Q.app_inf
    cls_map := Q.app_map
    cls_pre := Q.app_pre
    tendsto_len := fun p => by rw [Q.len_app]; exact tv p }⟩⟩

theorem Bdd.exists_ul [RankQuotients.{u}] (hb : Bdd U L)
    (hm : ∀ i, (L i).Mono) : ∃ T, Nonempty (RankUL U L T) :=
  hb.exists_ul_of_eventually (Eventually.of_forall hm)

end RankUL

theorem RankPP.Bdd.exists_ul [RankQuotients.{u}] {S : I → RankPP C ℝ} (hb : Bdd U S) :
    ∃ T, Nonempty (UL U S T) :=
  RankUL.Bdd.exists_ul hb fun i => (S i).mono

theorem RankUL.Bdd.const (U : UFrame I) {S : RawPP C} (L : S.Length ℝ) :
    Bdd U (fun _ => L) := fun _ => ⟨_, Eventually.of_forall fun _ => le_rfl⟩

theorem RankPP.Bdd.const (U : UFrame I) (S : RankPP C ℝ) :
    Bdd U (fun _ => S) := RankUL.Bdd.const U S.len

end OAI.NumberTheory.Langlands
