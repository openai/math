module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Arch.SmithHeat
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.Ops
public import OAI.NumberTheory.Langlands.AG.SpaceScheme
public import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Étale charts for an arch
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Arch
open AG Space _root_.CategoryTheory Portico Crewed Shape

variable {R : Roster} {S S' : Shape R} {O : Layer S} {O' : Layer S'}
  {T : Trait S} {T' : Trait S'} {U : Space R.k}
  {M : Model O T} {src : U ⟶ M.space}
  (P : Arch M O' T' src)
  {J : Precision S} {J' : Precision S'}
section
variable {k : Type} [Field k] {X : Space k} {G : GD X} (t : Parameter G)

-- As Height.Ideal; here for lighter imports.
lemma zero_point {A} (x : X A) (p) :
    point x p ∈ t.sec.zeroSet ↔ t.val x ∈ p.asIdeal := by
  rw [← point_toResidue]
  refine (t.sec.zeroSet_field _).trans ?_
  change (t.val _ : residueAlg p) = 0 ↔ _
  rw [← t.map]
  exact show t.val x ∈ (primeMap (toResidue p) ⊥).asIdeal ↔ _ from
    by rw [primeMap_toResidue]

lemma unit_iff {A} (x : X A) :
    IsUnit (t.val x) ↔ ∀ p, point x p ∉ t.sec.zeroSet := by
  simp_rw [zero_point]
  exact ⟨fun hu p hp => p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem hp hu),
    fun h => by
      by_contra hn
      obtain ⟨I, hI, hx⟩ := exists_max_ideal_of_mem_nonunits hn
      exact h ⟨I, hI.isPrime⟩ hx⟩

lemma verdant_switch {t u : Parameter G} (eq : t = u)
    (h : VHeight t) (w : VHeight u) (v : w.Verdant)
    (c : ∀ A x hx hy, h A ⟨x, hx⟩ = w A ⟨x, hy⟩) :
    h.Verdant := by
  subst u; exact (show h = w by funext A x; exact c A x.val _ _) ▸ v
end

variable [ChartedAPI R.k]
include P in
lemma chart (h : Charted M.space) (q : M.space.Pt) (hq : q ∈ M.param.sec.zeroSet) :
    ∃ (Z : Space R.k) (c : Z ⟶ U),
      PQPChart (c ≫ src) ∧ q ∈ Set.range (ptMap (c ≫ src)) := by
  obtain ⟨W, f, hf, surj⟩ := h.atlas
  have := hf.domain.qcSepScheme
  obtain ⟨w, rfl⟩ := surj q
  obtain ⟨A, x, hi, p, rfl⟩ := IsScheme.exists_chart w
  rw [ptMap_point, zero_point] at hq
  obtain ⟨s, hs, u, hu⟩ := (P.cover _ p hq).exists_away
  refine ⟨_, ofPoint u, ?_⟩
  rw [ofPoint_comp, hu, ← f.naturality]
  refine ⟨?_, ?_⟩
  · rw [← ofPoint_comp]
    have ho : OpenImm _ := IsChart.away hi s
    exact ⟨hf.domain.openImm ho, ho.etale.comp hf.etale⟩
  · obtain ⟨r, hr⟩ := exists_primeMap_toAway hs
    rw [range_ptMap_ofPoint]
    exact ⟨r, by rw [← ptMap_point, point_map, hr]⟩

lemma Conducts.verdant {P : Arch M O' T' src}
    {w : VHeight (O'.param T')} {h : VHeight M.param}
    (c : P.Conducts w h) (hm : Charted M.space) (r : h.Regular) (v : w.Verdant) :
    h.Verdant := by
  refine ⟨r, fun q => ?_⟩
  have : ∃ (Z : Space R.k) (i : Z ⟶ M.space), Etale i ∧ q ∈ Set.range (ptMap i)
      ∧ (h.over i).Verdant := by
    by_cases hq : q ∈ M.param.sec.zeroSet
    · obtain ⟨Z, l, hl, hq⟩ := P.chart hm q hq
      have eq : M.param.over (l ≫ src) = (O'.param T').over (l ≫ P.tgt) := by
        unfold Parameter.over
        congr 1
        funext A x
        exact (P.baseVal _).symm
      exact ⟨_, _, hl.etale, hq, verdant_switch eq _ _ (v.over _) (fun A x => c A _)⟩
    · let i := (M.space.onSet M.param.sec.zeroSetᶜ).ι
      refine ⟨_, i, (openImm_onSet (M.param.sec.isClosed_zeroSet
        (QC.unit_isLine _).isBundle).isOpen_compl).etale,
        by unfold i; rwa [range_ptMap_onSet], ?_⟩
      have : h.over i = 0 := by
        funext A x
        exact r.unit (i.app x.val) _ ((unit_iff _ _).mpr x.val.2)
      rw [this]; exact VHeight.verdant_zero
  obtain ⟨_, i, e, ⟨p, rfl⟩, b⟩ := this
  obtain ⟨_, j, d, ⟨z, rfl⟩, a⟩ := b.loc p
  exact ⟨_, j ≫ i, d.comp e, ⟨z, ptMap_comp ..⟩, a⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Arch
