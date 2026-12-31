module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Zoning
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Area
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Fertile.Roots

/-!
# Row selection via minted crops
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

open AG Space Wall Ordnance Filter

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]
  {c : (X : A.Rig) → X.farm.Crop} {d : ℕ}
  {θ : (X : A.Rig) → X.farm.Current d} {μ : (X : A.Rig) → X.O.Tax}
  (h : ∀ X, (c X).Minted d (θ X) (μ X))
include h

lemma is_district [AreaAPI R] (X : A.Rig) (I : Set (c X).ι) :
    IsClosed (district X (c X) I) ∧ X.farm.special.gd.Stable (district X (c X) I) := by
  classical
  obtain ⟨p,g⟩ := (h X).gather I.toFinset
  have e : district X (c X) I = p.set := Set.ext fun x => by
    rw [g]
    simp [district]
  rw [e]
  exact ⟨p.closed,p.stable⟩

lemma adjoins_eval [RowsAPI R.k] {X Y : A.Rig} (a : X.Arrow Y)
    (i s) (m : Adjoins a ((c X).row i) s) (v) :
    s.eval (a.transplant.fee v) = ((c X).row i).eval v := by
  let t : X.farm.param.Touch :=
    ⟨s.A, a.farmMap.map.app s.x, a.farmMap.away.ne s.A s.hx, by
      have u : a.farmMap.layer.e = 1 := a.unit
      rw [a.farmMap.param_eq,u,PNat.one_coe,pow_one]
      exact s.norm⟩
  have e : t.center = ((c X).row i).center := m
  obtain ⟨x,f,hx⟩ := (h X).top i
  have l := (h X).fertile
  have k := (l.root hx).eval_unique l.chart l.normal l.good.dense (e.trans f.symm) f.symm
  rw [← k]
  exact VDivR.eval_pull s.A s.hx a.farmMap.gdMap a.farmMap.away v

set_option backward.isDefEq.respectTransparency.types false in
theorem cordon [AreaAPI R] [RowsAPI R.k]
    (pure : ∀ X : A.Rig, X.farm.SpecialPure d)
    (clip : ∀ {X Y : A.Rig} (a : X.Arrow Y) (ls : List (EPicR X.farm.special.gd)),
      ls.length = d → ∀ p,
      (μ Y).cup.app Y.farm.special.gd Y.farm.special.map
        (ls.map (EPicR.pull a.transplant.map))
        (ECy.clip (ptMap a.transplant.sp ⁻¹' p) (Y.farm.deposit d (θ Y))) =
      (μ X).cup.app X.farm.special.gd X.farm.special.map ls
        (ECy.clip p (X.farm.deposit d (θ X)))) :
    Cordon A c where
  honest X := (h X).toHonest
  closed X I := (is_district h X I).1
  stable X I := (is_district h X I).2
  zone X v := by
    ext x
    constructor
    · rintro ⟨t,p,k⟩
      obtain ⟨i,g,l⟩ := (h X).dominant (pure X) t v
      exact ⟨i,p.trans_le l,g.trans k⟩
    · rintro ⟨i,p,k⟩
      exact ⟨_,p,k⟩
  eval := adjoins_eval h
  push {X Y} a i r nonneg := by
    classical
    let p := {x | ptMap X.farm.spIncl x = ((c X).row i).center}
    let J := Finset.univ.filter fun j => Adjoins a ((c X).row i) ((c Y).row j)
    have e : ∀ ls : List (EPicR X.farm.special.gd), ls.length = d →
        (c X).mass ls i = ∑ j ∈ J, (c Y).mass (ls.map (EPicR.pull a.transplant.map)) j := by
      intro ls hl
      rw [← Finset.sum_singleton ((c X).mass ls) i, (h X).cost ls hl _ p,
        (h Y).cost _ (by simpa) J (ptMap a.transplant.sp ⁻¹' p), clip _ _ hl]
      · intro j y f
        simp only [J,Finset.mem_filter,Finset.mem_univ,true_and,Adjoins,←f,
          Set.mem_preimage,p,Set.mem_ofPred_eq]
        rw [←ptMap_comp, ←a.farmMap.comm,ptMap_comp]
        rfl
      · intro j x f
        rw [Finset.mem_singleton]
        refine ⟨fun g => by subst j; exact f, fun hx => ?_⟩
        obtain ⟨z,ez,hz⟩ := (h X).top i
        exact ((h X).covers z hz).unique (ez.trans ((show _ = _ from hx).symm.trans f)) ez
    suffices (c X).load r i = ∑ j ∈ J, (c Y).load (EPicR.pull a.transplant.map r) j by
      rw [this]
      exact Finset.sum_nonneg fun j hj => nonneg j (Finset.mem_filter.mp hj).2
    simpa [Farm.Crop.load,(h X).dim,(h Y).dim] using e (List.replicate d r) (by simp)

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
