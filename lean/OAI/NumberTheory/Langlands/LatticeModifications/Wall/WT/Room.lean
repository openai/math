module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Customs
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Almanac.Sound
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Festival

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT

open AG Mint Lamp Ordnance Filter Setting Lab Plaques

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  {σ τ α β : Type} [Finite σ] [Finite τ]
  {d : Dial S σ} {D : Dial S τ}
  {a b : ℕ} {q r : Eon} {i : R.I} {j : ℕ}


lemma bright_years [CrownAPI S] (l : ℕ) :
    ∀ᶠ r : Years S a l in atTop, S.Bright r.val.l := by
  obtain ⟨m,b⟩ := S.eventually_bright.exists
  filter_upwards [Years.eventually_large m] with r g
  exact b.mono g.2.2

variable [ChowBM R.k] [Biv (Space R.k)] [ReelBase R]

section
variable [ChowCharge R.k] [R.Valid] [Subsingleton R.I] [HomeAPI R]
  [ReelWarm R] [MarketAPI.{1} R]

lemma year_tunes (a0 : A.WTReady) (d0 : d.Valid)
    {l} (le : A.floor ≤ l) (bl : S.Bright l) (q : Years S a l)
    (ξ : (q.2.1.node i Unit).E) :
    (homePost A d q.2.1 i Unit).Tunes (A.alcove d) j ξ ξ .equal := by
  obtain ⟨w,-,v⟩ := HomeAPI.city a0.body d0 i a le bl Unit
  have m := City.market (homeCity A d i a l Unit) (ReelWarm.shape i a bl Unit)
  exact v.equal (a := q) a0.portrait m rfl

lemma home_tunes
    (a0 : A.WTReady) (d0 : d.Valid)
    (h : q.Valid S a) (le : A.floor ≤ q.l) (bl : S.Bright q.l)
    (ξ : (h.node i Unit).E) :
    (homePost A d h i Unit).Tunes (A.alcove d) j ξ ξ .equal := by
  exact year_tunes a0 d0 le bl ⟨q,h,le_rfl⟩ ξ
end

variable [ReelLegend R] [ReelLegible R]
  [BMLaws (Space R.k)] [CycleAPI R.k] [GradeLaw (Space R.k)] [HomogeneousSeeds (Space R.k)]

lemma Negligible.legend {x : S.Scroll i a} {e} (v : Negligible j e x) (h : q.Valid S a) :
    EO.part j (h.legend i e x) = 0 := by
  rcases v with rfl | ⟨n,l,p⟩ | ⟨u,l⟩
  · rw [map_zero,map_zero]
  · exact (h.legend_degree i e p).part_zero (h.node i Unit).closed (by omega)
  · rw [h.legend_zero i l x, map_zero]

variable [ChowCharge R.k] [R.Valid] [CarryAPI R.toGround]
  [ReelWarm R] [MarketAPI.{1} R]

lemma charged_good [CrownAPI S] [Subsingleton R.I] [HomeAPI R] (a0 : A.WTReady) :
    (charged R).Good A where
  room d d0 i j e := {
    valid := fun _ _ => charge_valid a0 d0
    supply := fun x => charge_supply a0 d0 x
    mix := by
      rintro a x y z p n _ _ _ hx hy hz
      have comb := ((charge_imports a0 d0 d0 (takes_itself d) hx).and
        ((charge_imports a0 d0 d0 (takes_itself d) hy).and
          (charge_imports a0 d0 d0 (takes_itself d) hz)))
      obtain ⟨r,ix,iy,iz⟩ := comb.exists
      have h := r.2.1
      have u := n.legend h
      simp only [map_sub,map_add,map_smul,sub_eq_zero] at u
      exact (home_mixes a0 d0 r.2.2 p u).mixed
        (HomeAPI.post a0.body d0 h r.2.2 i Unit) a0.portrait ix iy iz
    translate := by
      rintro a b x g hg u v hu hv
      obtain ⟨r,bl,l,m⟩ := ((bright_years _).and
        ((charge_shift a0 d0 g hg hu).and
          (charge_imports a0 d0 d0 (takes_itself d) hv))).exists
      exact ⟨_,(home_tunes a0 d0 r.2.1 r.2.2 bl _).translate
        (HomeAPI.post a0.body d0 r.2.1 r.2.2 i Unit) a0.portrait l m⟩
  }
  dial d D d0 D0 f inc i j e _ x _ _ hu hv := by
    obtain ⟨r,bl,l,m⟩ := ((bright_years _).and
      ((charge_imports a0 d0 D0 inc hu).and
        (charge_imports a0 D0 D0 (takes_itself D) hv))).exists
    exact (home_tunes a0 D0 r.2.1 r.2.2 bl _).duets A
      (HomeAPI.post a0.body D0 r.2.1 r.2.2 i Unit) a0.portrait l m

lemma sound (crown : ∀ S : Shape R, CrownAPI S)
    (home : ∀ [Subsingleton R.I], HomeAPI R) :
    (charged R).Sound := by
  intro S A a0
  have := crown S
  have := a0.unary
  have := home
  exact charged_good a0

end WT
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
