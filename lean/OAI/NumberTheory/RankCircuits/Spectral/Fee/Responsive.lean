module

public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Studio

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena.Loss

open NSA Growth Dynamo Tally

set_option synthInstance.maxSize 4096

variable {g G : Scale} {A : Arena G} {V : A.Obj}
  {S : Set V.Aut} {L M N : Loss V} {X Y : V.Pt}
  {w : Weights} {Z : Pin → V.Pt}

/-- A loss well-behaved at X: bounded, descending slope moderately bounded,
and even stable (both ways) upon small expansions. -/
structure Responsive (g : Scale) (S : Set V.Aut) (L : Loss V) (X : V.Pt) : Prop where
  mod : g.Mod (L X).val
  slope : ∃ c : G.R, 0 ≤ c ∧ g.Mod c.val ∧ ∀ Y, L X - L Y ≤ₐ[g.v] c * X.d Y
  rise : ∀ {Y}, Rise g S X Y → L Y =ₐ[g.v] L X

theorem Responsive.le (h : Responsive g S L X) (n : X.Near g Y) :
    L X ≤ₐ[g.v] L Y := by
  obtain ⟨_,_,_,b⟩ := h.slope
  rtrop [b Y]

theorem Responsive.eq (h : Responsive g S L X) (k : Responsive g S L Y)
    (n : X.Near g Y) : L X =ₐ[g.v] L Y :=
  (h.le n).antisymm (k.le n.symm)

theorem Responsive.transfer (h : Responsive g S L X) (n : X.Near g Y)
    (e : ∀ Y', Rise g S Y Y' → L Y' =ₐ[g.v] L X) :
    Responsive g S L Y := by
  have ey := e Y .refl
  refine ⟨by rtrop [h.mod],?_,fun r => (e _ r).trans ey.symm⟩
  obtain ⟨c,p,m,b⟩ := h.slope
  refine ⟨c,p,m,fun U => ?_⟩
  xrtrop [b U,n.d (.refl U)]

variable [A.BoxCompact]

theorem Exposed.slope (h : Exposed g S L M) (s : Studio g S Z) (w) :
    ∃ c, g.Mod c.val ∧ L.Slope (M.prox w Z) c := by
  obtain ⟨_,_,k⟩ := s.slope w M
  obtain ⟨_,p,q⟩ := h
  exact ⟨_, by rtrop, (q.slope s.commute k).div p.pos⟩

theorem Exposed.le_near (h : Exposed g S L M) (s : Studio g S Z)
    (n : (M.prox w Z).Near g Y) :
    L (M.prox w Z) ≤ₐ[g.v] L Y := by
  obtain ⟨_,_,k⟩ := h.slope s w
  rtrop [k.bound Y]

theorem Exposed.stick (h : Exposed g S L M) (s : Studio g S Z)
    (n : (M.prox w Z).Near g Y)
    (e : M Y ≤ₐ[g.v] M (M.prox w Z)) :
    L Y =ₐ[g.v] L (M.prox w Z) := by
  apply AlmostLE.antisymm _ (h.le_near s n)
  obtain ⟨a,p,q⟩ := h
  have k : Part S q.rest M :=
    ⟨q.mute_rest, _, q.small, q.rebuild.trans (add_comm _ _)⟩
  have t := k.exposed.le_near s n
  simp only [q.rest_apply, smul_apply, max_eq_left p.pos.le] at t
  xrtrop only [p,t,e]

theorem Exposed.responsive (h : Exposed g S L M) (s : Studio g S Z) (w) :
    Responsive g S L (M.prox w Z) where
  mod := h.mod (s.cost_mod w M)
  slope := by
    obtain ⟨_,m,k⟩ := h.slope s w
    exact ⟨_,k.nonneg,m,fun Y => by rtrop only [k.bound Y]⟩
  rise := by
    intro Y r
    obtain ⟨b,p,m,z⟩ := s.box
    have ty : M.Tight (2*b) Y :=
      r.tight (fun i hi => h.big.silent (fun j hj => s.commute j hj i hi))
        (M.tight_prox w z p)
    refine h.stick s (s.near r) ?_
    rtrop only [m,ty _ r.le,r.tiny]

end OAI.NumberTheory.RankCircuits.Arena.Loss
