module
public import OAI.NumberTheory.RankCircuits.NSA.Between
public import OAI.NumberTheory.EllipticRank.Oracle.Maximize

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

open Growth Oracle

variable {G H : Scale}

namespace Oracle

theorem Low.exists_gt (h : Low G) : ∃ H, G < H ∧ Low H := by
  obtain ⟨H,e⟩ := NoMaxOrder.exists_gt G
  by_cases p : Low H
  · exact ⟨H,e,p⟩
  have b : BelowHorizon precision := by trop [H.below]
  obtain ⟨K,u,v⟩ := exists_between (show G < Scale.of precision b by trop)
  exact ⟨K,u,by trop⟩

variable {S : Site} {m : Menu}

theorem Viable.refined (v : Viable S G m) (low : Low H) (e : G ≤ H) :
    Viable S H m where
  safe r hr :=
    ⟨fun _ => (v.safe r hr).guard (by trop),fun n => (n low).elim⟩
  upper r hr := (v.upper r hr).mono e
  has :=
    let ⟨r,hr,p⟩ := v.has
    ⟨r,hr,p.mono e⟩

theorem Viable.exists_offers (v : Viable S G m) :
    ∃ x : G.R, Offers S m x := by
  obtain ⟨p,h⟩ := select (iconst (fixed Unit) m) (fun _ => by simpa using v)
  have w : Winner G m (p m) := by simpa using h (std ())
  have e := Scale.res_approx w.mod
  exact ⟨_,v.safe,fun r hr => (w.beats r hr).trans e.le,_,w.mem,e⟩

theorem Offers.compare {x : G.R} {y : H.R} (e : G ≤ H)
    (u : Offers S m x) (v : Offers S m y) :
    y.val =ₐ[G.v] x.val := by
  obtain ⟨r,hr,r_eq⟩ := u.attain
  obtain ⟨s,hs,s_eq⟩ := v.attain
  trop [u.le s hs,v.le r hr]

end Oracle

/-- Refine a reward to a finer low scale. Use the same menus:
viability persists, reader evaluations are unchanged, and the new
reward reduces to the old at the original scale. -/
theorem Reward.refined {I : Obj} {f : I → G.R} (hf : Reward f) (low : Low H) (e : G ≤ H) :
    ∃ g : I → H.R, Reward g ∧ ∀ i, (g i).val =ₐ[G.v] (f i).val := by
  obtain ⟨S,m,o⟩ := hf
  choose g og using fun i => ((o i).viable.refined low e).exists_offers
  exact ⟨g,⟨S,m,og⟩,fun i => (o i).compare e (og i)⟩

end OAI.NumberTheory.RankCircuits.NSA
