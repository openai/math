module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Tile

/-! # Shooting through an admitted viewer -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

-- Frame composites
set_option backward.isDefEq.lazyProjDelta false

variable {ι κ σ : Type} {L : Lab ι} {K : Lab κ} [Fintype σ] {d : σ → ℕ}
variable {M : Metal} {A : Scene L} {μ : Seal.Mode}
variable {w : A.seed.Obj}
variable {s : Stencil σ ι} {s' : Stencil σ κ} {p : Route ι κ}
variable {V : Venue K} {g : A.seed.Rep V.C.Obj}
variable {X : (A.sec μ).C.Obj} {f : X ⟶ (A.gen μ).obj w}
variable {Y : V.C.Obj} {b : Y ⟶ g.obj w}
variable {R : Roll A.seed (Line ℚ d) M.C.Obj}
variable {l : Light (A.sec μ).C M d}
variable [PricingAPI] [SealLaw] [PrismLaw]
private theorem shoot_pair
    (a : A.Ready) (m : M.Good)
    (sx : (A.sec μ).Staffed) (sy : V.Staffed)
    (c : s.Covers L) (u : ∀ z, s'.route z = p (s.route z))
    (ad : V.P.Admits L p)
    (pos : (M.portrait d).Positive R)
    {F r} (pt : A.Points μ V p g r F)
    (i : (A.gen μ).post F.h ≅ g)
    {r₁ : ℝ} (gl : Light.Shines l L s (A.sec μ).P.price r₁)
    (x : Light.Frame l R (A.gen μ))
    {k : Light V.C M d} {r₂ : ℝ} (gk : Light.Softly V k s' r₂)
    (y : Light.Frame k R g)
    (high : ∀ᶠ t in atTop, ∀ h : R.live w (bundle d t),
      Same ((l.eval t).map f ≫ (x.iso w _ h).hom)
        ((k.eval t).map b ≫ (y.iso w _ h).hom) ∧
      Green M ((l.eval t).map f ≫ (x.iso w _ h).hom)) :
    Same (F.h.map f ≫ i.hom.app w) b := by
  have ay := gk.shines_new sy.bench ad u
  obtain ⟨sq⟩ := a.lampSquare m i pos x y c gl
    (ay.comp (pt.at_new sx.bench sy.bench ad).shows)
  have hi : ∀ᶠ t in atTop, R.live w (bundle d t) := eventually_map.mp (pos.1 w)
  refine (vivid ay m c).same ?_ ?_
  · filter_upwards [hi,high] with t h e
    exact Green.transfer (y.iso w _ h) (e h).1.symm (e h).2
  · filter_upwards [hi,high] with t h e
    refine Same.cancel_iso (y.iso w _ h) ?_
    change Same ((Light.trace k (bundle d t)).map _ ≫ _) _
    rw [Functor.map_comp,Category.assoc,← sq.line_sq]
    erw [← Category.assoc]
    exact ((Same.of_iso _ _ (sq.line _) f).post _).trans (e h).1


omit [PricingAPI] [SealLaw] [PrismLaw] in
private theorem green_same {M : Metal} {X Y Z : M.C.Obj}
    {a : X ⟶ Z} {b : Y ⟶ Z}
    (h : Same a b) (g : Green M b) : Green M a :=
  Green.transfer (Iso.refl _) (by simpa using h) g

variable [ComparisonAPI] [PackLaw] {G : Graph} {j : A.seed.Map G}
  {v : G.Obj} {edge : G.edge v (j.obj w)}
  {P : Roll G (Line ℚ d) M.C.Obj}

theorem shoot
    (a : A.Ready) (m : M.Good)
    (sx : (A.sec μ).Staffed) (sy : V.Staffed)
    (c : s.Covers L) (u : ∀ z, s'.route z = p (s.route z))
    (ad : V.P.Admits L p)
    (pos : (M.portrait d).Positive R)
    {F r} (pt : A.Points μ V p g r F)
    (i : (A.gen μ).post F.h ≅ g)
    {r₁ : ℝ} (gl : Light.Shines l L s (A.sec μ).P.price r₁)
    (x : Light.Frame l R (A.gen μ))
    (y : LitBy (M := silver M) j (P.post (silverIn M).h) w edge V g s' b)
    (e : (P.pre j).Match R)
    (high : ∀ᶠ t in atTop, ∀ h : R.live w (bundle d t),
      P.live v (bundle d t) ∧
      Same ((l.eval t).map f ≫ (x.iso w _ h).hom)
        (P.stroke edge (bundle d t) ≫ (e.iso w _ h).hom) ∧
      Green M ((l.eval t).map f ≫ (x.iso w _ h).hom)) :
    Same (F.h.map f ≫ i.hom.app w) b := by
  obtain ⟨k,_,gk,y,iy⟩ := y
  have m' : (silver M).Good := Metal.pack_good (fun _ => m)
  have de := m.shows_pack (U := UFrame.omega)
  refine shoot_pair a m' sx sy c u ad (positive_post (N := silver M) pos de) pt i
    (gl.post (N := silver M) m de) (x.fpost _) gk
    (y.usingMatch (e.post (silverIn M).h)) ?_
  filter_upwards [high] with t hi
  intro h
  obtain ⟨pv,sa,ge⟩ := hi h
  let F' := silverIn M
  have se : Same
      (((l.post (N := silver M) F').eval t).map f ≫ ((x.fpost (N := silver M) F').iso w _ h).hom)
      (F'.h.map ((l.eval t).map f ≫ (x.iso w _ h).hom)) := by
    rw [Functor.map_comp]
    change Same (_ ≫ _ ≫ _) _
    erw [← Category.assoc]
    exact (Same.of_iso _ _ (l.tracePost (N := silver M) F' (bundle d t)) f).post _
  refine ⟨(se.trans (sa.map F'.h)).trans ?_,
    green_same se (ge.map (DMap.shows_one.mp de))⟩
  erw [Functor.map_comp]
  apply Same.symm
  change Same (_ ≫ _ ≫ _) _
  erw [← Category.assoc]
  exact (iy _ pv (e.live h)).post _

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
