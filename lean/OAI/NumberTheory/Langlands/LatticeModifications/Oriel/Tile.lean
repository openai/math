module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Dock
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Pane

/-!
# Horizontal tiling

A stencil covering the smaller lab can witness recovery on both sides,
comparing via the deferred (partial) views in a common frame. Across
an admitted route the viewing light shines for the fresh prices, so
it still detects at high evaluations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter


variable {ι κ σ : Type} {L : Lab ι} {K : Lab κ} [Fintype σ] {d : σ → ℕ}
variable {M : Metal} {H G : Graph} {j : H.Map G} {R : Roll G (Line ℚ d) M.C.Obj}
variable {w : H.Obj} {v : G.Obj} {edge : G.edge v (j.obj w)}
variable {A : Scene L} {μ : Seal.Mode}

def LitBy (j : H.Map G) (R : Roll G (Line ℚ d) M.C.Obj)
    (w : H.Obj) (e : G.edge v (j.obj w))
    (V : Venue K) (g : H.Rep V.C.Obj) (s : Stencil σ κ)
    {X : V.C.Obj} (f : X ⟶ g.obj w) : Prop :=
  ∃ (l : Light V.C M d) (r : ℝ), Light.Softly V l s r ∧
    ∃ x : Light.Frame l (R.pre j) g,
      ∀ t, R.live v t → ∀ u : R.live (j.obj w) t,
        Same ((Light.trace l t).map f ≫ (x.iso w t u).hom) (R.stroke e t)


section
variable {V : Venue K} {E : H.Map A.seed} {g : G.Rep V.C.Obj}
variable {p : Route ι κ} {S : A.seed.Rep V.C.Obj}
variable {Y : V.C.Obj} {b : Y ⟶ S.obj (E.obj w)}
variable {X : (A.sec μ).C.Obj} {f : X ⟶ (A.gen μ).obj (E.obj w)}

theorem Recover.litBy [PackLaw] {k : Light V.C M d}
    {s : Stencil σ ι} {t : Stencil σ κ} {r : ℝ}
    (a : Recover A μ V p S (E.obj w) b f) (st : (A.sec μ).Staffed)
    (h : Light.Softly V k t r) (lic : V.License L p) (u : ∀ z, t.route z = p (s.route z))
    {z} (wz : s.Soft L z) (m : M.Good) (drew : Light.Draws k R g)
    (i : S.pre E ≅ g.pre j) (e : Same (b ≫ i.hom.app w) (g.map edge)) :
    LitBy (M := silver M) j (R.post (silverIn M).h) w edge
      (A.sec μ) ((A.gen μ).pre E) s f := by
  obtain ⟨_,hl,x,xr⟩ := a.pane st h lic u wz m drew i e
  exact ⟨_,_,hl,x,xr⟩
end

theorem Same.cancel_iso {C : Type*} [Category* C] {X Y U V : C} {f : X ⟶ U}
    {g : Y ⟶ U} (i : U ≅ V) (h : Same (f ≫ i.hom) (g ≫ i.hom)) : Same f g :=
  h.cancel _

section Tile

variable {j : A.seed.Map G} {w : A.seed.Obj} {edge : G.edge v (j.obj w)}
variable {s : Stencil σ ι} {s' : Stencil σ κ} {p : Route ι κ}
variable {V : Venue K} {g : A.seed.Rep V.C.Obj}
variable {X : (A.sec μ).C.Obj} {f : X ⟶ (A.gen μ).obj w}


set_option backward.isDefEq.respectTransparency.types false in
theorem tile [PricingAPI] [SealLaw] [PrismLaw]
    {Y : V.C.Obj} {b : Y ⟶ g.obj w}
    (x : LitBy j R w edge (A.sec μ) (A.gen μ) s f)
    (y : LitBy j R w edge V g s' b)
    (a : A.Ready) (m : M.Good)
    (sx : (A.sec μ).Staffed) (sy : V.Staffed)
    (c : s.Covers L) (u : ∀ z, s'.route z = p (s.route z))
    (ad : V.P.Admits L p)
    (pos : (M.portrait d).Positive (R.pre j))
    (high : ∀ᶠ t in probeHigh d, R.live v t ∧ Green M (R.stroke edge t))
    {F r} (pt : A.Points μ V p g r F)
    (i : (A.gen μ).post F.h ≅ g) :
    Same (F.h.map f ≫ i.hom.app w) b := by
  obtain ⟨_,_,lx,X',xf⟩ := x
  obtain ⟨l,_,ly,Y',yb⟩ := y
  have ax := lx.shines sx.bench
  have ay := ly.shines_new sy.bench ad u
  obtain ⟨sq⟩ := a.lampSquare m i pos X' Y' c ax
    (ay.comp (pt.at_new sx.bench sy.bench ad).shows)
  have hi : ∀ᶠ t in probeHigh d, R.live (j.obj w) t := pos.1 w
  have hb0 : ∀ᶠ t in probeHigh d, Green M ((Light.trace l t).map b) :=
    (hi.and high).mono fun _ ⟨u',v',g⟩ => Green.transfer _ (yb _ v' u') g
  have hb : Bright l b := eventually_map.mp hb0
  refine (vivid ay m c).same hb ?_

  have hs : ∀ᶠ t in probeHigh d, Same ((Light.trace l t).map (F.h.map f ≫ i.hom.app w))
      ((Light.trace l t).map b) := (hi.and high).mono fun t ⟨u',v',_⟩ => by
    refine Same.cancel_iso (Y'.iso w t u') ?_
    rw [Functor.map_comp, Category.assoc, ←sq.line_sq]
    erw [←Category.assoc]
    exact ((Same.of_iso _ _ (sq.line t) f).post _).trans
      ((xf _ v' u').trans (yb _ v' u').symm)
  exact eventually_map.mp hs

end Tile
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
