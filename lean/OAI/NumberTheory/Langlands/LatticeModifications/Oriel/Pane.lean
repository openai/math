module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Look

import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Leg

/-!
# A partial view

The reading in `Look` requires a shining view covering the bare lab.
When moving horizontal scenes (tile), the smaller-lab stencil may not
cover the destination lab. Instead, bring the vertical *destination*
ticket down and read directly on its image. This gives a soft light and
a frame reading at the record—even for a partial view of the seeds.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter


-- Light/trace/pre composites.
set_option backward.isDefEq.lazyProjDelta false

variable {σ : Type} {d : σ → ℕ}

section
variable {C D : DGCat.{0}} {F : C ⟶ D} {M : Metal} {k : Light D M d}
variable {H G : Graph} {j : H.Map G} {z : H.Rep C.Obj} {g : G.Rep D.Obj}
variable {R : Roll G (Line ℚ d) M.C.Obj}
variable {w : H.Obj} {v : G.Obj} {edge : G.edge v (j.obj w)}
variable {X : C.Obj} {f : X ⟶ z.obj w}

private theorem pull (i : z.post F.h ≅ g.pre j) (y : Light.Frame k R g)
    (h : Same (F.h.map f ≫ i.hom.app w) (g.map edge)) :
    ∃ x : Light.Frame (F ≫ k) (R.pre j) z,
      ∀ t, R.live v t → ∀ hw : R.live (j.obj w) t,
        Same ((Light.trace (F ≫ k) t).map f ≫ (x.iso w t hw).hom)
          (R.stroke edge t) := by
  let x : Light.Frame (F ≫ k) (R.pre j) z :=
    (y.fpre j).ofIso (z.postIso (Functor.isoWhiskerRight (F.hComp k) (M.portrait d).view) ≪≫
      Graph.Rep.isoPost i (k.h ⋙ (M.portrait d).view))
  refine ⟨x, fun t hv hw => ?_⟩

  let e : Light.trace (F ≫ k) t ≅ F.h ⋙ Light.trace k t :=
    Functor.isoWhiskerRight (F.hComp k) (M.atLine t)
  refine Same.trans ?_ (((h.map (Light.trace k t)).post (y.iso _ t hw).hom).trans
    ⟨_, y.naturality edge t hv hw⟩)
  rw [Functor.map_comp]
  change Same (_ ≫ (e.hom.app _ ≫ _) ≫ _) _
  rw [← Category.assoc, ← Category.assoc, e.hom.naturality,Category.assoc (e.hom.app _),
    Category.assoc (e.hom.app _)]
  exact ⟨e.app X, rfl⟩

end

variable {ι κ : Type} {L : Lab ι} {K : Lab κ} {V : Venue K} {p : Route ι κ}
variable {M : Metal} {s : Stencil σ ι} {t : Stencil σ κ} {r : ℝ}
variable [Fintype σ] [PackLaw]

abbrev silver (M : Metal) := Metal.pack UFrame.omega (fun _ => M)
abbrev silverIn (M : Metal) := (Metal.bup UFrame.omega (fun _ => M)).diagonal


variable {G : Graph} {R : Roll G (Line ℚ d) M.C.Obj} {g : G.Rep V.C.Obj}

/-- Draw through deferral with just one soft position. -/
theorem draws_shift {k : Light V.C M d}
    (h : Light.Softly V k t r) (lic : V.License L p) (u : ∀ z, t.route z = p (s.route z))
    {z} (w : s.Soft L z) (m : M.Good) (a : Light.Draws k R g) :
    Light.Draws (Light.defer L V p k) (R.post (silverIn M).h) (g.post (V.delay L p).h) := by
  refine Light.draws_after ?_
  have e : V.delay L p ≫ Light.defer L V p k =
      Light.post (N := silver M) k (silverIn M) := by
    refine Light.Spin.diagonal (C := V.C) (K := (V.deferCat L p).bup) (j := k)
      (J := Light.defer L V p k) ?_ (V.exec_delay L p)
    exact (h.marquee lic u m w).spin lic.stock.inPrint
  rw [e]
  exact Light.draws_post a _


variable {A : Scene L} {μ : Seal.Mode} {S : A.seed.Rep V.C.Obj}
variable {H : Graph} {E : H.Map A.seed} {j : H.Map G} {w : H.Obj} {v : G.Obj}
variable {edge : G.edge v (j.obj w)}
variable {Y : V.C.Obj} {b : Y ⟶ S.obj (E.obj w)}
variable {X : (A.sec μ).C.Obj} {f : X ⟶ (A.gen μ).obj (E.obj w)}

/-- Reading a recovered arrow even on a subgraph of seeds; the resulting
light is soft, with explicit reading in a frame on this subgraph. -/
theorem Recover.pane {k : Light V.C M d}
    (a : Recover A μ V p S (E.obj w) b f) (st : (A.sec μ).Staffed)
    (h : Light.Softly V k t r) (lic : V.License L p) (u : ∀ z, t.route z = p (s.route z))
    {z} (wz : s.Soft L z) (m : M.Good) (drew : Light.Draws k R g)
    (i : S.pre E ≅ g.pre j) (e : Same (b ≫ i.hom.app w) (g.map edge)) :
    ∃ l : Light (A.sec μ).C (silver M) d, Light.Softly (A.sec μ) l s r ∧
      ∃ x : Light.Frame l ((R.pre j).post (silverIn M).h) ((A.gen μ).pre E),
        ∀ t, R.live v t → ∀ hw : R.live (j.obj w) t,
          Same ((Light.trace l t).map f ≫ (x.iso w t hw).hom)
            ((silverIn M).h.map (R.stroke edge t)) := by
  obtain ⟨F,atF,I,c,hc⟩ := a

  have leg := Venue.Leg.of_shows st lic.staffed atF.shows
  refine ⟨F ≫ Light.defer L V p k, ?_, ?_⟩
  · intro v hv
    rw [← one_mul r]
    exact (h.defer lic u m hv).comp (leg hv.closed)
  · let G' := g.post (V.delay L p).h
    let I' : ((A.gen μ).pre E).post F.h ≅ G'.pre j :=
      Graph.Rep.isoPre I E ≪≫ Graph.Rep.isoPost i (V.delay L p).h
    refine pull (w := w) (edge := edge) (f := f) I' (draws_shift h lic u wz m drew).some ?_
    refine Same.trans ⟨c,?_⟩ (e.map _)
    change F.h.map f ≫ I.hom.app (E.obj w) ≫ (V.delay L p).h.map (i.hom.app w) = _
    rw [← Category.assoc,hc, Category.assoc, Functor.map_comp]

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
