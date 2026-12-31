module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatGauge
public import OAI.NumberTheory.Langlands.LatticeModifications.LatTest
public import OAI.NumberTheory.Langlands.AG.Gr.ZarEquiv

/-! # Ghost gauge action -/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG AG.Space _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {A B : CommAlgCat.{0} k}

variable (p k n E) in
def ghostGauge.onPerfect : OnPerfect p k where
  obj A _ := Gauge n E (Ghost p A)
  map φ := Gauge.map (Ghost.map φ.hom.toRingHom)
  map_id {A} _ g := by
    change Gauge.map (Ghost.map (RingHom.id A)) g = g
    rw [Ghost.map_id]; rfl
  map_comp φ ψ g := by
    change Gauge.map (Ghost.map (ψ.hom.toRingHom.comp φ.hom.toRingHom)) g = _
    rw [Ghost.map_comp]; rfl

variable (p k n E) in
/-- The gauge group acting by changes of ghost basis. -/
def ghostGauge : Space k := (ghostGauge.onPerfect p k n E).space

namespace ghostGauge

variable (p k n E) in
abbrev Raw := (onPerfect p k n E).raw

variable (p k n E) in
abbrev eta : Raw p k n E ⟶ ghostGauge p k n E :=
  (Raw p k n E).toSheafify

instance : Gr (Raw p k n E) where
  group A := inferInstanceAs (Group (Gauge n E (Ghost p (core p A))))
  base_mul _ _ _ := map_mul (Gauge.map _) _ _

instance : Gr (ghostGauge p k n E) :=
  inferInstanceAs (Gr (Raw p k n E).sheafify)

instance : Zariski (ghostGauge p k n E) :=
  inferInstanceAs (Zariski (Raw p k n E).sheafify)

lemma zar_eta : ZarEquiv (eta p k n E) := (Raw p k n E).zarEquiv_toSheafify

lemma isHom_eta : Gr.IsHom (eta p k n E) := Gr.isHom_toSheafify

/-- Points defined by gauge matrices. -/
def pt [PerfectRing A p] : Gauge n E (Ghost p A) →* ghostGauge p k n E A :=
  (isHom_eta.hom A).comp (Gauge.map (Ghost.map (inv (core.proj p A)).hom.toRingHom))

lemma pt_map [PerfectRing A p] [PerfectRing B p] (φ : A ⟶ B) (g : Gauge n E (Ghost p A)) :
    pt (A := B) (Gauge.map (Ghost.map φ.hom.toRingHom) g) =
      (ghostGauge p k n E).map φ (pt (A := A) g) :=
  (onPerfect p k n E).point_map φ g

end ghostGauge

namespace lat

variable (p k n) in
def rawGhost (i : E) : Gr.Ac (ghostGauge.Raw p k n E) (Raw p k n) where
  act g x := Lat.gauge (g i) x
  one_act _ := Lat.gauge_one _
  mul_act _ _ _ := Lat.gauge_mul ..
  natural _ _ _ := Lat.map_gauge ..

variable (p k n) in
def ghostAc (i : E) : Gr.Ac (ghostGauge p k n E) (lat p k n) :=
  (rawGhost p k n i).extend ghostGauge.zar_eta ghostGauge.isHom_eta zar_eta

lemma ghost_eta (i : E) (g : ghostGauge.Raw p k n E A) (x : Raw p k n A) :
    (ghostAc p k n i).act ((ghostGauge.eta p k n E).app g) ((eta p k n).app x) =
      (eta p k n).app (Lat.gauge (g i) x) :=
  (rawGhost p k n i).act_extend ..

lemma ghost_pt (i : E) [PerfectRing A p] (g : Gauge n E (Ghost p A)) (x : Lat p n A) :
    (ghostAc p k n i).act (ghostGauge.pt g) x.pt =
      (x.gauge (g i)).pt :=
  (ghost_eta i _ _).trans (congrArg (eta p k n).app (Lat.map_gauge ..).symm)

lemma shrinkHom_ghost (i : E) (g : ghostGauge p k n E A) :
    ShrinkHom ((ghostAc p k n i).act g) := by
  constructor
  · intro x y h
    refine le_local ((ZLocal.and (ghostGauge.zar_eta.surj g) ((le_def ..).mp h)).mono ?_)
    rintro _ φ ⟨⟨u, hu⟩, ⟨x',y',hx,hy,h⟩⟩
    rw [Gr.Ac.natural, Gr.Ac.natural, ← hu, ← hx, ← hy, ghost_eta, ghost_eta]
    exact eta_le ((Lat.shrinkHom_gauge _).mono h)
  · intro j x
    refine LocEq.eq ((ZLocal.and (ghostGauge.zar_eta.surj g) (zar_eta.surj x)).mono ?_)
    rintro _ φ ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    erw [Gr.Ac.natural, (shrinkHom_map _).shrink, (shrinkHom_map _).shrink, Gr.Ac.natural,
      ← hu, ← hv, ← shrinkHom_eta.shrink, ghost_eta, ghost_eta, ← shrinkHom_eta.shrink]
    congr 1
    exact (Lat.shrinkHom_gauge (u i)).shrink j v

lemma down_eta {r} {x y : Raw p k n A} (h : Lat.Down r x y) :
    Down r ((eta p k n).app x) ((eta p k n).app y) := by
  rw [eta_eq, eta_eq]
  exact h.pt.map _

lemma Down.local_raw {r} {x y : lat p k n A} (h : Down r x y) :
    ZLocal A fun {B} φ ↦ ∃ x' y' : Raw p k n B,
      (eta p k n).app x' = (lat p k n).map φ x ∧
      (eta p k n).app y' = (lat p k n).map φ y ∧ Lat.Down r x' y' := by
  apply h.mono
  rintro B φ ⟨C, _, ψ, ⟨x',y'⟩, e, L, M, hm, hx, hy⟩
  cases hx; cases hy
  obtain ⟨u,v⟩ := Prod.mk.inj e
  change (lat p k n).map ψ L.pt = _ at u
  change (lat p k n).map ψ M.pt = _ at v
  erw [← u, ← v, ← core.lift_proj p ψ, map_comp, map_comp, ← Lat.pt_map,
    ← Lat.pt_map (core.lift p ψ), ← eta_eq, ← eta_eq]
  exact ⟨_,_,rfl,rfl,hm.map _⟩

lemma Down.ghost {r} {x y : lat p k n A} (h : Down r x y)
    (i : E) (g : ghostGauge p k n E A) :
    Down r ((ghostAc p k n i).act g x) ((ghostAc p k n i).act g y) := by
  refine down_local (((h.local_raw).and (ghostGauge.zar_eta.surj g)).mono ?_)
  rintro _ φ ⟨⟨x',y',hx,hy,h⟩,⟨u,hu⟩⟩
  rw [Gr.Ac.natural, Gr.Ac.natural, ← hu, ← hx, ← hy, ghost_eta, ghost_eta]
  exact down_eta (h.gauge _)

end lat

namespace latSpace

variable (p k n E) in
def ghostAc : Gr.Ac (ghostGauge p k n E) (latSpace p k n E) where
  act g x i := (lat.ghostAc p k n i).act g (x i)
  one_act _ := funext fun _ ↦ Gr.Ac.one_act ..
  mul_act _ _ _ := funext fun _ ↦ Gr.Ac.mul_act ..
  natural _ _ _ := funext fun _ ↦ Gr.Ac.natural ..

lemma ghost_pt [PerfectRing A p] (g : Gauge n E (Ghost p A)) (x : Lats p n E A) :
    (ghostAc p k n E).act (ghostGauge.pt g) x.pt = (x.gauge g).pt :=
  funext fun _ ↦ lat.ghost_pt ..

lemma shrinkHom_ghost (g : ghostGauge p k n E A) :
    ShrinkHom ((ghostAc p k n E).act g) :=
  ShrinkHom.pi (fun i ↦ lat.shrinkHom_ghost i g)

lemma Edge.ghost {s} {x y : latSpace p k n E A} (h : Edge s x y)
    (g : ghostGauge p k n E A) :
    Edge s ((ghostAc p k n E).act g x) ((ghostAc p k n E).act g y) :=
  h.map _ (fun _ i _ _ h ↦ lat.Down.ghost h i g)

end latSpace

namespace chain

variable {w : List (Step n E)}

variable (p k w) in
def ghostAc : Gr.Ac (ghostGauge p k n E) (chain p k w) where
  act g x := x.map _ (fun _ _ _ h ↦ latSpace.Edge.ghost h g)
  one_act _ := Path.ext fun _ ↦ (latSpace.ghostAc ..).one_act _
  mul_act _ _ _ := Path.ext fun _ ↦ (latSpace.ghostAc ..).mul_act ..
  natural _ _ _ := Path.ext fun _ ↦ (latSpace.ghostAc ..).natural ..

lemma ghost_pt [PerfectRing A p] (g : Gauge n E (Ghost p A)) (x : Chain p w A) :
    (ghostAc p k w).act (ghostGauge.pt g) x.pt = (x.gauge g).pt :=
  Path.ext fun _ ↦ latSpace.ghost_pt ..

variable (g : ghostGauge p k n E A) (x : chain p k w A)

@[simp] lemma ghost_v (i : ℕ) :
    ((ghostAc p k w).act g x).v i = (latSpace.ghostAc p k n E).act g (x.v i) := rfl

@[simp] lemma ghost_src :
    ((ghostAc p k w).act g x).src = (latSpace.ghostAc p k n E).act g x.src := rfl

@[simp] lemma ghost_tgt :
    ((ghostAc p k w).act g x).tgt = (latSpace.ghostAc p k n E).act g x.tgt := rfl

end chain
end OAI.NumberTheory.Langlands.LatticeModifications
