module

public import OAI.NumberTheory.Langlands.LatticeModifications.FrameGauge
public import OAI.NumberTheory.Langlands.LatticeModifications.GhostAction
public import OAI.NumberTheory.Langlands.LatticeModifications.JetSpace
public import OAI.NumberTheory.Langlands.AG.Gr.Perfection
public import OAI.NumberTheory.Langlands.AG.Equiv

/-! # Actions on the space of frames -/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG AG.Space _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {A B : CommAlgCat.{0} k} {l m : ℕ∞}

instance (p) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    (X : Space k) [Gr X] : Gr (X.onCore p) where
  group A := inferInstanceAs (Group (X (core p A)))
  base_mul _ _ _ := Gr.base_mul ..

lemma isHom_coreProj (X : Space k) [Gr X] :
    Gr.IsHom (X.coreProj p) :=
  ⟨fun _ _ ↦ Gr.base_mul ..⟩

local notation "H" l:max => Space.perfection p (jet p k n E l)

namespace oneFrame

variable (p k n l) in
abbrev Raw := (LatFr.onPerfect p k n l).raw

variable (p k n l) in
abbrev eta : Raw p k n l ⟶ oneFrame p k n l := (Raw p k n l).toSheafify

lemma zar_eta : ZarEquiv (eta p k n l) := (Raw p k n l).zarEquiv_toSheafify

variable (p k n l) in
def rawGhost (i : E) : Gr.Ac (ghostGauge.Raw p k n E) (Raw p k n l) where
  act g x := LatFr.gauge (g i) x
  one_act _ := LatFr.gauge_one _
  mul_act _ _ _ := LatFr.gauge_mul ..
  natural _ _ _ := LatFr.map_gauge ..

variable (p k n l) in
def ghostAc (i : E) : Gr.Ac (ghostGauge p k n E) (oneFrame p k n l) :=
  (rawGhost p k n l i).extend ghostGauge.zar_eta ghostGauge.isHom_eta zar_eta

lemma ghost_eta (i : E) (g : ghostGauge.Raw p k n E A) (x : Raw p k n l A) :
    (ghostAc p k n l i).act ((ghostGauge.eta p k n E).app g) ((eta p k n l).app x) =
      (eta p k n l).app (LatFr.gauge (g i) x) :=
  (rawGhost p k n l i).act_extend ..

lemma ghost_pt (i : E) [PerfectRing A p] (g : Gauge n E (Ghost p A)) (x : LatFr p n l A) :
    (ghostAc p k n l i).act (ghostGauge.pt g) x.pt = (x.gauge (g i)).pt :=
  (ghost_eta i _ _).trans (congrArg (eta p k n l).app (LatFr.map_gauge ..).symm)

lemma eta_eq (x : Raw p k n l A) :
    (eta p k n l).app x =
      (oneFrame p k n l).map (core.proj p A) (LatFr.pt (A := core p A) x) :=
  ((LatFr.onPerfect p k n l).proj_point x).symm

lemma proj_eta (x : Raw p k n l A) :
    (proj p k n l).app ((eta p k n l).app x) = (lat.eta p k n).app (LatFr.lat x) := by
  erw [eta_eq, Hom.naturality, proj_pt, lat.eta_eq]

lemma lower_eta (h : l ≤ m) (x : Raw p k n m A) :
    (lower p k n h).app ((eta p k n m).app x) = (eta p k n l).app (LatFr.lower h x) := by
  erw [eta_eq, Hom.naturality, lower_pt, eta_eq]

lemma ghost_proj (i : E) :
    (ghostAc p k n l i).Equivariant (lat.ghostAc p k n i) (proj p k n l) := by
  intro A g x
  refine LocEq.eq ((ZLocal.and (ghostGauge.zar_eta.surj g) (zar_eta.surj x)).mono ?_)
  rintro _ φ ⟨⟨g',hg⟩, ⟨x',hx⟩⟩
  erw [← Hom.naturality, Gr.Ac.natural, Gr.Ac.natural, ← Hom.naturality,
    ← hg, ← hx, ghost_eta, proj_eta, proj_eta, lat.ghost_eta]
  rfl

lemma ghost_lower (i : E) (h : l ≤ m) :
    (ghostAc p k n m i).Equivariant (ghostAc p k n l i) (lower p k n h) := by
  intro A g x
  refine LocEq.eq ((ZLocal.and (ghostGauge.zar_eta.surj g) (zar_eta.surj x)).mono ?_)
  rintro _ φ ⟨⟨g',hg⟩, ⟨x',hx⟩⟩
  erw [← Hom.naturality, Gr.Ac.natural, Gr.Ac.natural, ← Hom.naturality,
    ← hg, ← hx, ghost_eta, lower_eta, lower_eta, ghost_eta]
  rfl

variable (p k n l) in
def rawAc (i : E) : Gr.Ac ((H l).onCore p) (Raw p k n l) where
  act a x := LatFr.act ((perfection.proj p (jet p k n E l)).app a i) x
  one_act _ := LatFr.act_one _
  mul_act _ _ _ := LatFr.act_mul ..
  natural _ _ _ := LatFr.map_act ..

variable [PerfectLocal p ((jet p k n E l).perfection p)]

variable (p k n l) in
def ac (i : E) : Gr.Ac (H l) (oneFrame p k n l) :=
  (rawAc p k n l i).extend PerfectLocal.zarEquiv (isHom_coreProj _) zar_eta

lemma act_eta (i : E) (a : (H l).onCore p A) (x : Raw p k n l A) :
    (ac p k n l i).act (((H l).coreProj p).app a) ((eta p k n l).app x) =
      (eta p k n l).app ((rawAc p k n l i).act a x) :=
  (rawAc p k n l i).act_extend ..

set_option backward.isDefEq.respectTransparency.types false in
lemma act_pt (i : E) [PerfectRing A p] (a : (H l) A) (x : LatFr p n l A) :
    (ac p k n l i).act a x.pt =
      (x.act ((perfection.proj p _).app a i)).pt := by
  let φ := inv (core.proj p A)
  let a' : (H l).onCore p A := (H l).map φ a
  have e : ((H l).coreProj p).app a' = a := by
    rw [coreProj_app]
    unfold a' φ
    rw [← map_comp, IsIso.inv_hom_id, map_id]
  conv_lhs => rw [← e]
  refine (act_eta i a' _).trans (congrArg (eta p k n l).app ?_)
  exact (LatFr.map_act ..).symm

lemma invariant (i : E) : (ac p k n l i).Invariant (proj p k n l) := by
  intro A a x
  refine LocEq.eq ((ZLocal.and ((PerfectLocal.zarEquiv (p := p)).surj a)
    (zar_eta.surj x)).mono ?_)
  rintro _ φ ⟨⟨a',ha⟩, ⟨x',hx⟩⟩
  rw [← Hom.naturality, ← Hom.naturality, Gr.Ac.natural,
    ← ha, ← hx, act_eta, proj_eta, proj_eta]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma commute (i : E) (g : ghostGauge p k n E A) (a : (H l) A)
    (x : oneFrame p k n l A) :
    (ghostAc p k n l i).act g ((ac p k n l i).act a x) =
      (ac p k n l i).act a ((ghostAc p k n l i).act g x) := by
  refine LocEq.eq ((ZLocal.and (ghostGauge.zar_eta.surj g)
    (ZLocal.and ((PerfectLocal.zarEquiv (p := p)).surj a) (zar_eta.surj x))).mono ?_)
  rintro _ φ ⟨⟨g',hg⟩, ⟨a',ha⟩, ⟨x',hx⟩⟩
  simp only [Gr.Ac.natural, ← hg, ← ha, ← hx, act_eta, ghost_eta]
  rfl

lemma act_lower [PerfectLocal p (H m)] (i : E) (h : l ≤ m)
    (a : (H m) A) (x : oneFrame p k n m A) :
    (lower p k n h).app ((ac p k n m i).act a x) =
      (ac p k n l i).act (((jet.lower h).perfection p).app a) ((lower p k n h).app x) := by
  refine LocEq.eq ((ZLocal.and ((PerfectLocal.zarEquiv (p := p)).surj a)
    (zar_eta.surj x)).mono ?_)
  rintro _ φ ⟨⟨a',ha⟩, ⟨x',hx⟩⟩
  erw [← Hom.naturality, Gr.Ac.natural, Gr.Ac.natural, ← Hom.naturality, ← Hom.naturality,
    ← ha, ← hx, act_eta, lower_eta, lower_eta, coreProj_app, Hom.naturality,
    ← coreProj_app, act_eta]
  congr 1
  exact LatFr.lower_act _ _ _

end oneFrame

namespace frame

variable (p k n E l) in
def ghostAc : Gr.Ac (ghostGauge p k n E) (frame p k n E l) where
  act g x i := (oneFrame.ghostAc p k n l i).act g (x i)
  one_act _ := funext fun _ ↦ Gr.Ac.one_act ..
  mul_act _ _ _ := funext fun _ ↦ Gr.Ac.mul_act ..
  natural _ _ _ := funext fun _ ↦ Gr.Ac.natural ..

lemma ghost_pt [PerfectRing A p] (g : Gauge n E (Ghost p A)) (x : Frames p n E l A) :
    (ghostAc p k n E l).act (ghostGauge.pt g) x.pt = (x.gauge g).pt :=
  funext fun _ ↦ oneFrame.ghost_pt ..

lemma ghost_proj :
    (ghostAc p k n E l).Equivariant (latSpace.ghostAc p k n E) (proj p k n E l) :=
  fun _ _ _ ↦ funext fun _ ↦ oneFrame.ghost_proj _ _ _

lemma ghost_lower (h : l ≤ m) :
    (ghostAc p k n E m).Equivariant (ghostAc p k n E l) (lower p k n E h) :=
  fun _ _ _ ↦ funext fun _ ↦ oneFrame.ghost_lower _ h _ _

variable [PerfectLocal p ((jet p k n E l).perfection p)]

variable (p k n E l) in
def ac : Gr.Ac (H l) (frame p k n E l) where
  act g x i := (oneFrame.ac p k n l i).act g (x i)
  one_act _ := funext fun _ ↦ Gr.Ac.one_act ..
  mul_act _ _ _ := funext fun _ ↦ Gr.Ac.mul_act ..
  natural _ _ _ := funext fun _ ↦ Gr.Ac.natural ..

lemma act_pt [PerfectRing A p] (a : (H l) A) (x : Frames p n E l A) :
    (ac p k n E l).act a x.pt =
      (x.act ((perfection.proj p _).app a)).pt :=
  funext fun _ ↦ oneFrame.act_pt ..

lemma invariant : (ac p k n E l).Invariant (proj p k n E l) :=
  fun _ _ _ ↦ funext fun _ ↦ oneFrame.invariant _ _ _

lemma commute (g : ghostGauge p k n E A) (a : (H l) A) (x : frame p k n E l A) :
    (ghostAc p k n E l).act g ((ac p k n E l).act a x) =
      (ac p k n E l).act a ((ghostAc p k n E l).act g x) :=
  funext fun _ ↦ oneFrame.commute ..

lemma act_lower [PerfectLocal p (H m)] (h : l ≤ m)
    (a : (H m) A) (x : frame p k n E m A) :
    (lower p k n E h).app ((ac p k n E m).act a x) =
      (ac p k n E l).act (((jet.lower h).perfection p).app a) ((lower p k n E h).app x) :=
  funext fun _ ↦ oneFrame.act_lower ..

end frame
end OAI.NumberTheory.Langlands.LatticeModifications
