module
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Pennon
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BaseAir
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Costume

/-!
# Vertical divisors follow the offset action
Application of motion to the deployed models. We already have
compatibility of vertical lines with the sway (via Linkage). Take
advantage of the margin in the allowed precision to ensure that
this gives **the ordinary linearization** on the special fiber.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory Shape Crewed

namespace Crewed.Costume
variable {G : Ground} {X : Job G} {a : Link X} {L : VLine X.param}
    (c : Costume a L)

lemma natural {A B} {z : a.space A} {b : a.space B} {x y x' y'}
    (e : a.src.app z = x) (e' : a.dst.app z = y)
    (f : a.src.app b = x') (f' : a.dst.app b = y')
    (φ : A ⟶ B) (w : a.space.map φ z = b) (wx wy) (u) :
    L.line.val.sheaf.map φ wy (c.act z e e' u) =
      c.act b f f' (L.line.val.sheaf.map φ wx u) := by
  subst x y x' y'
  exact (c.iso.hom.naturality φ w u).symm

lemma act_frame {A} {x y : X.space A} {z : a.space A}
    (e : a.src.app z = x) (e' : a.dst.app z = y) (hx hy) :
    c.act z e e' (L.frame x hx).vec = (L.frame y hy).vec := by
  subst x y
  exact c.frame z hx hy

lemma act_bij {A} {x y : X.space A} {z : a.space A}
    (e : a.src.app z = x) (e' : a.dst.app z = y) :
    Function.Bijective (c.act z e e') := by
  subst x y
  exact ⟨Function.LeftInverse.injective (QC.inv_hom_app c.iso z),
    Function.RightInverse.surjective (QC.hom_inv_app c.iso z)⟩

end Crewed.Costume

namespace Model.Slack
variable {R : Roster} {S : Shape R} {O : Layer S} {T : Trait S} {N : Precision S}
    {M : Model O T} {m : ℕ} (s : M.Slack N m)

abbrev vaneLink := (vane T N M.jobLift m).link s.drift

abbrev slip (L : VLine M.param) : VLine M.jobLift.job.param :=
  L.pull (GD.fromDiscrete M.gd (𝟙 _)) (fun _ _ h => h)

variable {L : VLine M.param} (c : Costume s.vaneLink (slip L))
    (cr : M.Crisp) (g : M.param.Good)

include cr g in
lemma quiet_act {A} {a : M.gd.arr A} {x y} (e : M.gd.Edge a x y) (h) :
    c.act ((M.quiet N m).app a) e.src h = L.line.sheaf.act e := by
  let type := (L.line.val.pull M.gd.src).sheaf ⟶ (L.line.val.pull M.gd.tgt).sheaf
  let q := M.quiet N m
  have t {B} (b : M.gd.arr B) : s.vaneLink.dst.app (q.app b) = M.gd.tgt.app b :=
    congrArg (·.app b) (cr.quiet_drift s)
  let f : type := QC.Hom.mk' (fun b => c.act (q.app b) rfl (t b)) (by
    rintro _ _ b _ φ rfl u
    exact (c.natural _ _ _ _ φ (q.naturality φ b).symm
      (M.gd.src.naturality φ b).symm (M.gd.tgt.naturality φ b).symm u).symm)
  let f' : type := QC.Hom.mk' (fun b => L.line.sheaf.act (a := b) ⟨rfl,rfl⟩)
    (fun φ h v => (L.line.sheaf.map_act φ _ _ _ _ h v).symm)
  obtain ⟨rfl,rfl⟩ := e
  suffices f = f' from congrArg (·.appL a) this
  apply hom_ext_dense _ g.reduced_arr g.dense_arr
  intro B b hx u
  have e : M.gd.Edge b _ _ := ⟨rfl,rfl⟩
  change IsUnit (M.param.val (M.gd.src.app b)) at hx
  have hy : IsUnit (M.param.val (M.gd.tgt.app b)) := by rwa [← M.param.inv e]
  change c.act _ _ (t b) u = L.line.sheaf.act e u
  rw [← (L.frame _ hx).coeff_smul_vec u,map_smul,L.act e hx hy]
  refine (map_smul _ _ _).trans ?_
  exact congrArg (_ • ·) (c.act_frame _ (t b) hx hy)

def tail {A} {x y : M.space A} {e a} (h : s.toFlex.Edge e a x y) : s.vaneLink.space A :=
  ⟨(x,attenuate (R.margin m (M.flexBase.app x)) e),a,
    show a.Fits (T.nudge N m (M.flexBase.app x) _) by erw [T.nudge_margin]; exact h.fits⟩

def wear : Pennon s.toFlex L where
  act h := c.act (s.tail h) rfl h.ends
  bij h := c.act_bij ..
  natural h f u := c.natural _ _ _ _ f (by
    refine Reframe.Arrow.ext (Prod.ext rfl ?_) rfl
    change S.inputs.map f (attenuate _ _) = attenuate _ _
    erw [map_attenuate,Ground.map_margin,M.flexBase.naturality]) rfl rfl u
  frame h hx hy := c.act_frame (z := s.tail h) _ h.ends hx hy
  special {A x y e a} h hx := by
    let b : M.gd.arr A := ⟨x,a,h.fits_sp hx⟩
    have w : s.tail h = (M.quiet N m).app b := by
      refine Reframe.Arrow.ext (Prod.ext rfl ?_) rfl
      change attenuate (R.margin m (M.flexBase.app x)) e = 0
      rw [hx,Ground.margin_zero,zero_attenuate]
    exact (c.act_congr w).trans (s.quiet_act c cr g (h.special hx)
      (show s.vaneLink.dst.app ((M.quiet N m).app b) = y by rw [← w]; exact h.ends))

lemma pennon [LandAPI S] [AirAPI S]
    [ChartDimAPI R.k] [LinkAPI R.toGround]
    (h : M.Nice) (L : VLine M.param) :
    Nonempty (Pennon s.toFlex L) := by
  have j : s.vaneLink.Joint := climate_joint h.climate (h.test s)
  obtain ⟨c⟩ := costume h.climate.toClean j (slip L)
  exact ⟨s.wear c h.toValid.crisp (climate_good h.climate)⟩

end Model.Slack
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
