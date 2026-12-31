module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.VCharge.LyricSymbol
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LyricValue

/-! # Forecasting the special fiber coefficient -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.VCharge.Symbol

open AlgebraicGeometry.Langlands

open scoped Ultra
open Chart Shape
open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
  {Y : Deck O σ} {D : Setting R} {r : Reading D O}
  {F : FieldOver R.toGround} {C : Scene S F} {ct : Y.Activation r C} {P : Y.Spar}
  {K : CFF.FunctionField R.k} {T : Finset K.Places} {b : BG Y.special K T}
  {j : Y.Chart b} {U : Finset K.Places} {δ : ℝ}
  {I : Type} {Δ : UFrame I}
  {m : VCharge P} (q : Symbol m j) (s : j.Slide ct Δ U δ) (N : TwoStage F Δ)

lemma mapped_eq {k : Type} [CommRing k] {X : Space k} (M : QC X) {A B} {x : X A} {y : X B}
    {f g : A ⟶ B} {h : X.map f x = y} {h' : X.map g x = y} {v}
    (e : f = g) : M.map f h v = M.map g h' v := by subst g; rfl

def Predicts : Prop :=
  ∃ (g : s.Route) (e : m.line.Frame g.fore.pt)
    (x y : Y.special.space N.AW)
    (hx : Y.special.space.map (s.reg N) b.main.pt = x)
    (hy : Y.special.space.map N.vW g.fore.pt = y)
    (a : Y.special.gd.arr N.AW) (h : Y.special.gd.Edge a x y) (c : N.AW),
    a.actor = (g.seam N).lower le_top ∧ IsUnit c ∧
    m.special.sheaf.act h (m.sheaf.map _ hx q.main) =
      c • m.sheaf.map _ hy e.vec ∧
    lyricVal Δ F (N.generic c) = Δ.cls fun i => (s.x i).Γ.slope q.weights (Berk.pt (s.z i))

private theorem predict_off (hq : q.Good U) (o : Mist.Off Δ F K s.β U) :
    Predicts q s N := by
  have h : Mist.Off Δ F K s.β T := o.mono fun _ h hw => h (s.sub hw)
  obtain ⟨ht,hu⟩ := hq
  let f := CommAlgCat.ofHom h.v
  have ef : f ≫ N.vW = s.reg N := by ext x; exact h.coarsen N x
  obtain ⟨e,he⟩ := q.frame_main f rfl (by
    have eq (u) : h.v u = o.v (K.regReg ht u) :=
      F.vIn_injective _ ((h.vIn _).trans (o.vIn (K.regReg ht u)).symm)
    exact (congrArg IsUnit (eq _)).mpr (hu.map o.v))
  have hy := (Y.special.space.map_comp f N.vW b.main.pt).symm.trans
    (congrArg (Y.special.space.map · _) ef)
  refine ⟨.off h,e,_,_,rfl,hy,Y.special.gd.id.app _,⟨GD.src_id ..,GD.tgt_id ..⟩,1,
    (map_one (Actor.lower _)).symm,isUnit_one,?_,?_⟩
  · rw [one_smul,EQC.act_id]
    exact (congrArg (m.sheaf.map N.vW hy) he).trans
      ((m.sheaf.map_map ..).trans (mapped_eq _ ef)) |>.symm
  rw [map_one,lyricVal_one]
  refine Δ.cls_eq.mpr (o.mono fun i hi => ?_)
  rw [CFF.Frame.slope_pt, ite_eq_right (by exact hi)]

private theorem predict_focus (hq : q.Good U) (w : K.Places) (hw : w ∈ U)
    (o : Mist.Focus Δ F K s.β w) : Predicts q s N := by
  let f : K.Loc w ⟶ Δ.up F.ring := CommAlgCat.ofHom o.loc
  let u := o.full hw s.mistU
  let g := s.gen N u
  obtain ⟨e⟩ := QC.Line.Frame.nonempty m.line (b.song.loc w)
  let e₀ := e.map (K.locGen w) rfl
  let v := m.special.sheaf.act (b.song.edge w) q.vec
  let c := e₀.coeff v
  have nz : c ≠ 0 := CFF.Song.coeff_act_ne _ _ _ (q.vec_ne hq)
  have eq : f ≫ N.vW = K.locGen w ≫ g := by ext x; exact o.coarsen N u x
  have hx : Y.special.space.map (s.reg N) b.main.pt =
      Y.special.space.map g b.song.gen := by
    rw [← s.reg_gen N u, Y.special.space.map_comp]; rfl
  have hy : Y.special.space.map N.vW (Y.special.space.map f (b.song.loc w)) =
      Y.special.space.map g (Y.special.space.map (K.locGen w) (b.song.loc w)) := by
    rw [← Y.special.space.map_comp,eq,Y.special.space.map_comp]
  let e' := e.map f rfl
  refine ⟨.focus w hw o,e',_,_,hx,hy,_,(b.song.edge w).map g,g c,
    (Actor.lower_map (b.seam w) _ g).symm,nz.isUnit.map g.hom,?_,?_⟩
  · have src : m.sheaf.map g rfl q.vec = m.sheaf.map _ hx q.main :=
      (m.sheaf.map_map ..).trans (mapped_eq _ (s.reg_gen N u))
    have tgt : m.sheaf.map N.vW hy e'.vec = m.sheaf.map g rfl e₀.vec := by
      dsimp only [e',e₀]
      rw [QC.Line.Frame.vec_map, QC.Line.Frame.vec_map, QC.map_map, QC.map_map]
      exact mapped_eq _ eq
    rw [← src]
    refine (m.special.sheaf.map_act g (b.song.edge w) _ rfl rfl rfl q.vec).symm.trans ?_
    refine (congrArg (m.sheaf.map g rfl) (e₀.coeff_smul_vec v).symm).trans ?_
    exact (m.sheaf.map_smul' ..).trans (congrArg (g c • ·) tgt.symm)
  refine (lyricVal_focus N u o nz).trans (Δ.cls_eq.mpr (o.mono fun i hi => ?_))
  unfold Slide.β at hi
  rw [CFF.Frame.slope_pt,hi,ite_eq_left hw,weights,b.song.order_eq m.special w e]
  rfl

theorem predicts (hq : q.Good U) : Predicts q s N := by
  rcases Mist.cases (U := Δ) (F := F) (b := s.β) U.finite_toSet with o | ⟨w,hw,o⟩
  · exact q.predict_off s N hq o
  exact q.predict_focus s N hq w hw o

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.VCharge.Symbol
