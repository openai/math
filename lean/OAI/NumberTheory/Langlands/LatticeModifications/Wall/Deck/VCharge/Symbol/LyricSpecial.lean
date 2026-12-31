module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.VCharge.Symbol.LyricPredict

/-! # Specialization of the seam coefficient -/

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

private lemma map_carry {A B} (w : P.space A) (f : A ⟶ B)
    {x y : Y.special.space B}
    (hx : Y.space.map f (P.src.app w) = Y.spIncl.app x)
    (hy : Y.space.map f (P.tgt.app w) = Y.spIncl.app y)
    {a} (h : Y.special.gd.Edge a x y)
    (ha : a.actor = Actor.map f (P.actor w)) (v) :
    m.iso.hom.app y (m.totalSheaf.map _ hy (m.carry.hom.app w v)) =
      m.special.sheaf.act h (m.iso.hom.app x (m.totalSheaf.map _ hx v)) := by
  have xs := (P.src.naturality ..).trans hx
  have ys := (P.tgt.naturality ..).trans hy
  let w' : pb P.src Y.spIncl B := ⟨(_,x),xs⟩
  have ar : a = P.arr.app w' := by
    refine Reframe.Arrow.ext ?_ ?_
    · exact h.1.trans (congrArg (fun g => g.app w') P.arr_src).symm
    · exact ha.trans ((P.special w').trans (P.natural ..)).symm
  subst a
  have eq := m.agree (P.space.map f w) x y xs ys h
    (m.totalSheaf.map f (P.src.naturality ..).symm v)
  have nat : m.carry.hom.app (P.space.map f w)
      (m.totalSheaf.map f (P.src.naturality ..).symm v) =
      m.totalSheaf.map f (P.tgt.naturality ..).symm (m.carry.hom.app w v) :=
    m.carry.hom.naturality f rfl v
  erw [nat,m.totalSheaf.map_map,m.totalSheaf.map_map] at eq
  exact (congrArg (m.iso.hom.app y) (mapped_eq m.totalSheaf (Category.comp_id f).symm)).trans
    (eq.trans (congrArg (m.special.sheaf.act h)
      (congrArg (m.iso.hom.app x) (mapped_eq m.totalSheaf (Category.comp_id f)))))

private lemma tgt_ratio {p : Y.space (Δ.up F.ring)} (e : m.totalLine.Frame p)
    {y₀} (e₀ : m.line.Frame (A := Δ.up F.ring) y₀)
    (sp : Y.space.map N.vO p = Y.spIncl.app (Y.special.space.map N.vO y₀))
    {y} (hy : Y.special.space.map (N.vW ≫ N.wκ) y₀ = y)
    (sp' : Y.space.map (N.vW ≫ N.wκ) p = Y.spIncl.app y) :
    ∃ d : N.AO, IsUnit d ∧
      m.iso.hom.app y (m.totalSheaf.map _ sp' e.vec) =
        N.oκ d • m.sheaf.map _ hy e₀.vec := by
  let z := Y.special.space.map N.vO y₀
  let f := e₀.map N.vO rfl
  let v := m.iso.hom.app z (m.totalSheaf.map _ sp e.vec)
  have h : Y.special.space.map N.oκ z = y :=
    (Y.special.space.map_comp ..).symm.trans
      ((congrArg (Y.special.space.map · y₀) N.oκ_square).trans hy)
  refine ⟨f.coeff v, (QC.Line.isFrame_iff_coeff f).mp
    (m.iso_frame _ (e.isFrame.map _ _)), ?_⟩
  have lhs : m.sheaf.map _ h v = _ := m.iso.hom.naturality N.oκ h _ |>.symm
  have e₁ : m.sheaf.map _ h f.vec = m.sheaf.map _ hy e₀.vec := by
    rw [show f.vec = _ from QC.Line.Frame.vec_map ..,QC.map_map]
    exact mapped_eq _ N.oκ_square
  rw [← e₁,← QC.map_smul',QC.Line.Frame.coeff_smul_vec,lhs]
  congr 1
  exact ((m.totalSheaf.map_map N.vO N.oκ sp
    ((Y.spIncl.naturality ..).symm.trans (congrArg Y.spIncl.app h)) e.vec).trans
      (mapped_eq _ N.oκ_square)).symm

theorem carried (hq : q.Good U) {p : Y.space (Δ.up F.ring)}
    (ok : ∀ g, s.Arrives N g P p) (e : m.totalLine.Frame p) :
    ∃ (w : P.space N.AW)
      (hx : Y.space.map (s.coord N) j.render = P.src.app w)
      (hy : Y.space.map N.vW p = P.tgt.app w)
      (c : N.AW),
      c ≠ 0 ∧
      m.carry.hom.app w (m.totalSheaf.map _ hx q.v) =
        c • m.totalSheaf.map _ hy e.vec ∧
      lyricVal Δ F (N.generic c) = Δ.cls fun i => (s.x i).Γ.slope q.weights (Berk.pt (s.z i)) := by
  obtain ⟨g,e₀,x,y,hx,hy,a,h,c,sa,uc,pred,val⟩ := q.predicts s N hq
  obtain ⟨_,⟨w,xw,yw,rfl⟩,act⟩ := (ok g).connects
  have h₀ : Y.space.map (s.coord N) j.render = P.src.app w := xw.symm
  have yt := yw.symm
  let v₁ := m.totalSheaf.map _ h₀ q.v
  let v₂ : m.totalSheaf.obj (P.tgt.app w) := m.carry.hom.app w v₁
  let c' := (e.map N.vW yt).coeff v₂
  have v₂e : v₂ = c' • m.totalSheaf.map _ yt e.vec := by
    simpa only [QC.Line.Frame.vec_map] using ((e.map _ yt).coeff_smul_vec v₂).symm

  let x' := Y.special.space.map N.wκ x
  let y' := Y.special.space.map N.wκ y
  have base : Y.special.space.map (s.reg N ≫ N.wκ) b.main.pt = x' := by
    rw [Space.map_comp,hx]
  have hs : Y.space.map N.wκ (P.src.app w) = Y.spIncl.app x' := by
    rw [xw,s.mer_spec]
    exact congrArg _ base
  have base' : Y.special.space.map (N.vW ≫ N.wκ) g.fore.pt = y' := by
    rw [Space.map_comp,hy]
  have sp : Y.space.map (N.vW ≫ N.wκ) p = Y.spIncl.app y' := by
    rw [← N.oκ_square,Space.map_comp,(ok g).special, ← Y.spIncl.naturality]
    change Y.spIncl.app (Y.special.space.map _ (Y.special.space.map _ g.fore.pt)) = _
    rw [← Space.map_comp,N.oκ_square,base']
  have ht : Y.space.map N.wκ (P.tgt.app w) = Y.spIncl.app y' := by
    rw [yw, ← Space.map_comp,sp]
  obtain ⟨d,ud,ratio⟩ := tgt_ratio N e e₀ (ok g).special base' sp

  have src : m.sheaf.map N.wκ rfl (m.sheaf.map _ hx q.main) =
      m.iso.hom.app x' (m.totalSheaf.map _ hs v₁) := by
    dsimp only [v₁]
    rw [m.sheaf.map_map, q.map_main, m.totalSheaf.map_map]
    exact congrArg (m.iso.hom.app x') (mapped_eq m.totalSheaf (s.spec_coord N).symm)
  let f := e₀.map _ base'
  have compat :
      m.sheaf.map N.wκ rfl (m.special.sheaf.act h (m.sheaf.map _ hx q.main)) =
        m.iso.hom.app y' (m.totalSheaf.map _ ht v₂) := by
    have step := m.special.sheaf.map_act N.wκ h (h.map N.wκ) rfl rfl rfl
    refine (step _).trans ((congrArg (m.special.sheaf.act _) src).trans
      (map_carry w N.wκ hs ht _ ?_ _).symm)
    change Actor.map N.wκ a.actor = _
    rw [sa, ← Actor.lower_map, act]
  rw [pred, QC.map_smul', QC.map_map, v₂e, QC.map_smul', QC.map_map] at compat
  have scalar : N.wκ c • (m.sheaf.map _ base' e₀.vec) =
      N.wκ c' • (N.oκ d • m.sheaf.map _ base' e₀.vec) :=
    compat.trans ((m.iso.hom.app_smul ..).trans (congrArg (N.wκ c' • ·) ratio))
  rw [← QC.Line.Frame.vec_map, ← mul_smul] at scalar
  have exc := congrArg f.coeff scalar
  rw [QC.Line.Frame.coeff_smul, QC.Line.Frame.coeff_smul,f.coeff_vec,mul_one,mul_one,mul_comm] at exc
  have uc' : IsUnit c' := (isUnit_map_iff N.spec c').mp
    (isUnit_of_mul_isUnit_right ((congrArg IsUnit exc).mp (uc.map N.spec)))
  exact ⟨w,h₀,yt,c',uc'.ne_zero,v₂e,(lyricVal_spec N c c' uc' d ud exc).symm.trans val⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.VCharge.Symbol
