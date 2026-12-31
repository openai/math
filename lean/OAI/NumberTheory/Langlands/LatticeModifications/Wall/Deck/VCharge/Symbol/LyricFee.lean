module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.VCharge.Symbol.LyricSpecial
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.VCharge.Symbol.LyricHint
import OAI.NumberTheory.Langlands.AG.VLine.LyricUltra

/-! # Spar compatibility implies metric slope -/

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

private abbrev vH : Δ.up F.ring ⟶ Δ.up F.osc.bar :=
  VLine.lyricGeneric Δ (F.valEnv zero_lt_one)

private lemma vH_square : N.vW ≫ N.wH = vH := by
  ext x
  exact N.coarsen_eq _

private lemma fee {p : Y.space (Δ.up F.ring)}
    {ys : I → Y.space F.ring} (rep : Δ.Rep p ys) (hn : ∀ i, Y.bareParam.val (ys i) ≠ 0)
    (e : m.totalLine.Frame p) {z} (hz : Y.space.map vH p = z) (ht) :
    lyricVal Δ F ((e.map vH hz).coeff (m.total.frame z ht).vec) =
      Δ.cls fun i => m.total.height (F.valEnv zero_lt_one) _ (hn i) := by
  obtain ⟨a,ha⟩ := Δ.cls_surjective ((e.map vH hz).coeff (m.total.frame z ht).vec)
  rw [← ha]
  obtain ⟨y,y₁,y₂⟩ := rep
  have h : VLine.LyricRep Δ (F.valEnv zero_lt_one) ys p :=
    ⟨_,y,UFrame.proj _,Δ.ult _,fun _ => rfl,y₁,y₂⟩
  exact Δ.cls_eq.mpr ((m.total.lyric_height Δ _ h hz e ht ha).mono
    fun i hi => (div_one _).symm.trans (hi (hn i)))

theorem sound (hq : q.Good U) {p : Y.space (Δ.up F.ring)}
    {ys : I → Y.space F.ring} (rep : Δ.Rep p ys) (hn : ∀ i, Y.bareParam.val (ys i) ≠ 0)
    (ok : ∀ g, s.Arrives N g P p) :
    ∀ᶠ i in Δ.f, m.total.height (F.valEnv zero_lt_one) _ (hn i) =
      q.hint (s.x i) (s.z i) + (s.x i).Γ.slope q.weights (Berk.pt (s.z i)) := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty m.totalLine p
  obtain ⟨w,hx,hy,c,ne,ce,cv⟩ := q.carried s N hq ok e
  let w' := P.space.map N.wH w
  have hx' : Y.space.map (s.coord N ≫ N.wH) j.render = P.src.app w' := by
    rw [Space.map_comp,hx]
    exact (P.src.naturality ..).symm
  have hy' : Y.space.map vH p = P.tgt.app w' := by
    rw [← vH_square N, Space.map_comp,hy]
    exact (P.tgt.naturality ..).symm
  have sx := (q.slide_ink s N).unit
  rw [Y.bareParam.map,hx'] at sx
  have sy : IsUnit (Y.bareParam.val (P.tgt.app w')) := by
    have eq : Y.t.app (P.tgt.app w') = Y.t.app (P.src.app w') :=
      congrArg (fun f => f.app w') P.time
    exact (congrArg IsUnit (congrArg (core.proj R.p _) eq)).mpr sx
  let ink := Δ.cls fun i => q.ink (s.x i) (s.z i)
  have nat := m.carry.hom.naturality N.wH rfl (m.totalSheaf.map _ hx q.v)
  change m.carry.hom.app w'
    (m.totalSheaf.map N.wH (P.src.naturality ..).symm (m.totalSheaf.map _ hx q.v)) =
    m.totalSheaf.map N.wH (P.tgt.naturality ..).symm _ at nat
  rw [QC.map_map,ce,QC.map_smul',QC.map_map,(q.slide_ink s N).eq hx' sx] at nat
  let f := e.map vH hy'
  let g := m.total.frame _ sy
  have rel : (ink : Δ.up F.osc.bar) • g.vec = N.wH c • f.vec := by
    refine (congrArg (ink • ·) (m.frame w' sx sy).symm).trans
      ((m.carry.hom.app_smul ..).symm.trans (nat.trans (congrArg (N.wH c • ·) ?_)))
    exact (mapped_eq _ (vH_square N)).trans (QC.Line.Frame.vec_map ..).symm
  have scalar : (ink : Δ.up F.osc.bar) * f.coeff g.vec = N.wH c := by
    have h := congrArg f.coeff rel
    rw [QC.Line.Frame.coeff_smul, QC.Line.Frame.coeff_smul, f.coeff_vec,mul_one] at h
    exact h
  have cn : N.generic c ≠ 0 := fun h => ne (N.gen_inj (h.trans (map_zero N.generic).symm))
  have nz : ink * (f.coeff g.vec : Δ.H F.K) ≠ 0 := scalar.trans_ne cn
  have valink : lyricVal Δ F ink = -(Δ.cls fun i => q.hint (s.x i) (s.z i)) := rfl
  have mul := lyricVal_mul Δ F (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)
  rw [valink] at mul
  refine Δ.cls_eq.mp ((fee rep hn e hy' sy).symm.trans ?_)
  exact (eq_add_of_neg_add_eq (mul.symm.trans ((congrArg _ scalar).trans cv)))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.VCharge.Symbol
