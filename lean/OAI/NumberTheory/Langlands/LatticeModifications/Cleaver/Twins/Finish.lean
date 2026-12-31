module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Sun
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Cutout
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Obligation

/-! # From daylight to lane comparison -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Twins

open Peak PIT Supply Lab Wall Rees
variable {r : Roster} {S : Shape r}
  {I : Type} {M : Machine I} {x y : Pod S M}
open DG _root_.CategoryTheory Cache Kiosk

variable {H : Heart} {K : Type} {w : Kiosk M} {A : Mint H} {b : Bourse x y H K}
variable {px : Deck x} {py : Deck y} {c j : ℚ}

variable {C D : DGCat.{0}} [Stable D]
variable [GeneralizedBooleanAlgebra K] {s : Scanner D} {Ω : K}
variable (u : Twins w A b c j px py)
variable (θ : Enh C D)

theorem right_daylit [BondLaw]
    (valid : (w.rack x y c .X py).Valid)
    (m : A.Good 1)
    (a : py.Line) (e : High w py c a) (o : u.Open a e)
    (g : Enh (x.test.Rep A.metal.C) D) (n : Nick K (cpx w.Seed) C)
    (v : s.Good)
    (h : Daylit s Ω (soak θ (scriptRow n)) (soak g (u.atColumn a e))) :
    u.TGamma g a (n.post θ) := by
  apply BondLaw.sign u a e _ _ valid m o (h.symm.quiet v)
  obtain ⟨i⟩ := h.iso v
  exact ⟨emboss θ n ≪≫ i⟩
-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false

theorem left_daylit [RoofLaw]
    (valid : (w.rack x y c .Y px).Valid)
    (g : Enh (y.test.Rep A.metal.C) D)
    [Fintype px.σ] {ι : Type} {T : Test ι} {st : Stencil px.σ ι}
    (P : T.Pencil px.d st)
    (n : Nick K (cpx w.Seed) (T.Rep C))
    (v : s.Good)
    (h : Daylit s Ω
      (soak θ (ink (w.rack x y c .Y px).x.d P n))
      (soak g (draft u.lox))) :
    u.SGamma g (cutout P θ n) := by
  let r := (w.rack x y c .Y px).x
  obtain ⟨i⟩ := h.iso v
  let f :
      (r.glance D).obj (cutout P θ n) ≅
        (r.glance D).obj ((g.post _).comp u.lox.pack) :=
    eqToIso (cutout_glance P θ n r.d) ≪≫ Row.tgtIso i ≪≫
      (eqToIso (r.glance_post u.lox.pack g)).symm
  have q : Quiet
      ((r.glance D).obj (cutout P θ n))
      ((r.glance D).obj ((g.post _).comp u.lox.pack)) :=
    (h.quiet v).2.2.of_iso
      (eqToIso (cutout_glance P θ n r.d)).symm
      ((eqToIso (cutout_glance P θ n r.d)).symm ≪≫ f)
  obtain ⟨i,_⟩ := valid.1.quietFF.iso q f
  exact ⟨i⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Twins
