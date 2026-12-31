module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mist
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallRibbon
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BackdropAPI
public import OAI.NumberTheory.Langlands.UFrame.SpaceUltra

/-!
# Sliding short arcs

A slide is an ultrafamily of arcs with a distinguished spot in each,
each arc following a fixed BG (background) to fixed positive accuracy,
and with occupied legs shortening to zero. In two stages, this has a
canonical meromorphic limit over W at the main chart, and (choosing
among Off and Focus routes) a satellite forecast at the finer stage.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape Filter
open scoped Ultra

namespace TwoStage

variable {G : Ground} {F : FieldOver G} {I : Type} {Δ : UFrame I} (P : TwoStage F Δ)

abbrev AW : G.Alg := CommAlgCat.of G.k P.W
abbrev Aκ : G.Alg := CommAlgCat.of G.k P.κ
abbrev AO : G.Alg := CommAlgCat.of G.k P.O

section
open CommAlgCat
abbrev wH : P.AW ⟶ Δ.up F.osc.bar := ofHom P.generic
abbrev wκ : P.AW ⟶ P.Aκ := ofHom P.spec
abbrev vW : Δ.up F.ring ⟶ P.AW := ofHom P.coarsen
abbrev vO : Δ.up F.ring ⟶ P.AO := ofHom P.reduce
abbrev oκ : P.AO ⟶ P.Aκ := ofHom P.frac
abbrev oL : P.AO ⟶ Δ.up (baseAlg G.k) := ofHom P.residue

abbrev stdW : F.ring ⟶ P.AW := Δ.upStd F.ring ≫ P.vW
end

lemma oκ_square : P.vO ≫ P.oκ = P.vW ≫ P.wκ := by
  ext x
  exact P.reduce_eq x

lemma local_stdW : IsLocalHom P.stdW.hom := by
  constructor
  intro x hx
  contrapose! hx
  have e : P.spec (P.stdW x) = 0 := by
    rw [P.spec_zero]
    change F.faint Δ (P.generic (P.coarsen (Δ.cls (fun _ => x))))
    rw [P.coarsen_eq, F.vIn_cls, F.faint_cls]
    change unitBall F.K at x
    exact ⟨‖x‖, lt_of_le_of_ne x.2 (mt unitBall.isUnit_iff.mpr hx),
      .of_forall fun _ => le_rfl⟩
  intro he
  exact (he.map P.spec).ne_zero e

end TwoStage

namespace Deck.Chart

open AlgebraicGeometry.Langlands

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}
  {O : Layer S} {σ : Type} {Y : Deck O σ} {W : Setting R} {r : Reading W O}
  {ct : Y.Activation r C}
  {D : CFF.FunctionField R.k} {T : Finset D.Places}
  {b : BG Y.special D T} {j : Y.Chart b} {U : Finset D.Places} {δ : ℝ}
  {I : Type} {Δ : UFrame I}

/-- Shortening family of arcs. -/
structure Slide (j : Y.Chart b) (ct : Y.Activation r C) (Δ : UFrame I)
    (U : Finset D.Places) (δ : ℝ) where
  pos : 0 < δ
  x : I → j.Arc ct U δ
  z : ∀ i, (x i).Spot
  short : ∀ η : ℝ, 0 < η → ∀ᶠ i in Δ.f, LegsBound (x i).Γ U η

namespace Slide
variable (s : j.Slide ct Δ U δ) (P : TwoStage F Δ)

/-- Branch at the distinguished spot. -/
def β (i) := (s.x i).Γ.branch (s.z i)

include s in
lemma sub : T ⊆ U := by
  obtain ⟨i,_⟩ := (s.short 1 one_pos).exists
  exact (s.x i).sub

lemma mistU : Mist Δ F D s.β U := by
  intro c hc
  obtain ⟨a,ha,ha1⟩ := exists_between (max_lt hc zero_lt_one)
  obtain ⟨ca,ha⟩ := max_lt_iff.mp ha
  filter_upwards [s.short _ (neg_pos.mpr (Real.log_neg ha ha1))] with i hi hw
  apply lt_of_lt_of_le ca
  apply (Real.log_le_log_iff ha ((s.x i).Γ.valid (s.z i) hw)).mp
  have h := hi _ hw (Berk.pt (s.z i))
  rw [(s.x i).Γ.leg_pt hw, β, ite_eq_left rfl] at h
  exact neg_le_neg_iff.mp h

lemma mist : Mist Δ F D s.β T :=
  s.mistU.mono s.sub

abbrev reg : D.Reg T ⟶ P.AW := CommAlgCat.ofHom (s.mist.reg P)

/-- We allow focus anywhere on U (even then Off is also available outside T). -/
inductive Route (s : j.Slide ct Δ U δ)
  | off (h : Mist.Off Δ F D s.β T)
  | focus (w : D.Places) (hw : w ∈ U) (h : Mist.Focus Δ F D s.β w)

lemma route : Nonempty s.Route := by
  rcases Mist.cases (U := Δ) (F := F) (b := s.β) T.finite_toSet with h|⟨w,hw,h⟩
  · exact ⟨.off h⟩
  · exact ⟨.focus w (s.sub hw) h⟩

abbrev gen (m : Mist Δ F D s.β Set.univ) : D.Gen ⟶ P.AW :=
  CommAlgCat.ofHom (m.gen P)

lemma reg_gen (m : Mist Δ F D s.β Set.univ) :
    D.regGen T ≫ s.gen P m = s.reg P := by
  ext x
  exact s.mist.gen_reg P m x

namespace Route
variable {s}

/-- Forecast. -/
def fore : s.Route → RootPt Y.special (Δ.up F.ring)
  | .off h => b.main.map (CommAlgCat.ofHom h.v)
  | .focus w _ h => (b.sat w).map (CommAlgCat.ofHom h.loc)

def seam : s.Route → S.Actor ⊤ P.AW
  | .off _ => 1
  | .focus w hw h => Actor.map (s.gen P (h.full hw s.mistU)) (b.seam w)

variable (g : s.Route)
lemma fits : (g.seam P).Fits 0 := by
  cases g with
  | off => exact Actor.fits_one _
  | focus w hw h => exact (b.fits w).map_zero _

lemma compat :
    (b.main.map (s.reg P)).act (g.seam P) (g.fits P) = g.fore.map P.vW := by
  cases g with
  | off h =>
    have e : CommAlgCat.ofHom h.v ≫ P.vW = s.reg P := by
      ext x
      exact h.coarsen P x
    rw [fore, ← RootPt.map_comp, e]
    exact RootPt.act_one _
  | focus w hw h =>
    let m := h.full hw s.mistU
    have e : CommAlgCat.ofHom h.loc ≫ P.vW = D.locGen w ≫ s.gen P m := by
      ext x
      exact h.coarsen P m x
    rw [fore, ← RootPt.map_comp, e, RootPt.map_comp, ← b.compat, RootPt.map_act,
      ← RootPt.map_comp, s.reg_gen P m]
    rfl

end Route
end Slide
end Deck.Chart
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
