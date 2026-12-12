module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Period
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Descent
public import OAI.NumberTheory.Transcendence.Geo.Betti.MV
public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
import OAI.NumberTheory.Transcendence.Geo.Betti.Comparison

/-!
# Betti descent

Via the zigzag from singular cochains.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Geo

open Deligne Betti

variable {K : Type} [Field K] (s : K →+* ℂ) (A : Type) [AddCommGroup A]

lemma bounded_anGod : Cx.BoundedBelowF (anGod s A) :=
  ⟨0, fun _ => CxSh.IsGE.Rsections (fun _ => Cx.single.isGE)⟩

variable [AnRegular] [BettiExcision]

lemma mv_anGod : MV (anGod s A) := by
  have reg (X : SchFT K) := X.bettiRegular (Sp.pt s)
  have zag : ((constToMiddle A).whisker (SFT.anFunctor (Sp.pt s)).op).Qiso :=
    fun _ => (reg _).qiso_constToMiddle
  have zig : ((toMiddle A).whisker (SFT.anFunctor (Sp.pt s)).op).Qiso :=
    fun _ => (reg _).qiso_toMiddle
  exact (MV.iff_qiso zag).mpr ((MV.iff_qiso zig).mp (mv_an (Sp.pt s) A))

lemma qiso_fullUnit_anGod [RatioBlowup] [ValDensity] :
    (fullUnit (anGod s A)).Qiso :=
  letI : CharZero K := s.charZero
  (mv_anGod s A).qiso_fullUnit (bounded_anGod s A)

end OAI.NumberTheory.Transcendence.Geo
