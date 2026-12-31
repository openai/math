module

public import OAI.NumberTheory.Langlands.LatticeModifications.WidenAnchored
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Passport
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Widening square for passported maps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bedplate

open CategoryTheory DG Widen Lab

variable {ι κ : Type} {L : Lab ι} {M : Lab κ} {p : Route ι κ}
    {G : Graph} {S T : Bedplate L G} {θ : S.C ⟶ T.C} {r s : ℝ}
    {m : Seal.Mode} {d e n : ℕ}

lemma Widening.passport [Finite ι] (h : S.Widening T r θ)
    (bs : S.venue.P.Bench d) (bt : T.venue.P.Bench e) :
    S.venue.Passport T.venue (.id ι) r θ :=
  .of_shows bs bt (Route.enters_id L) (by simpa using h.shows)

lemma Anchored.pass_square (a : S.Anchored m) (h : S.Widening T r θ)
    (bs : S.venue.P.Bench d) (bt : T.venue.P.Bench e)
    {V : M.Venue} (b : V.P.Bench n) (c : ∀ ⦃z⦄, z ∈ M.tube → m.Complete (V.P.price z))
    (hp : V.P.Admits L p) {f : T.C ⟶ V.C} {g : S.C ⟶ V.C}
    (hf : T.venue.Passport V p s f) (hg : S.venue.Passport V p (r * s) g)
    (k : Banded (T.gen.post f.h) (S.gen.post g.h)) :
    θ ≫ f = g :=
  a.square (p := V.newPrice p) (fun _ hz => c (hp.spec hz).mem) h
    (fun _ hz => hf.shows_new bt b hp hz)
    (fun _ hz => hg.shows_new bs b hp hz) k

lemma Anchored.pass_comm [Finite κ] (a : S.Anchored m) (h : S.Widening T r θ)
    (bs : S.venue.P.Bench d) (bt : T.venue.P.Bench e)
    {H : Graph} {S' T' : Bedplate M H} {θ' : S'.C ⟶ T'.C} {r' s' : ℝ}
    (h' : S'.Widening T' r' θ')
    {n' : ℕ} (bs' : S'.venue.P.Bench n') (bt' : T'.venue.P.Bench n)
    (c : T'.Complete m)
    (hp : T'.venue.P.Admits L p) {f : T.C ⟶ T'.C} {g : S.C ⟶ S'.C}
    (hf : T.venue.Passport T'.venue p s f) (hg : S.venue.Passport S'.venue p s' g)
    (ratio : r * s = s' * r')
    (k : Banded (T.gen.post f.h) ((S.gen.post g.h).post θ'.h)) :
    θ ≫ f = g ≫ θ' := by
  apply a.pass_square h bs bt bt' c hp hf
  · rw [ratio]
    simpa using hg.comp (h'.passport bs' bt')
  · exact k.trans (.iso (S.gen.postIso (DMap.hComp _ _)).symm)

end OAI.NumberTheory.Langlands.LatticeModifications.Bedplate
