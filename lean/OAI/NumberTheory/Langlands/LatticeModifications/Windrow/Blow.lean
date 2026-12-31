module
public import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Card
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Acoustic
public import OAI.NumberTheory.Langlands.Price.Factor
import OAI.NumberTheory.Langlands.Price.Factor.FactorBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Encore.Dynamics
import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Pitch
import OAI.NumberTheory.Langlands.Cuts.LayerCut

/-! # The coherent extension principle -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Windrow
open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {A : Ac.{0}} [Tensor A]
    {ι : Type} {L : Lab ι} {S : Scene L} {m : Seal.Mode}
    {D : DGCat.{0}} [Stable D] {R : Lab.Prices ι D}

open Lab

lemma access {r} {f : Enh D D}
    (h : ∀ ⦃z⦄, z ∈ L.tube → (R z).Factor (R z) f.ob r) :
    L.Access R R f := by
  obtain ⟨_,hz⟩ := Scene.tube_nonempty L
  rcases (h hz).nonneg.eq_or_lt with a | a
  · exact .inr (Price.Factor.zero.mp (a.symm ▸ h hz))
  · exact .inl ⟨_,fun _ g => Price.Factor.mk_shows (h g) a⟩

private lemma inside {s : Play D A} (u : ∀ a, L.Access R R (s.obj a)) (w) :
    L.Access R R (word s w) := by
  induction w with
  | nil => exact Access.id _
  | cons _ _ ih => exact ih.comp (u _)

variable [SealLaw] (h : S.Acoustic m)
include h

private lemma discrete (c : L.Clear m R) {F G : Enh (S.sec m).C D}
    (f : S.Entry m R F) (g : S.Entry m R G) : ((S.sec m).C ⇉ D).NoNeg F G :=
  Chord.neg_seal (h.ready.spec _) (Scene.entry_echo c f) (Scene.entry_echo c g)
    (Scene.entry_orth f g) (Chord.neg_sketch (G := S.seed) (fun i j => by
      obtain ⟨z,hz,p,a,b⟩ := h.narrow i j
      exact Cuts.noNeg _ (f.high hz a) (g.low hz b)))

lemma permit {s : Play (S.sec m).C A} {t : Play D A} {i : Enh (S.sec m).C D}
    (u : ∀ a, S.Inner m (s.obj a)) (v : ∀ a, L.Access R R (t.obj a))
    (c : L.Clear m R) (g : S.Entry m R i) :
    Can (S.gen m) s t i := by
  refine can (h.audible c) ?_ g (fun a => g.comp (v a)) (fun a => (u a).comp g)
    (fun a b => g.comp ((v a).comp (v b)))
  have q x y : S.Entry m R (lane s t i x y) := ((inside u x).comp g).comp (inside v y)
  exact fun _ _ _ _ => discrete h c (q ..) (q ..)

variable {e : Performance (S.sec m).C A} (u : ∀ a, S.Inner m (e.actor a))
include u

lemma promote : Nonempty (Promotion e) := by
  obtain ⟨s,c,o,r,a⟩ := (Encore.coherent e h u).1
  have w := inside (o.symm ▸ u : ∀ b, S.Inner m (s.obj b))
  exact ⟨⟨s,a.symm,c,fun _ _ => discrete h (h.ready.clear m) (w _) (w _),o,r⟩⟩

lemma attest {t : Play D A} {i : Enh (S.sec m).C D}
    (v : ∀ a, L.Access R R (t.obj a)) (c : L.Clear m R) (g : S.Entry m R i)
    (b : Card (S.gen m) e.action t.action (acFunctor i.h)) :
    ∃ θ, Attested t i e θ ∧ ∀ x a, θ.move ((S.gen m).seat x) a = b.app x a := by
  have p := promote h u
  have f := permit (s := p.some.play) h (by rw [p.some.actor]; exact u) v c g
  obtain ⟨_,k,j⟩ := Can.lift _ _ _ _ p.some.action rfl f b
  exact ⟨_,⟨p,k⟩,j⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Windrow
