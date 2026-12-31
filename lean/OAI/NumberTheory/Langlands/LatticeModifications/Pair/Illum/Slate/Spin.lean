module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Slate.Stroke
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Echo
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.SpinHardy

/-!
# Rotation of Skates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


open Tide
namespace Slate

variable {p : (f.years I).Buttons} {d : ℕ → ℕ} {F : Face} {w : Qty} {firm : Prop}
  (pr : Primed U p d F m)

theorem glow_len (a : Batch (f.press m).N) (i) :
    len _ (glow (f.lamp m) a i) = f.B.rank ((f.press m).value a i) :=
  ((f.tight.armor.eye ()).len_eval _).trans (by rw [f.tight.armor.scale, one_mul])

abbrev onSwarm (pr : Primed U p d F m)
    {a : Batch (f.press m).N} (h : Swarm (m.station U F) w a) : Slate f U m :=
  ⟨a, by
    obtain ⟨_,cal,_⟩ := pr.calories
    obtain ⟨c,t⟩ := cal.hasRoom h
    exact ⟨c,t.mono fun i hi => (glow_len a i).symm.trans_le hi⟩⟩

variable [Serre.Available.{0}]

abbrev voice (s t : Slate f U m) (g : Tape (f.press m) s.box t.box) :
    Mor (f.see U s.full) (f.see U t.full) :=
  f.hum U (x:=s.tray) (y:=t.tray) (fun i => (f.press m).fire i (g.val i))

include pr in
theorem Skates.byEdges
    (P : ∀ s t : Slate f U m, s.Floats F w → t.Floats F w → s.Change t → Prop)
    (edge : ∀ s t a b α (g : Tape (f.press m) s.box t.box), voice s t g = α.hom →
      (firm → Hardy (m.station U F) (f.lamp m) g) → P s t a b α)
    (sym : ∀ s t a b α, P s t a b α → P t s b a α.symm)
    (seq : ∀ s t u a b c α β, P s t a b α → P t u b c β → P s u a c (α.trans β))
    {s t : Slate f U m} {α : s.Change t}
    (h : Skates F firm w s t α) : P s t h.start h.stop α := by
  have main {x y i} (w : f.Wnd U m F firm w x y i) :
      P (onSwarm pr w.ends.1) (onSwarm pr w.ends.2) w.ends.1 w.ends.2 (changeOf _ _ i) := by
    induction w with
    | @edge x y i a b g =>
      obtain ⟨g,l,k⟩ := g
      let s := onSwarm pr a
      let t := onSwarm pr b
      apply edge s t a b _ g _ k
      change s.voice t g = (changeOf s t i).hom
      have z : s.solo.hom ≫ₐ i.hom = voice s t g ≫ₐ t.solo.hom :=
        l ▸ s.solo_meal t g
      simpa [changeOf] using congrArg (· ≫ₐ t.solo.inv) z.symm
    | symm w ih =>
      have z := sym _ _ _ _ _ ih
      convert z using 1
      exact IsoA.ext (by simp [changeOf])
    | trans w v ih jh =>
      have z := seq _ _ _ _ _ _ _ _ ih jh
      convert z using 1
      exact IsoA.ext (by simp [changeOf])
  have z : P s t h.start h.stop (s.changeOf t (s.mealIso t α)) := main h
  simpa only [of_meal] using z

variable (e : Echo U f.W) {s t : Slate f U m}

private lemma spinTape (k : I → f.T.Move) (g : Tape (f.press m) s.box t.box) :
    s.voice t (g.spun k) = e.d.move (U.cls k) (s.voice t g) := by
  refine Eq.trans ?_ (e.step.move_map k s.full t.full
    (fun i => (f.press m).fire i (g.val i))).symm
  apply (U.ranked _).map_congr_ae
  refine .of_forall fun i => ?_
  have z := (g.spun_fire k i).trans (f.W.pull_move f.tight.bind.t ((f.press m).fire i (g.val i)) (k i))
  exact z

include pr in
lemma Skates.rotate {α : s.Change t}
    (h : Skates F firm w s t α) (k) :
    Skates F firm w s t (e.d.moveIso k α) := by
  obtain ⟨k,rfl⟩ := U.cls_surjective k
  refine Skates.byEdges pr
    (fun s t _ _ α => Skates F firm w s t (e.d.moveIso (U.cls k) α)) ?_ ?_ ?_ h
  · intro s t a b α g l u
    apply edge (g.spun k) a b
    · exact (spinTape e k g).trans (congrArg _ l)
    · exact fun f => spun_hardy k (u f)
  · intro s t a b α j
    exact j.symm
  · intro s t u a b c α β i j
    convert i.trans j using 1
    exact IsoA.ext (e.d.move_seq _ α.hom β.hom)

end Slate

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
