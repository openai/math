module

public import OAI.NumberTheory.Langlands.LatticeModifications.Correct
public import OAI.NumberTheory.Langlands.DG.Control
import OAI.NumberTheory.Langlands.Cuts.IntegralEuler
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.High

/-! # Realizing positive readings -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory Limits DG

class CoinLaw : Prop where
  realize {H : Heart} {Y : Mint H} {r} : Y.Good r →
    ∃ F : Enh (cpx H.C) Y.metal.C, cpx.ι _ ⋙ F.h = Y.up ∧
      ∀ X, cpx.Acyclic X → IsZero (F.ob X)

variable {M : Metal}

theorem Metal.ok.iso {X Y} (h : M.ok Y) (e : X ≅ Y) : M.ok X :=
  ⟨M.price.high_iso h.1 e.symm, M.price.low_iso h.2 e.symm⟩

theorem Metal.ok.noNeg {X Y} (h : M.ok X) (k : M.ok Y) : M.C.NoNeg X Y := by
  rw [DGCat.noNeg_shift]
  intro n hn
  have hn' : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
  have l := M.price.low_mono ((M.price.low_shift_int n).mpr k.2)
    (show _ ≤ -1/2 by linarith)
  have w := M.price.orth h.1 l
  exact ⟨fun a b => (w a).trans (w b).symm⟩

namespace Test

variable {ι : Type} [RoofLaw] {S : Test ι}

set_option backward.isDefEq.respectTransparency.types false in
theorem clean (h : S.Resolves) : (S.portrait M).Clean where
  ok e k := k.iso e
  faithful x y f g e := by
    have c := (h _ (show S.Tail _ from ((x.and y).and e))).presented M.C
    exact c.toControl.ext (fun a b => a.2.1.1.noNeg b.2.1.2) (fun a => a.2.2)
  full p hp X Y x y f n := by
    obtain ⟨g,e⟩ := ((h p hp).presented M.C).toControl.lift_app (F := X) (G := Y)
      (fun a b => (x _ a.2).noNeg (y _ b.2))
      (fun a => f _ a.2) (fun {a b} k => n (t := a.1) (u := b.1) k a.2 b.2)
    exact ⟨g,fun t ht => e ⟨t,ht⟩⟩


theorem Reading.realize [CoinLaw] (h : S.Resolves)
    {H : Heart} {Y : Mint H} {r} (y : Y.Good r)
    (R : S.Reading H.C) (v : R.Valid) (t : S.Tail R.dom) :
    ∃ F : (S.Rep Y.metal.C).Obj, S.genOn R.dom ⋙ F.h = R.eval ⋙ Y.up := by
  obtain ⟨G,e,k⟩ := CoinLaw.realize y
  apply (((h _ t).presented Y.metal.C).iff _).mpr
  refine ⟨G.comp (cpx.map R.eval).enh,?_,?_⟩
  · rw [DGCat.Obj.comp_h, Strict.enh_h, ← Functor.assoc, cpx.ι_map, Functor.assoc, e]
  · intro X n
    exact k _ (R.valid_iff.mp v X n)

end Test

namespace Studio

variable {ι : Type} {U : Studio ι} {b : ℕ} {Y : Mint U.heart}

theorem Correct.positive (c : U.Correct b) :
    (U.test.portrait Y.metal).Positive (U.roll.post Y.up) where
  live := c.tail
  ok {i t} _ := (Y.lift (U.roll.obj i t)).2

variable [RoofLaw] [CoinLaw]

theorem Correct.exists_shadow (c : U.Correct b) {r} (y : Y.Good r) :
    ∃ g, U.Draws Y g := by
  apply (Test.clean c.rich.resolves).draws c.positive
  · intro i j e p q k hi hi' hj hj'
    exact (Y.up.map_comp _ _).symm.trans
      ((congrArg Y.up.map (c.natural e k hi hi' hj hj')).trans (Y.up.map_comp _ _))
  · intro i
    let a := c.print i
    obtain ⟨F,e⟩ := Test.Reading.realize c.rich.resolves y _ a.valid (c.tail i)
    refine ⟨F,⟨⟨fun t ht => (eqToIso e).app ⟨t,ht⟩, ?_⟩⟩⟩
    intro t u k ht hu
    exact (eqToIso e).hom.naturality (X := ⟨t,ht⟩) (Y := ⟨u,hu⟩) k


theorem Correct.shadow (c : U.Correct b) {r} (y : Y.Good r) :
    U.Draws Y (U.shadow Y) :=
  Classical.epsilon_spec (c.exists_shadow y)

end Studio
end OAI.NumberTheory.Langlands.LatticeModifications
