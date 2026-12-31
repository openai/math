module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Barrel
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Barrel.Env
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Barrel.Spin
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Barrel.Swell
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Turn
public import OAI.NumberTheory.Langlands.Base.TransportAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Stock

/-!
Bake from mills.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open Gr ArithmeticIntersections

variable {R : Arith} [R.Coherent] {E : Base} [E.Valid]
  {I : Type} {U : UFrame I} {g : I → Geo} {κ : ∀ i, Skyview (g i)}
  {r : Recipe U g κ} {s : Frame U}
  {w : ℝ} {X : Crumb} {W : Window}

namespace Barrel

variable (b : Barrel R E s r)


lemma valid : b.sponge.Valid where
  good := Eventually.of_forall fun i => (b.h i).good _
  env := b.valid_env
  dry hx := b.dryPort hx
  wet hx hp := b.wetPort hx hp
  travel := b.travel
  pos h := add_pos h (by norm_num)
  cheap hx hc hs := b.cheap hx hc hs
  turn hf hw := b.spin hf hw
  backs := b.backs

theorem bake [U.CI] [Base.HaveRelay] [Fwd.Stock] [Gr.API]
    (h : ∀ r : Recipe U g κ, r.Good s → Nonempty (Barrel R E s r)) :
    Bake s g κ where
  warm hr := (h _ hr).some.warm
  serve hr := by
    obtain ⟨_,eg⟩ := Base.Valid.exists_good (B := E)
    obtain ⟨B,bg,⟨rb⟩⟩ := Base.HaveRelay.exists_good U (fun _ => E) (fun _ => eg)
    have := bg.valid
    exact (h _ hr).some.valid.serve rb (Fwd.Stock.places B univ)

end Barrel
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
