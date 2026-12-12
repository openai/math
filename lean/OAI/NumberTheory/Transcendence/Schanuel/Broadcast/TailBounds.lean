module

public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Stream
public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.TailTransport

/-!
# Transmission of tail bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Transmission
open CAT
open scoped unitInterval

open Filter Broadcast

variable {ι : Type} {w : Presentation.ThermalScale ι} {E : ThermalSystem w} {P : Pattern w}
    {B : Broadcast} {A : StateSpace} (T : Transmission E P B A)
    [E.Buffered] [B.Buffered] [A.Buffered] [T.Buffered]
    {X : Type} [Alphabet X]
local notation "ρ" => √(Real.log P.k)

lemma tailNorm_stream {r : B.Reg} {o : ℕ → E (P.block r.X)}
    (h : UL.Near (hyperfilter ℕ) (fun n => T.early (r.base n)) o)
    (a b : B.Late r) (s : ℝ) :
    tailNorm (T.stream h a) (T.stream h b) s * ρ = tailNorm a b (s * ρ) :=
  tendsto_nhds_unique
    ((((T.lim_stream h a.lim_rep).tailNorm (T.lim_stream h b.lim_rep) s).mul_const ρ).congr
      fun _ => Buffered.tailNorm_early (T := T) _ _ _)
    (a.lim_rep.tailNorm b.lim_rep _)

lemma tailNorm_glow (a b : B.Late (B.young X)) (s : ℝ) :
    tailNorm (T.glow a) (T.glow b) s * ρ = tailNorm a b (s * ρ) :=
  T.tailNorm_stream (T.near_young X) a b s

lemma tailNorm_stone (t : ℝ) (x y : A X) (s : ℝ) :
    tailNorm (T.stone t x) (T.stone t y) s * ρ = tailNorm x y (s * ρ) := by
  rw [stone, stone, T.tailNorm_stream, Buffered.tailNorm_put (T := T)]

end OAI.NumberTheory.Transcendence.Schanuel.Transmission
