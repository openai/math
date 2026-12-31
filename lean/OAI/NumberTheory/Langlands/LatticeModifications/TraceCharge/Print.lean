module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Agrees
import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.PegMap
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canvas.EchoFixed

/-! # Printing the edition -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Moray Wall AG AG.Space _root_.MeasureTheory
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}
  {Q : (g.shape g.base).Center}
  [ChowBM (l.roster Unit).k] [Biv (Space (l.roster Unit).k)]
  [Good (pt (l.roster Unit).k)] [AG.Orientation (l.roster Unit).k]
  [MarkActionLaws (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [ChainOrientation (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [TileOrientation (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [MarkProper (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [JetOrientation (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [MarkerOrientation (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [HaveLocale] [ChowPointAPI (l.roster Unit).k] [FlatBasic (l.roster Unit).k] [CycleAPI (l.roster Unit).k]
  [(l.roster Unit).Valid]

theorem edition (gl : ∀ Q : (g.shape g.base).Center, Q.Glossary) :
    Edition g where
  fixed {Q} t C α _ _ m := by
    have := (gl Q).postmarks
    apply at_frame l _ _ _ m
    intro j hj
    rw [voice, map_sum]
    exact Finset.sum_congr rfl fun _ _ => C.echo_fixed _ hj
  silk Q := (gl Q).silk
  reading := by
    intro Q t v b a x n hx e he
    have := (gl Q).postmarks
    obtain ⟨r,h⟩ := Pegged.exists_peg
      (fun ζ : Peg l a => ζ.weight (bounded.act (Corr.transpose (created t ((plan g).dim - e))) x))
    exact ⟨r,agrees (gl Q) t v b.some hx he h,fun C => add_up_echo C _ _ h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

