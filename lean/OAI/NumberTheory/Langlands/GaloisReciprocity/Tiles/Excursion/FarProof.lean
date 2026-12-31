module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Deep
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.DeepLit
public import OAI.NumberTheory.Langlands.EN.PredictionAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Excursion.Point
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.Tools
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Tower

/-!
# Both paths to the far witness
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Excursion

open Analysis.Langlands ArithmeticGeometry.Langlands
open Literal Logic.Langlands.Pulse Real

section
variable [Scope] [Clock] {M : Mission} {L : ∀ [Tick], Stage M}
  {P T S prec cost amp : ∀ [Tick], ℝ}
  {W : ∀ [Tick], Pack.Box ℝ} {k : ℝ} {σ : ∀ [Tick], Sheet M}
  {V A : ∀ [Tick], Alphabet} {u : ∀ [Tick], V → ℝ} {low cash : ℝ}

omit [Clock] in
private lemma paper (d : Distant L P T S prec cost amp W) (law : Law M M.d k) :
    ∃ σ : ∀ [Tick], Sheet M,
      Often (prec ≤ log σ.n ∧ log σ.n ≤ prec+1) ∧ Paper k L P W prec σ := by
  have t : Often (∃ s : Sheet M, s.Valid k W prec) := by
    pulse [d.grid] with g; exact law.sheet g.1 g.2.1
  obtain ⟨σ,t⟩ := Often.choose t
  refine ⟨σ,?_,d.toWorld,t,?_,d.many.mono ?_⟩
  · pulse [t] with v; exact v.fine
  · pulse [d.grid] with g; exact g.2.2.1
  · pulse [d.grid] with g; exact g.2.1.trans g.2.2.1

private lemma invest [EN.PredictionResults] [FrameAPI] (pressure : Pressure)
    (d : Distant L P T S prec cost amp W) (s : Stake M amp W u low cash)
    (alt : Altitude T S) (w : Paper k L P W prec σ) (law : Law M M.d k)
    (p : ∀ [Tick], Port (V.prod σ.grid) A) (spool : ∀ [Tick], Alphabet)
    (access : ∀ {B : ∀ [Tick], Alphabet} {a : ∀ [Tick], Setup σ V B},
      (∀ [Tick], a.Room spool) →
      ∀ h : Ridge L P T S prec cost amp W k u low cash a, h.Lit) :
    Deposit L T amp p u low cash := by
  choose B q a g using fun [_t : Tick] => σ.extend amp p spool
  have h : Ridge L P T S prec cost amp W k u low cash a :=
    ⟨d,s,alt,w,law,fun [_] => g.1⟩
  apply h.deposit (q:=q) (fun [_] => g.2.1) pressure
  exact access (fun [_] => g.2.2) h
end

variable [EN.PredictionResults] [FrameAPI] [LiteralAPI]

theorem mesh (pressure : Pressure) : FarAPI where
  mesh {_ M L P T S prec cost amp W} d m e := by
    obtain ⟨clock,alt⟩ := exists_altitude d.big d.far d.room
    obtain ⟨k,law⟩ := LiteralAPI.law M M.d
    obtain ⟨σ,x,w⟩ := paper d law
    have path : Asphalt L P := ⟨w.world,m,w.huge.pos.le,
      between.moderate.trans (alt.base_eq.symm ▸ e)⟩
    refine ⟨σ.n,inferInstance,x,?_⟩
    intro V A u low cash s p
    apply invest pressure d s alt w law p V
    intro _ _ _ h _ b
    exact ⟨h.data.asphalt path b.toWindow,h.data.asphalt_probe path b.toWindow _⟩

theorem deep [DeepLit] (pressure : Pressure) : DeepFarAPI where
  deep {_ M L H T S prec cost amp W} g := by
    obtain ⟨clock,alt⟩ := exists_altitude g.big g.far g.room
    obtain ⟨k,law⟩ := LiteralAPI.law M M.d
    obtain ⟨σ,x,w⟩ := paper g.toDistant law
    have y : Abyss L H prec :=
      ⟨g.far.mono g.height,
        (credit.trans alt.budget').mono_right
          (leO_of_le (ex_pos _).le (ex_le.mpr g.height)).moderate,
        g.deep,g.roomLower,g.roomUpper⟩
    refine ⟨σ.n,inferInstance,x,?_⟩
    intro V A u low cash s t p
    obtain ⟨q,lit⟩ := DeepLit.light law y w t
    apply invest pressure g.toDistant s alt w law p q
    intro _ a r h _ b
    apply lit h.tune r _ (b.mono g.height)
    rw [alt.base_eq]
    convert g.heightErr.add g.boxErr using 1
    pulse; rw [h.same,mul_add]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Excursion
