module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.DeepLit
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Shop
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Tower
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Tint
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.WindowOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.Tools

/-!
# Access on deep sheets

Use deep synthesis to pilot literal tiles, by the deep part of
the law package (full kit upgrades), and buy the input test
by another, independent spool for the arbitrary shift.
Only the price of this latter reading needs work here: we can pay
the ratio of the requested heat to the natural heat, and the error
term inside the synthesized reading is tolerable since the horizon
is small relative to the inverse squared heat.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
open Literal Logic.Langlands.Pulse Real

namespace Abyss

open Analysis.Langlands ArithmeticGeometry.Langlands

variable [Scope] [Clock] {M : Mission} {L : ∀ [Tick], Stage M} {P H prec : ∀ [Tick], ℝ}
  {k : ℝ} {B : ∀ [Tick], Pack.Box ℝ} {S : ∀ [Tick], Sheet M}
  {V : ∀ [Tick], Alphabet} {u : ∀ [Tick], V → ℝ}

variable (w : Abyss L H prec) (p : Paper k L P B prec S)
include w

private lemma height_nn : Often (0 ≤ H) := by pulse [w.height.pos] with h; exact h.le

private lemma pay : rate ≤ (glim H).exp := (w.rich.ltO.lt (ex_pos _).le).le

include p

private lemma refined [Anchor] : ∃ K : ℕ, Often (L.FullKit K H) := by
  obtain ⟨K,t⟩ := w.deep
  obtain ⟨C,_,f⟩ := Stage.refine_deep M K
  refine ⟨C,?_⟩
  pulse [p.world.valid,limited_one.lt w.height,t] with v h t
  exact f L v _ h.le t

private lemma lo (K : ℕ) : Often (K*H ≤ log S.n) := by
  pulse [p.valid, ltO_iff.mp w.lower K, w.height.pos] with v g h
  rw [abs_of_pos h, abs_of_pos v.prec_pos] at g
  exact g.le.trans v.fine.1

private lemma hi : Often (log S.n ≤ exp H) := by
  have d := (w.upper.add (huge_ex w.height).2).lt (ex_pos _).le
  pulse [p.valid,d] with v d
  exact v.fine.2.trans d.le

/-- Spool for the requested negative probe. -/
private def Shuttle (K : ℕ) (L : Stage M) (H : ℝ) (S : Sheet M) {V : Alphabet}
    (u : V → ℝ) (q : Alphabet) : Prop :=
  ∀ b, Stage.FitsBand H b → ∀ R ∈ Set.Icc 1 (exp H),
    L.Synth .low b K H R S.n 1 q
      (fun i => Stage.hide V S.n (L.dir .low b M.d i) u)

private lemma negative {K : ℕ} (g : Often (L.FullKit K H))
    (size : Often (log (Nat.card V) ≤ prec ∧ ∀ v, |u v| ≤ 1)) :
    ∃ q : ∀ [Tick], Alphabet, Often (Shuttle K L H S u q) := by
  have : Nonempty Alphabet := ⟨.ofFinite Unit⟩
  apply Often.choose
  pulse [p.valid,g,w.lo p K,w.hi p,size] with v g lo hi z
  exact g.negative_any _ lo hi _ (z.1.trans v.fine.1) _ z.2

variable {A : ∀ [Tick], Alphabet} {a : ∀ [Tick], Setup S V A}
  (t : Tune prec a) (e : Negligible base (glim (a.amp^2 * (H + B.err))))

include e

private lemma small : Negligible base (glim (a.amp^2 * H)) := by
  apply e.mono
  apply leO_of_le
  · pulse [w.height.pos] with g; positivity
  pulse [p.valid] with v
  gcongr; linarith [v.box.slack]

private lemma tiny : Negligible base (glim (a.amp^2)) := by
  apply (w.small p e).mono
  refine leO_of_le (by pulse; positivity) ?_
  pulse [limited_one.lt w.height] with h
  exact le_mul_of_one_le_right (sq_nonneg _) h.le

include t

private lemma cheap {K : ℕ} {q : ∀ [Tick], Alphabet}
    (s : Often (Shuttle K L H S u q))
    (r : ∀ [Tick], a.Room q)
    {b : ∀ [Tick], Band} (g : Docked H b) :
    Cheap (a.raw L M.d b u) := by
  let x : ∀ [Tick], L.pane .low b → Port V (V.prod S.grid) :=
    fun i => Stage.hide V S.n (L.dir .low b M.d i) u
  have paint : Handy (L.tint (fun i => (x i).trans (.left _ q)) (-a.amp)) := by
    have pos : Often (0 < log S.n) := by pulse [p.valid] with v; exact v.prec_pos.trans_le v.fine.1
    apply handy_of_synth (K:=K) (r:=x) (J:=1) p.world g.toWindow t.amp t.prize pos
      (by pulse; exact Nat.zero_lt_one) w.height_nn
    · refine t.size.of_le ?_ ?_
      · pulse [pos] with v; positivity
      · pulse [p.valid] with v; rw [Nat.cast_one,one_mul]; gcongr; exact v.fine.2
    · simpa only [Nat.cast_one,mul_one] using w.small p e
    · pulse [s,g.fits w.rich, sqrt_cap_range w.pay] with f g c; exact f _ g _ c
  refine (tinted_run p.world paint a.input ?_).cheap
  intro _
  obtain ⟨y,h⟩ := r
  refine ⟨y,?_⟩
  unfold Setup.input
  exact (h.pre_left _).pre_left _

end Abyss

public theorem deepLit_proof [Anchor] : DeepLit where
  light {_ _ M k L H P prec B S V u} law w p size := by
    obtain ⟨K,f⟩ := w.refined p
    obtain ⟨r,lit⟩ := law.deep p w.height w.pay _ f (w.lo p K) (w.hi p)
    obtain ⟨q,s⟩ := w.negative p f size
    refine ⟨r.prod q, ?_⟩
    intro A a t room e b g
    constructor
    · refine lit t e ?_ g.toWindow (g.fits w.rich)
      intro _
      obtain ⟨y,h⟩ := room
      exact ⟨_,h.pre_right (.left ..)⟩
    · apply (law.outcomes p t).cheap_probe g.toWindow (w.tiny p e)
      refine w.cheap p t e s ?_ g
      intro _
      obtain ⟨y,h⟩ := room
      exact ⟨_,h.pre_right (.right ..)⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
