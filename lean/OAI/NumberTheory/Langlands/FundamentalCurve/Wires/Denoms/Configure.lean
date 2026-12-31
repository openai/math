module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Framed
public import OAI.NumberTheory.Langlands.FundamentalCurve.Bounds
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.FrameBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Wired

/-! Constructing the stage backgrounds on the wire pool. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms

open _root_.CategoryTheory Shadow Context Function
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
  {P : Pool W.Live} {m : Model k P} {c d : Context G.Z}
  (D : W.Denoms) (F : W.Frame m)

namespace Setup

/-- Representation by a background operator on (a subword of) the
specified finite set. -/
def Rep (c : Context G.Z) (I : Finset P.I) (f : c.Pose → m.R) : Prop :=
  ∃ (w : P.Word), w.rows ⊆ I ∧
    ∃ a, D.Background c a ∧ (fun x => F.put w (a x)) = f

namespace Rep

variable {D F} {I : Finset P.I} {f : c.Pose → m.R}

theorem mono (hf : Rep D F c I f) {J} (h : I ⊆ J) :
    Rep D F c J f :=
  let ⟨_, e, a⟩ := hf; ⟨_, e.trans h, a⟩

theorem mem (H : F.Sound) (hf : Rep D F c I f) (x) : f x ∈ m.onWord I := by
  obtain ⟨_, e, _, _, rfl⟩ := hf
  exact m.mono e (H.mem ..)

theorem subst (hf : Rep D F c I f) (u : d ⟶ c) :
    Rep D F d I (f ∘ u.act) := by
  obtain ⟨_, e, _, a, rfl⟩ := hf
  exact ⟨_, e, _, a.subst u, rfl⟩

theorem move (H : F.Sound) (hf : Rep D F c I f) (p : P.Move) :
    Rep D F c (I.map p.emb) (fun x => m.move p (f x)) := by
  obtain ⟨w, e, _, a, rfl⟩ := hf
  exact ⟨w.move p, by simpa, _, a,
    funext (fun _ => (H.move ..).symm)⟩

end Rep

variable {D F} [W.Laws] [D.Laws] [G.LambdaRules] [A.Top]

theorem Rep.lift (H : F.Sound) {w : P.Word} {f} (hf : Rep D F c w.rows f) :
    ∃ a, D.Background c a ∧ (fun x => F.put w (a x)) = f := by
  obtain ⟨v, e, _, a, rfl⟩ := hf
  obtain ⟨Y, t, _, ht, h⟩ := H.extend v w e
  exact ⟨_, (a.wr Y).transport t t ht ht, funext (fun _ => (h _).symm)⟩

variable (D) (H : F.Sound)
include H

def algebra (p : 0 < c.n) (I : Finset P.I) : Subalgebra k (c.Pose → m.R) where
  carrier := {f | Rep D F c I f}
  add_mem' {f g} a₀ b₀ := by
    obtain ⟨w, rfl⟩ := P.exists_word I
    obtain ⟨_, a, rfl⟩ := Rep.lift H a₀
    obtain ⟨_, b, rfl⟩ := Rep.lift H b₀
    exact ⟨w, le_rfl, _, a.add b, funext (fun _ => H.add ..)⟩
  mul_mem' {f g} a₀ b₀ := by
    obtain ⟨w, rfl⟩ := P.exists_word I
    obtain ⟨_, a, rfl⟩ := Rep.lift H a₀
    obtain ⟨_, b, rfl⟩ := Rep.lift H b₀
    exact ⟨w, le_rfl, _, b.seq a, funext (fun _ => H.seq ..)⟩
  algebraMap_mem' a := by
    obtain ⟨w, rfl⟩ := P.exists_word I
    exact ⟨w, le_rfl, _, Background.clear p (W.clear_scalar a _), funext (fun _ => H.scalar ..)⟩

def bg (c : Context G.Z) (I : Finset P.I) : Subalgebra k (c.Pose → m.R) :=
  if p : 0 < c.n then algebra D H p I else ⊥

theorem mem (p : 0 < c.n) {I f} : f ∈ bg D H c I ↔ Rep D F c I f := by
  rw [bg, dite_eq_left p]; rfl

theorem empty (p : ¬0 < c.n) (I) : bg D H c I = ⊥ := dite_eq_right p

def layer (c : Context G.Z) : Shadow.Background (fun _ : c.Pose => m) where
  bg := bg D H c
  mono I J e := by
    by_cases p : 0 < c.n
    · intro f a
      exact (mem D H p).mpr (((mem D H p).mp a).mono e)
    · rw [empty D H p]
      exact bot_le
  valid {I f} a x := by
    by_cases p : 0 < c.n
    · exact ((mem D H p).mp a).mem H x
    · rw [empty D H p] at a
      obtain ⟨z, rfl⟩ := Algebra.mem_bot.mp a
      exact (m.onWord I).algebraMap_mem z
  move {I f} q a := by
    by_cases p : 0 < c.n
    · exact (mem D H p).mpr (((mem D H p).mp a).move H q)
    · rw [empty D H p] at a ⊢
      obtain ⟨z, rfl⟩ := Algebra.mem_bot.mp a
      exact Algebra.mem_bot.mpr ⟨z, funext (fun _ => ((m.move q).commutes z).symm)⟩

def template : Layers G m where
  layer := layer D H
  stable {c d} u {I f} a := by
    by_cases p : 0 < d.n
    · have q := Fin.pos (u.label ⟨_, p⟩).leg
      exact (mem D H q).mpr (((mem D H p).mp a).subst u)
    · change f ∈ bg D H d I at a
      rw [empty D H p] at a
      obtain ⟨z, rfl⟩ := Algebra.mem_bot.mp a
      exact (bg D H c I).algebraMap_mem z

end Setup

open Setup

variable {F} [W.Laws] [D.Laws] [G.LambdaRules] [A.Top]

theorem configured (H : F.Sound) : D.Configured F := by
  apply D.configured_of F (d := template D H)
  constructor
  · intro c p w f
    rw [show ((template D H).layer c).bg = bg D H c from rfl, mem D H p]
    constructor
    · intro a
      obtain ⟨_, h, e⟩ := Rep.lift H a
      exact h.congr (fun x => H.inj w (congrFun e x))
    · exact fun h => ⟨w, le_rfl, _, h, rfl⟩
  · exact fun h => empty D H (by omega)

/-- Bundle up rig data for the game proofs. -/
structure Rig (D : W.Denoms) where
  P : Pool W.Live
  m : Model k P
  F : W.Frame m
  s : Scores A m.R
  palette : (c : Context G.Z) → Palette (fun _ : c.Pose => m)
  good : F.Good s
  play : s.Play m

attribute [instance] Rig.play

namespace Rig

variable {D} (r : D.Rig)

abbrev g := D.game r.F r.s r.palette

omit [W.Laws] [D.Laws] [G.LambdaRules] [A.Top] in
theorem embed (w : r.P.Word) :
    W.score.Embeds r.s (W.size w.obj)⁻¹ (r.F.put w) :=
  ⟨r.good.pres w, r.good.toSound.sub w⟩

theorem bg (hc : 0 < c.n) (w : r.P.Word) {f} :
    (fun x => r.F.put w (f x)) ∈ (r.g.stage c).bg w.rows ↔ D.Background c f :=
  (D.configured r.good.toSound).put_iff hc w f

theorem empty (hc : ¬0 < c.n) (I) :
    (r.g.stage c).bg I = ⊥ :=
  (D.configured r.good.toSound).empty (by omega) I

theorem lift (hc : 0 < c.n) (w : r.P.Word)
    {f} (hf : f ∈ (r.g.stage c).bg w.rows) :
    ∃ a, D.Background c a ∧ (fun x => r.F.put w (a x)) = f := by
  choose a ha using fun x => r.good.exists_put w ((r.g.stage c).valid hf x)
  exact ⟨_, (r.bg hc w).mp (by rwa [funext ha]), funext ha⟩

theorem amplifies (c) : r.F.Amplifies (r.g.stage c) := by
  intro w v Y e _ h f hf
  by_cases p : 0 < c.n
  · exact (r.bg p v).mpr ((((r.bg p w).mp hf).wr Y).transport e e h h)
  · rw [r.empty p] at hf ⊢
    obtain ⟨a, ha⟩ := Algebra.mem_bot.mp hf
    refine Algebra.mem_bot.mpr ⟨a, funext (fun x => ?_)⟩
    have eq : W.scalar a _ = f x :=
      r.good.inj w ((r.good.scalar w a).trans (congrFun ha x))
    rw [← eq, W.scalar_whisker, W.scalar_nat, e.inv_hom_seq, r.good.scalar]
    rfl

theorem hasClear (hc : 0 < c.n) : r.F.HasClear (r.g.stage c) :=
  fun _ _ h => (r.bg hc _).mpr (Background.clear hc h)

end Rig
end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms
