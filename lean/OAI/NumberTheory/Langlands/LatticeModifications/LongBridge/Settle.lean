module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Parade.Invoice
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Chime

/-! Invoice comparisons: endpoint isomorphism. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open PIT

private lemma interval_clear [Serre.Available.{0}] {I : Type} {U : UFrame I} {p : I → PIT.Film}
    {a : Ports p} {X : (haze U p).world} {Y}
    (q : Sq X (light U p Y)) (f : Mor X (a.base U))
    (hi : f.push q.hi ⊔ a.lo U = a.hi U)
    (lo : f.pull (a.lo U) ⊓ q.hi = q.lo) : a.Good U := by
  have le : a.lo U ≤ a.hi U := hi ▸ le_sup_right
  obtain ⟨_,t,th,tl⟩ : ∃ Y', ∃ t : Sq (a.base U) Y', t.hi = a.hi U ∧ t.lo = a.lo U :=
    ⟨_, Sq.interval .., Sq.interval_hi .., Sq.interval_lo le⟩
  rw [← th, ← tl] at hi
  rw [← tl] at lo
  have c : q.Carries t f :=
    ⟨Mor.push_le_iff.mpr (lo.ge.trans inf_le_left), le_sup_left.trans_eq hi⟩
  have k := (c.square.monic_iff.mpr lo).isIso (c.square.epic_iff.mpr hi)
  refine ⟨le, ?_, ?_⟩
  · rw [← th, ← tl, ← fog_sq_kill t, ← k.epic.cancel, Mor.seq_zero, Fog.natural]
    rw [(amberPath p).depth_beam U, Mor.zero_seq]
  · rw [← th, ← tl, Fog.Finite, ← fog_sq_cost t, ← Fog.ν_iso _ k.iso]
    exact (amberPath p).finite_beam U Y

namespace Parade
open Filter

open PIT Rees Pane

variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
variable {B : Machine I} {p : Lamps B} {d : WheelDial U p}
variable {V : Type} {E : V → V → Type} {A : Type} [GeneralizedBooleanAlgebra A]
  {μ : A → ℝ} {Ω : A}

variable (s : Scope μ Ω)

variable {s} {P : Parade E A d} {h : ℚ} (m : P.Marches μ Ω h)

private lemma send_seq {X Y Z : (wheel U p).world} (f : Mor X Y) (g : Mor Y Z) :
    s.send f ≫ₐ s.send g = s.send (f ≫ₐ g) := by
  rw [Scope.send, Scope.send, ← Fuse.map_seq]
  simp only [bipro.map_seq_map]

private abbrev lampIcon (s : Scope μ Ω) (m : P.Marches μ Ω h) :
    (s.scene P.film).Hom (s.scene P.loom) where
  app v := s.send (P.chest v).cabin.icon
  natural e := by
    erw [send_seq, send_seq]
    exact congrArg _ (m.echoes e).sq

namespace Invoice
variable {i : P.Invoice s}

private lemma route
    (e : (s.scene P.loom).Iso i.window)
    {N : ∀ v, s.Board (P.loom.obj v)} {M : ∀ v, Sb (i.window.obj v)}
    (eqn : ∀ v, (e.app v).hom.push (s.foil (N v)) = M v)
    {v w} (z : E v w)
    (pays : ∀ k, Covers s k (fun t => (P.loom.map z).push (N v t (k t)))
      (fun t => N w t (k t))) :
    (i.window.map z).push (M v) ≤ M w := by
  rw [← eqn, ← eqn, ← Mor.seq_push, ← e.natural, Mor.seq_push]
  exact Mor.push_mono _ (s.pay pays)

include m in
lemma Billed.settle [(wheel U p).U.CI] {c : Clock} {j : ℚ} (b : i.Billed c j)
    {q} (grid : c.Timed j q) (g : P.gate s) (hz : P.Horizon s q g) :
    Nonempty (g.ratio.Iso i.bill) := by
  obtain ⟨e,w⟩ := b.matches_
  let a := chain (lampIcon s m) e.hom
  have high v :
      (a.app v).push (g.hi v) ⊔ (i.ports v).lo (s.R.U.prod U) =
      (i.ports v).hi (s.R.U.prod U) := by
    rw [← (w v).1, ← (w v).2, hz.high]
    change (s.send (P.chest v).cabin.icon ≫ₐ (e.app v).hom).push _ ⊔ _ = _
    rw [Mor.seq_push, ← Mor.push_sup]
    exact congrArg _ (b.split v grid).1
  have low v :
      (a.app v).pull ((i.ports v).lo (s.R.U.prod U)) ⊓ g.hi v = g.lo v := by
    rw [← (w v).2, hz.high, hz.low]
    change (s.send (P.chest v).cabin.icon ≫ₐ (e.app v).hom).pull _ ⊓ _ = _
    rw [Mor.seq_pull, (e.app v).hom_monic.pull_push]
    exact (b.split v grid).2
  have good v := interval_clear (g.q v) (a.app v) (high v) (low v)
  let r : Display (s.annual U p) i.window := {
    ratio := i.bill
    q v := (good v).sq
    natural z := (good _).square (good _) (i.map z)
      (route e (fun v => (w v).1) z (b.high z))
      (route e (fun v => (w v).2) z (b.low z))
  }
  have hh v : r.hi v = (i.ports v).hi (s.R.U.prod U) := (good v).sq_hi
  have ll v : r.lo v = (i.ports v).lo (s.R.U.prod U) := (good v).sq_lo
  have sat : (s.annual U p).SaturatedEmbedding := light_sat ..
  obtain ⟨k,_⟩ := Display.exists_iso sat.full sat.faithful (x := g) (y := r) (u := a)
    (fun v => by rw [hh, ll]; exact high v)
    (fun v => by rw [ll]; exact low v)
  exact ⟨k⟩

end Invoice

variable (P) (s)

structure Performs (h : ℚ) (c : Clock) (i : Steps h → P.Invoice s) : Prop where
  pos : 0 < h
  time : c.Valid
  earns {v w} (e : E v w) : (P.chest v).Earns (P.chest w) (P.tape e)
  echoes {v w} (e : E v w) :
    Cabin.Echo (P.chest v).cabin (P.chest w).cabin (P.loom.map e) (P.echo e)
  billed (j : Steps h) : (i j).Billed c j

namespace Performs
variable {P s} {c : Clock} {i : Steps h → P.Invoice s}
variable [U.CI] [Chime]

lemma marches (g : P.Performs s h c i) : P.Marches μ Ω h where
  pos := g.pos
  ready v j := (g.billed j).ready v
  earns := g.earns
  echoes := g.echoes
  natural e j a :=
    have b := g.billed j
    Chime.natural ‹_› g.time j.2.1 (b.ready _) (b.ready _)
      (b.hooks _) (b.hooks _) (g.earns e) (b.high e) a
  lease {v w} e j := by
    have : (wheel U p).U.CI := ‹U.CI›
    have b k (hk : k ∈ Set.Ioc 0 (j : ℚ)) := g.billed ⟨k,hk.1,hk.2.trans j.2.2⟩
    refine Prism.lease (s := s) g.time j.2.1
      (fun k hk => ((b k hk).ready v).prism_ready.fenced)
      (fun k hk => ((b k hk).ready w).prism_ready.fenced)
      (fun k hk => ?_)
    have t := b k hk
    exact (g.echoes e).pledge
      (Chest.earned_base (t.ready _).toLive (t.ready _).toLive (g.earns e))
      (t.hooks _) (t.hooks _) (t.high e)

lemma carries [Strike] (g : P.Performs s h c i) :
    Carries s.V s.N (P.roll Ω h)
      (fun j => (i j).bill.post (s.ferry U p).back) := by
  have : (wheel U p).U.CI := ‹U.CI›
  apply g.marches.finish s (X := fun j => (i j).bill)
  intro j
  obtain ⟨q,grid⟩ := g.time.timed j.2.1
  exact ⟨q, grid.fits, (g.billed j).settle g.marches grid⟩

end Performs
end Parade
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
