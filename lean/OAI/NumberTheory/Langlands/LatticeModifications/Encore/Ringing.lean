module
public import OAI.NumberTheory.Langlands.LatticeModifications.Encore.API
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
import OAI.NumberTheory.Langlands.LatticeModifications.Encore.Swell
import OAI.NumberTheory.Langlands.LatticeModifications.Encore.Dynamics
import OAI.NumberTheory.Langlands.LatticeModifications.Carnival
import OAI.NumberTheory.Langlands.Troupe

/-! # Encore issuance -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Encore
open PIT DG Filter
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
    [Serre.Available.{0}] {A : Ac.{0}} [Tensor A]
    {F : Folio M D ι} {L : Lab ι} {m : Seal.Mode}
    (q : F.Prompt L m A) (e : Performance (F.venue L m).C A)
    (k : q.Cue e.action)

variable {q}

private lemma supply (p : q.Valid)
    {x y} (h : q.c.rank x = q.c.rank y) :
    ∃ w : Pack q x y, Fresh w := by
  have bank : F.room.Bank F.base := (F.U.store_bank ..).mpr p.op.bank
  have get r : ∃ i : IsoA (q.c.F x) (q.c.F y), F.room.Tiny r →
      q.c.vault.holds (F.base \ r) i.hom ∧ q.c.vault.holds (F.base \ r) i.inv := by
    by_cases t : F.room.Tiny r
    · exact (p.good.clear.deep.iso (bank.sdiff t) h).imp fun _ a _ => a
    exact (p.good.clear.deep.iso bank h).imp fun _ _ s => (t s).elim
  choose i hi using get
  exact ⟨i,F.room.eventually_tiny.mono hi⟩

private lemma access (v : (F.venue L m).Revel q.c.rank e) (z) :
    (F.scene L).Inner m (e.actor z) := by
  obtain ⟨_,hz⟩ := Scene.tube_nonempty L
  have f := v.factor z hz
  rcases f.nonneg.eq_or_lt with a | a
  · erw [← a,Price.Factor.zero] at f
    exact .inr f
  · exact .inl ⟨_,fun _ g => Price.Factor.mk_shows (v.factor z g) a⟩

variable [CanvasLaw]

private lemma ringing {n} (ci : F.U.CI) (g : F.studio.Valid L n)
    (p : k.Plays) (j : k.Jitter) (v : (F.venue L m).Revel q.c.rank e) :
    Heard e k := by
  have h : (F.scene L).Acoustic m := g.acoustic m
  have a := access e (q := q) v
  let μ := F.room.stageMist
  have c : CountableInterFilter F.room.tails := μ.inter
  refine ⟨p,coherent e h a, fun t => coherent (e.restrict t) h (fun z => a (t z)),
    c,supply p.toValid,?_⟩
  intro x y w hw
  obtain ⟨u,t,b⟩ := j w hw
  obtain ⟨z,d,f⟩ := swell μ h e a x y (fun r i => u r (F.X L m i)) (fun _ => t _)
  refine ⟨z,d,hw,fun i => ((f i).and (b i)).mono ?_⟩
  rintro r ⟨l,t⟩
  change k.Sees _ _ (z r (F.X _ _ i)).hom
  change (z r (F.X L m i)).hom = _ at l
  rw [l]
  exact t

omit [Serre.Available] in
public theorem api : API where
  heard e k := ringing e k

end OAI.NumberTheory.Langlands.LatticeModifications.Encore
