module

public import OAI.NumberTheory.Langlands.Staging
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Volley
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.CheapVia

/-!
# Repeating shots
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Shot

open Supply Travel Emission _root_.CategoryTheory Filter Topology
open scoped Ac

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {S : Script} {q : Film l K S}
variable {s : ℕ → ℕ} {c F : Face} {T : J → Terrain l y} {W : J → ℝ}
  {d : q.Dials} {γ : TempoBand (stage V)}

variable [Serre.Available.{0}] {D : Depot K}
  {R : Theme I} {x : Years K R} {e : x.Buttons} {β : TempoBand U} {A : R.Patch}
  {b : U.Branch (stage V)} {k : Shift x b (q.finalYears W)} {a : ℝ}
  {i : R.Pad U}

lemma valid (h : q.Shot e d s c F T W k i a) : (finalTempo V).Valid :=
  let ⟨γ,w⟩ := h.delivers.wall
  γ.valid w.fits.in_time

open Lab
variable [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [BookLaw]

lemma reindex {I' J' : Type} {U' : UFrame I'} {V' : UFrame J'}
    {f : U'.Reindex U} {r : V'.Reindex V} {b' : U'.Branch (stage V')}
    {k' : Shift (x.pull f) b' (q.finalYears (W ∘ r))}
    {t : Tempo U'} {a' : ℝ}
    (l : D.Law) (h : q.Shot e d s c F T W k i a)
    (sync : i.tempo.Sync f t)
    (feed : k.Feeds f (stageMap r) k')
    (h' : q.Shot (e.pull f) d s c F (T ∘ r) (W ∘ r) k' (i.piece f t) a') :
    CommSq (q.direct D c F T W k i) (D.echo x f c i.data)
      ((q.collection D V c F T W).bup.send
        (q.collection D V' c F (T ∘ r) (W ∘ r)).bup r (fun _ => 𝟙 _))
      (q.direct D c F (T ∘ r) (W ∘ r) k' (i.piece f t)) := by
  constructor
  have sq := Shift.Fires.piece (r := r) (z := fun _ => .id frame) l h sync feed
    (stage_sync r h.valid h'.valid) h'
  refine Eq.trans (congrArg (q.direct _ _ _ _ _ _ _ ≫ ·) ?_) sq
  exact (Catalog.CheapVia.reindex (h.choir.stock l) r).eq
    ((r.tendsto.eventually h.choir.rows).mono fun _ t => (l.replay.id t).symm)

lemma samples {L : Type} {X : UFrame L} {I' J' : L → Type}
    {U' : ∀ h, UFrame (I' h)} {V' : ∀ h, UFrame (J' h)}
    {f : (X.bind U').Reindex U} {r : (X.bind V').Reindex V}
    {b' : ∀ h, (U' h).Branch (stage (V' h))}
    {k' : ∀ h, Shift (x.pull (f.piece h)) (b' h) (q.finalYears (W ∘ r.piece h))}
    {t : ∀ h, Tempo (U' h)} {a' : L → ℝ}
    (l : D.Law) (h : q.Shot e d s c F T W k i a)
    (ci : X.CI) (bij₀ : Function.Bijective f) (bij : Function.Bijective r) (pos : PosRate X a')
    (sync : ∀ᶠ h in X.f, i.tempo.Sync (f.piece h) (t h))
    (feed : ∀ᶠ h in X.f, k.Feeds (f.piece h) (stageMap (r.piece h)) (k' h))
    (rows : ∀ᶠ h in X.f,
      q.Shot (e.pull (f.piece h)) d s c F (T ∘ r.piece h) (W ∘ r.piece h)
        (k' h) (i.piece (f.piece h) (t h)) (a' h)) :
    let stack : Stack X V' V (orth c) := ⟨r,(q.collection D V c F T W).A⟩
    Slab X (D.crowd x f c i.data).A stack.nested.A (q.direct D c F T W k i)
      (D.scan x f c i.data) stack.split
      (fun h => q.direct D c F (T ∘ r.piece h) (W ∘ r.piece h) (k' h)
        (i.piece (f.piece h) (t h))) :=
  Shift.Fires.pieces (r := r) l h ci bij₀ pos sync (stageSample_bijective bij)
    (rows.mono fun u t => stage_sync (r.piece u) h.valid t.valid) feed rows

end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Shot
