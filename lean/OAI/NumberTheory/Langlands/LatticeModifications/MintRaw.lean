module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Spool
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Darning.Needle
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Marks.Song
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeScene
public import OAI.NumberTheory.Langlands.LatticeModifications.HarnessSeat
public import OAI.NumberTheory.Langlands.LatticeModifications.ClassicalPilot
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Point
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Field

/-!
# Ordinary raw mint

Darning needles on a unary geometric rig ⇒ prices fully coupled to
physical frames. The prices use through needles (strict pilot-data
truncation); we can choose poses after requesting weave or inspection.
Physical units, through any depth supported both by the inspection
and by tag agreement.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

variable {R : Roster} (T : Wall.Shape R)

open Classical in
/-- Width envelope of a desk. Signed convention as in widthPrice. -/
def deskMask (i : R.I) {k} (d : (T.profile i).Desk k) : T.Panel → ℝ :=
  T.signed ((T.profile i).sticker R.p (fun j => Pi.single ⟨i,j⟩ 1) d)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crochet

open Wall AG FieldSetup

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

/-- Uniform sales thickness including one extra jump. -/
def sleeve (S : FieldSetup F) := 3 * Fintype.card S.Leg + 4

structure Deal (l : S.Scope p) (D b ℓ : ℕ) : Prop where
  pos : 0 < D
  perm : (l.perm : Equiv.Perm S.Emb)^D = 1
  breadth : D * sleeve S + 5 ≤ b
  pow : 4 * (2*b+1) < p.val ^ D
  level : 4 * (D * sleeve S) + 5 ≤ ℓ

lemma Deal.first {D b ℓ} (h : Deal l D b ℓ) : 1 ≤ ℓ := by have := h.level; omega

variable {a : S.QuakeShape}

/-- Viability tests on every appearing song. -/
def Tuneful {M : Marks a} {b} (sig : M.Song b) : Prop :=
  ∀ x, (sig x).High ∧ (sig x).index = 0 ∧
    ((sig x).score [] (Hasse.Sig.mid b) = 0 → (sig x).Terminal)

variable {T : Shape (l.roster Unit)} {O : Layer T}

def ReadyTags (C : Scene T l.field) (t : ℝ) : Prop :=
  ∀ j, (C.tag j).α - p.val ∈ Tags.integralDepth p _ t

/-- A frame offer through inspection depth d on one side. Costs f
and d are both in physical units already. -/
def Played (M : Marks a) (D : ℕ) (s : M.Side)
    {h : Neutral l.perm (a.profile s).word} {C : Scene (a.one s h) l.field}
    (y : C.Framed) {b} (sig : M.Song b) (f : M.Atom → ℝ) (d : ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 d, ReadyTags C t →
    ∀ k w, S.Receipt D t
      ((y ()).bank ((a.profile s).seat w)) (sig (M.usual s k w)) (f (M.usual s k w))

abbrev Album (X : Farm O) (M : Marks a) (b : ℕ) :=
  Spool X M.Atom (fun x => S.Call b x.1)

structure Walkup (X : Farm O) : Prop where
  chart : Charted X.space
  sp : Charted X.special.space
  arr : Charted X.special.gd.arr

set_option backward.isDefEq.respectTransparency.types false in
/-- Raw, fully coupled songs for at most two ordinary needle sides.
A context can include both sides, or just one. -/
class MintRaw (l : S.Scope p) : Prop where
  single {a : S.QuakeShape} {T : Shape (l.roster Unit)} {O : Layer T} {X : Farm O}
      {D b ℓ : ℕ}
      (walk : Walkup X) (ss : Finset Bool) (deal : Deal l D b ℓ)
      (h : ∀ s : ↥ss, Neutral l.perm (a.profile s).word)
      (n : ∀ s : ↥ss, Darning X (a.one s (h s)) ℓ)
      {H : ∀ s : ↥ss, ((a.one s (h s)).Panel → ℝ) → EPicR X.special.gd}
      (valid : ∀ s, (n s).Valid (H s)) :
    let M := Marks.single a ss
    ∃ u : Album X M b, u.Valid ∧ (∀ sig ∈ u.songs, Tuneful (M := M) sig) ∧
      (∀ s k w, u.horiz (M.usual s k w) =
        H s ((a.one s (h s)).deskMask () ((a.profile s).seat w))) ∧
      ∀ {r} (hr : 0 < r) (x : X.space l.field.ring)
        {C : ∀ s : ↥ss, Scene (a.one s (h s)) l.field}
        (y : ∀ s, (C s).Framed), (∀ s, (n s).Through x (y s).pilot.data) →
        ∀ hx hz,
          u.asks ⟨l.field.valEnv hr,x,hx,hz⟩
            (fun sig f d => ∀ s, Played M D s (y s) sig (r • f) (r*d))

set_option backward.isDefEq.respectTransparency.types false in
lemma MintRaw.left [MintRaw l] {X : Farm O} {D b ℓ}
    {h : Neutral l.perm (a.profile false).word}
    {n : Darning X (a.one false h) ℓ} {H} (valid : n.Valid H)
    (walk : Walkup X) (deal : Deal l D b ℓ) :
    let M := Marks.left a
    let s : M.Side := ⟨false,Finset.mem_singleton_self _⟩
    ∃ u : Album X M b, u.Valid ∧ (∀ sig ∈ u.songs, Tuneful (M := M) sig) ∧
      (∀ k w, u.horiz (M.usual s k w) =
        H ((a.one false h).deskMask () ((a.profile false).seat w))) ∧
      ∀ {r} (hr : 0 < r) (x : X.space l.field.ring)
        {C : Scene (a.one false h) l.field} (y : C.Framed), n.Through x y.pilot.data →
        ∀ hx hz,
          u.asks ⟨l.field.valEnv hr,x,hx,hz⟩
            (fun sig f d => Played M D s y sig (r • f) (r*d)) := by
  intro M s
  have e (v : M.Side) : s = v := Subtype.ext (Finset.mem_singleton.mp v.prop).symm
  have h' (v : M.Side) : Neutral l.perm (a.profile v).word := by rw [← e v]; exact h
  let n' : ∀ v : M.Side, Darning X (a.one v (h' v)) ℓ :=
    fun v => (e v).rec n
  let H' : ∀ v : M.Side, ((a.one v (h' v)).Panel → ℝ) → EPicR X.special.gd :=
    fun v => (e v).rec H
  have hv (v) : (n' v).Valid (H' v) := by rw [← e v]; exact valid
  obtain ⟨u,hu,hs,hh,ha⟩ := MintRaw.single walk {false} deal h' n' hv
  refine ⟨u,hu,hs,hh s,?_⟩
  intro _ hr x C y hy _ _
  let C' : ∀ v : M.Side, Scene (a.one v (h' v)) l.field := fun v => (e v).rec C
  let y' : ∀ v, (C' v).Framed := fun v => (e v).rec y
  refine hu.mono (ha hr x y' ?_ _ _) (fun _ _ _ _ _ h => h s)
  intro v
  rw [← e v]
  exact hy

end OAI.NumberTheory.Langlands.LatticeModifications.Crochet
