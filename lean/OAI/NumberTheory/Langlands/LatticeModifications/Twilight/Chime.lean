module

public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Octave
public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Telescope
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit.MaxLaw

/-!
# One annual sensor on short styles; a consequence of Pit reception

Speaker choice is independent of microphone.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Twilight

open FieldSetup Supply _root_.Filter
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}

open FundamentalCurve ArithmeticShtukas Dawnfold
variable [GenericKit.{0}] [VelocityKit.{0}]
  {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws] {L : T.Lock}
  {K : LabelKit} {R : RateAtlas K} {P : Pit S L R}
  {W : WireSys B.R.N}

private def blankSpeaker {B0 : Backdrop} (W : WireSys B0.N) (f : Face) (t) : Speaker S B0 W f t where
  raw _ _ _ := ⊥
  heat _ _ := ⊥
  token _ _ := ⊥

variable [HaveBridge] [S.InstrumentLaw] [HaveKinematics]

theorem chime {gear E t} {i : W.Emb (L.prod (Option Unit))}
    (rcp : P.Reception gear E t i) (rep : P.rep 1 1)
    (s : Style S) (f : Face) (x : Col → S.clock.Color) :
    ∃ (D : ℝ) (c : S.Ink → Anchor.Cradle.auxShape S →
        Speaker S (P.backdrop gear) W f t),
      ∀ d ∈ E, ∀ [Subsingleton (Eval d.C)], d.p ∉ P.ban →
       ∀ {b : Bolt L} (tel : Telescope d gear b),
        ∀ hr : s.Ready d.scope, s.Short d.p f x →
        ∀ h, S.Writable P.ban h → ∀ A,
          let m := (tel.mission s x).through i
          (c h A).Plays m (m.center (f := f) (o := d.outpost gear)
              (l := d.scope) hr.nest ((s.rig d.scope Unit).label s.maple () h) A) D := by
  by_cases hs : s.maple.OK ∧ s.maple.Still f (fun c => S.dial (x c))
  · obtain ⟨D,hr⟩ := rcp
    choose c hc using fun A => hr hs.1 hs.2 (octave x A) (octave_step A)
    refine ⟨D, fun h A => c A h, ?_⟩
    intro d hd _ fresh b tel ready short h wr A
    apply hc A d hd (tel.meets short fresh rep) ready.nest h wr _ A
    · exact fun _ => .of_forall fun _ => rfl
    · exact fun _ _ => .of_forall fun _ => short.octave_reads ready ..
  · refine ⟨0, fun _ _ => blankSpeaker (B0 := P.backdrop gear) W f t, ?_⟩
    intro d hd _ fresh b tel ready short
    exact (hs ⟨ready.ok, (short.barometer d.scope).still⟩).elim

end OAI.NumberTheory.Langlands.LatticeModifications.Twilight
