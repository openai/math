module

public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Visitor.Fire
public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Chime
public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Range
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.Repeats

/-!
# A lookout using the far diagonal layer
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Twilight

open FieldSetup Supply _root_.Filter
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}

open ArithmeticIntersections Arith FundamentalCurve ArithmeticShtukas GlobalLanglandsGroup Dawnfold Dusk
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {W : Palace S} {T : Tower W.B} [T.ProductLaws]
  [LevelPolicy T.K]
variable {a : Watch W T}

variable [W.B.Valid] [T.Valid] [SecondCountableTopology T.K] [HaveDiagFlat] [HasPicard T.K]

local notation "L" => level W T
local notation "G" => gal W T
local notation "P" => pit W T

namespace Visitor

variable (v : Visitor W T) (r : v.Tape)

abbrev Line := Telescope (v.mic r) W.gears (Bolt.knurl L)

variable {v r}

abbrev slip (t : v.Line r) : Slip (B := W.bg) ((L).FarWire G) v.d.o where
  sight k := ((Bolt.knurl L).cast r.F r.still k).comp ((L).farEmb G).spec
  crossing := ⟨fun x => t.cross.rel ((L).farEmb G x)⟩

lemma Plays.aligns (h : v.Plays a r) (t : v.Line r) (s : Style S) :
    (slip t).Aligns ((L).farTie G) (v.pier a).turn where
  valid := Mission.valid_through (x := t.mission s 0) t.valid ((L).farEmb G)
  shows x := t.shows _
  zero x := by
    change r.still ((yoke.fold L (r.F ^ 0)).sp ((L).farEmb G x)) =
      (a.sheet v.d.donor).still
        (T.D.action.act v.z ((G).unarySub.incl (((L).farTie G).sp x)))
    rw [zpow_zero, h.still, (L).incl_farTie]

end Visitor

variable {D : Type} {z : D → Visitor W T} {r : ∀ d, (z d).Tape}

abbrev harp (a : Watch W T) (t : ∀ d, (z d).Line (r d)) :
    Lookout (fun d => (z d).pier a) where
  W := (L).FarWire G
  tuner := W.f.tuner
  ban := ban S
  tie := (L).farTie G
  slip d := Visitor.slip (t d)

variable [VelocityKit.{0}] (t : ∀ d, (z d).Line (r d))

lemma harp_drives (s : Style S) (d : D)
    (h : (z d).Plays a (r d)) (fire : (z d).Fire (r d))
    (ready : s.Ready (z d).l) :
    ((harp a t).view s).Drives ((harp a t).row d) := by
  obtain ⟨_,_,src,ad,warm⟩ := fire s.a
  exact ⟨ready, h.aligns (t d) s, _,_,src,ad,fun x => warm ((L).farEmb G x)⟩

variable [HaveBridge] [S.InstrumentLaw] [HaveKinematics]
  [RankQuotients.{0}] [T.SecantLaws] (A : T.Atlas) [A.Valid]

include A in
lemma harp_ok
    (h : ∀ d, (z d).Plays a (r d)) (fire : ∀ d, (z d).Fire (r d))
    (rcp : (P).Reception W.gears (Set.range fun d => (z d).mic (r d))
      W.f.tuner ((L).farEmb G)) :
    (harp a t).Ok where
  repeats _ _ _ _ hx := .quilted ((L).farTie_repeats G A hx)
  drives s d := harp_drives t s d (h d) (fire d)
  sees s f x := by
    obtain ⟨D,c,hc⟩ := chime rcp ⟨1, by simp, by simp⟩ s f x
    refine ⟨c, fun d hr sh =>
      ⟨harp_drives t s d (h d) (fire d) hr, sh.clear, D, ?_⟩⟩
    exact hc ((z d).mic (r d)) ⟨d,rfl⟩ (z d).d.eligible (t d) hr sh

end OAI.NumberTheory.Langlands.LatticeModifications.Twilight
