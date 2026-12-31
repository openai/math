module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Festival
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.AirwavesAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Wrap
public import OAI.NumberTheory.Langlands.EN.PredictionAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Supple
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Getting on air

From sufficiently many good physical broadcast geometries
to a single strong ultrapower in which we will play.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

open Analysis.Langlands
open Pitch _root_.Filter

variable {I : Type} {U : UFrame I}
variable {E : Type} [Field E] [NumberField E]

structure Venue (m : Modem E) (U : UFrame I) where
  n : ℕ
  S : Set Nat.Primes
  kit : m.Kit n S
  a : ℕ
  w : ℕ
  pos : 0 < n
  cof : S ∈ cofinite
  s : Frame U
  r : I → Radio m
  ready (i) : (r i).Ready kit w a (s i)

variable {m : Modem E}

namespace Venue
variable (v : Venue m U)

abbrev g (i) := (v.r i).g
abbrev season : Season m := ⟨v.n,v.S,v.kit.c,v.pos,v.cof⟩

lemma budget : v.s.Budget v.g := by
  refine ⟨fun i => (v.s i).M ^ v.w, ?_, ?_⟩
  · exact moderate_self.pow _
  · filter_upwards [show ∀ᶠ i in U.f, 1 ≤ (v.s i).M by growth [v.s.huge]] with i hi
    exact ⟨one_le_pow₀ hi,(v.ready i).budget⟩

def T (i) : Thermal (v.g i).S :=
  spring (v.ready i).climate (m.size (v.s i))

lemma rate (i) : (v.T i).rate = 1/m.size (v.s i) :=
  spring_rate _ _ (m.size_pos _).le


variable (u : m.Fleet v.s)

abbrev f (i) : Player m (v.g i) (v.s i) := ⟨(v.r i).b.toSongbook,u i⟩
abbrev o (i) := (v.f u i).organ (v.T i)
abbrev net (a : ∀ i, (v.o u i).Stop) : Network m v.s :=
  ⟨v.season,fun i => ⟨v.g i,v.f u i,v.T i,a i⟩⟩

lemma antenna (a : ∀ i, (v.o u i).Stop) (i) : ((v.net u a).r i).Antenna v.a :=
  ⟨_,_,_, spring_tag (v.ready i).climate _, (v.ready i).armed,
    fun z h => ⟨(v.ready i).ok.row z h,(v.ready i).ok.col z h⟩⟩

variable [EN.ReadingComparisonResults]

lemma sound (i) (big : 1024 ≤ (v.s i).M) (size : (v.s i).M^99 ≤ m.size (v.s i))
    (tiny : m.d * m.ratio (v.s i) ≤ (v.s i).M) (press : (v.f u i).Press v.S) :
    (v.o u i).Sound (v.s i) v.S := by
  have one : 1 ≤ (v.s i).M := by linarith
  exact (v.f u i).sound (v.T i) (v.rate i) big tiny
    (spring_supple _ _ big ((one_le_pow₀ one).trans size)) press


lemma exists_valid [Playback] [Blower]
    (nest : ∀ i, (v.g i).Nesting) :
    ∃ u a, (v.net u a).Valid := by
  obtain ⟨u,h⟩ := Playback.play v.kit v.s (fun i => (v.r i).b) v.pos
    (.of_forall fun i => (v.ready i).ok)
  have big : ∀ᶠ i in U.f, 1024 ≤ (v.s i).M := by growth [v.s.huge]
  have span : ∀ᶠ i in U.f, v.n + 2 ≤ (v.s i).m := by
    have : ∀ᶠ i in U.f, (v.n : ℝ) + 2 ≤ (v.s i).M := by growth [v.s.huge]
    filter_upwards [this] with i hi
    unfold Scale.M at hi
    exact_mod_cast hi
  have good : ∀ᶠ i in U.f, (v.o u i).Sound (v.s i) v.S := by
    filter_upwards [big, m.size_big v.s, m.foyer_small v.s, h] with i b s t w
    exact v.sound u i b s t w.press
  obtain ⟨a,g,n⟩ := Blower.mute v.s (v.o u)
    (.of_forall fun i => (v.ready i).sound) v.budget v.cof
    (.of_forall fun i => (v.ready i).good) good
  refine ⟨u,a,?_,.of_forall nest,v.budget,g⟩
  filter_upwards [h,big,m.size_big v.s,good,n,span] with i hi b size o ni l
  exact ⟨hi,(v.ready i).sound,(v.ready i).good,
    spring_bound _ _ (m.size_pos _).le,v.rate i,o,ni,size,b,l⟩


lemma perform [Playback] [Blower] [Winding] [Recurrence]
    {Q : Geo → Prop} {P : Payload}
    (mag : Magma Q P) (play : Concert P) (strong : U.Strong ℝ) (k : 0 < m.k)
    (all : ∀ i, Q (v.g i)) :
    ∃ t : Terrain, t.good = v.S ∧ t.N = m.period v.n ∧ Table.Loadable t m.d v.kit.c := by
  obtain ⟨u,a,vz⟩ := v.exists_valid (fun i => mag.nest (all i))
  obtain ⟨d,pos,format⟩ := mag.format
  have funded (i) : ((v.net u a).r i).Funded d := by
    intro b
    have f := format _ (all i)
    change ((v.g i).F.fee ((v.g i).box .low b)).total ≤ _
    rw [(mag.sound (all i)).fee_total (f.regular _ _)]
    exact f.energy _ _
  obtain ⟨pad,offers⟩ := Winding.wrap vz v.a d pos (.of_forall
    fun i => ⟨v.antenna u a i, funded i⟩)
  obtain ⟨sky,h,p,c⟩ := mag.plate v.s v.g strong all v.budget
  let f : Festival m v.s := ⟨v.net u a, sky, pad⟩
  have sound : f.Sound :=
    ⟨vz, k, Recurrence.hit vz, offers, strong,
      fun i => (v.ready i).sound, fun i => (v.ready i).good, h,
      ⟨d,pos,fun i => format _ (all i)⟩, c f.y vz.ground⟩
  exact play f sound p

end Venue


private lemma large (s : U.Strong ℝ) (k : ℕ) :
    ∃ f : Frame U, ∀ i, k ≤ (f i).m := by
  obtain ⟨x,hx⟩ := s.ci
  refine ⟨⟨fun i => ⟨max k (x i)⟩,huge_iff.mpr ?_⟩, fun _ => le_max_left ..⟩
  intro n
  change (n : U.H ℝ) < U.cls (fun i => ((max k (x i) : ℕ) : ℝ))
  ultra [hx.eventually (eventually_gt_atTop n)] with i hi
  exact_mod_cast lt_of_lt_of_le hi (le_max_right k _)

public theorem audition [EN.ReadingComparisonResults]
    [Playback] [Blower] [Winding] [Recurrence] (strong : U.Strong ℝ)
    {Q : Geo → Prop} {P : Payload} (mag : Magma Q P) (play : Concert P) :
    Airwaves Q := by
  intro E _ _ m k n pos S cof kit w a h
  obtain ⟨b,h⟩ := eventually_atTop.1 h
  obtain ⟨s,hs⟩ := large strong b
  choose r hr ready using (fun i => h _ (hs i))
  have c : S ∈ cofinite := cof
  let v : Venue m U := ⟨n,S,kit,a,w,pos,c,s,r,ready⟩
  exact v.perform mag play strong k hr

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
