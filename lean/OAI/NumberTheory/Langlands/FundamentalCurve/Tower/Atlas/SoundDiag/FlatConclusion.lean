module

public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagFlat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.SoundBook
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.RopeApprox
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.Touch.CrossBook
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.VerticalBook
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadLights

/-! Deriving all the flat and packet formulas from SoundBook. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open Filter ArithmeticIntersections Arith
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {y : J}
    {X Y : B.R.N}
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal

variable [ActiveWindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]

namespace Atlas
variable {A : T.Atlas} [A.Valid]
    {w u : NNReal} {f : Profile T.K} {i : J}
open Ledger WireSys

variable [HaveDiagLength] {p : WinRead (T.prod J)}

def SoundDiag (A : T.Atlas) [A.Valid] (y : J) : Prop :=
  ∀ (i : J), i ≠ y → ∀ z d, SoundBook (A.page y y) (T.diagRead y i z d).sp

namespace SoundDiag
variable (s : A.SoundDiag y)
include s

omit [ActiveWindowCore] in
private theorem touch (h : i ≠ y) (z) :
    A.Touch y i z (T.diagRead y i z) (T.residue y i z) where
  toTangent := (T.diagLaws h).tangent z
  axis := (T.diagLaws h).residue_axis z
  sound := s i h z

private theorem b (i) : Book i (A.page y i) := by
  by_cases h : i = y
  · subst i; exact A.vertical_book y
  exact (s.touch h 1).valid.book

private theorem sound (hp : T.AtDiag y p) (i) :
    SoundBook (A.page y i) p.sp := by
  obtain ⟨k,z,d,hk,_,e⟩ := hp
  refine SoundBook.same ?_ e.symm
  by_cases h : i = y
  · subst i; exact s k hk z d
  exact .of_clear (s.b i) ((s.touch h z).clear) (((T.diagLaws hk).tangent z).lights d)

theorem formulas (hp : T.AtDiag y p) : A.DiagFormulas y p := by
  have v := s.sound hp
  obtain ⟨k,z,d,hk,g,e⟩ := hp
  have law := T.diagLaws hk
  have t := law.tangent z
  have light (H) (l : (T.diagRead y k z d).Lights H) : p.Lights H :=
    g.lights (fun hx hy => (e.dist_sp ..).trans (l.dist_sp (t.good d) hx hy))
  let q₀ : Nat.Primes := ⟨2,Nat.prime_two⟩
  exact {
    horiz := light _ (t.lights d)
    vert := light _ (law.lights z d)
    pre i _ _ _ hf hu q _ x := (v i).travels _ q hf hu x
    fills i _ _ f hf hu q X :=
      Page.Travels.fills (σ := g.obs) ((v i).travels f q) ((s.b i).holds f) hf hu X
    generated i _ _ hf _ _ _ hx hw := (v i).renders _ hf hx hw
    grade i _ _ _ hab hb _ x := (v i).grade g.obs (s.b i) hab hb x
    cross i i' _ f f' hf hf' h _ x :=
      Page.cross g ((s.b i).holds f) ((s.b i').holds f')
        ((v i).renders _) ((v i').renders _) ((v i).travels _ q₀) ((v i').travels _ q₀)
        (h.mono fun u h => by rw [(s.b i).kernel,(s.b i').kernel]; exact h)
        hf hf' x
  }

variable {H : Subgroup T.K}

private theorem flat (l : Rung T y H) (x : (T.prod J).pred X) :
    T.DiagFlat y (l.merge A x) :=
  ⟨fun _ hp => l.flat A (s.sound hp y) x,
   fun _ h z => l.flat A (s.touch h z).sound_res x⟩

theorem dense : FlatDense (T.const y) (T.axis y).range (T.DiagFlat y) :=
  A.flatDense_of_rungs (fun _ _ => s.flat _)

theorem ladders (H : Subgroup T.K) : T.Ladders y H := by
  let climb (l : Rung T y H) : T.Ladder y H := {
    Q := l.Q A
    pos := l.mass_pos A
    W := (A.ledger y).T l.u
    rad := l.rad A
    split := l.split A
    K := l.K A
    comp := l.compl A (.id _) ⟨fun f => ((s.b y).holds f).generated,(s.b y).travels⟩
    comp_sp p hp := by
      obtain v := s.sound hp y
      obtain ⟨_,_,_,_,g,_⟩ := hp
      exact l.compl A g.obs v
    comp_residue i hi z := l.compl A (s.touch hi z).toTangent.obs (s.touch hi z).sound_res
    left := l.left A
    left_mem := l.left_mem A
    K_mem := l.K_mem A
    mono _ := l.left_mono A
    passive hv _ x := l.left_passive A hv x
    invariance := l.invariance A
    diagFlat := s.flat l
  }
  obtain ⟨r⟩ := rope T y H
  exact ⟨fun n => climb (r.rung n), fun x hx _ he => r.approx A x hx he⟩

end SoundDiag
end Atlas
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
