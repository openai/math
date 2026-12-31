module

public import OAI.NumberTheory.Langlands.LibrettoPad
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Show
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Flags
public import OAI.NumberTheory.Langlands.SpinCost
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lip.Draft

/-!
# Mounting to play the scene
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Libretto

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {L : T.Level}
open ED
variable [SecondCountableTopology T.K] [Division]
variable {d : Type} [Fintype d]
variable [Algebra K0 B.k] [L.BenchKit] [L.Running]
open scoped BenchKit

variable (s : L.Libretto d) (P : L.Plaque s.slot)
variable {D : Set (Width d)} {S : Set L.Z} {F U : Pattern L.Z} {c : L.Z → ℝ}
variable {p q : L.CompactPt → ℝ} {δ : ℝ}

@[expose] public def scene : Scene d P.spool where
  air := P.live
  tape := s.tape
  cap := s.cap
  fix := s.u
  varEval z W := ((s.actor W).turn z).arrow

def cuff (W) : Cuff (s.slot W) := ⟨P.tag,P.g.e W,P.strict W⟩

omit [SecondCountableTopology T.K] [L.BenchKit] [L.Running] in
public lemma rank : P.spool.h.rank = s.mass := by
  exact (L.H.rank_iso (P.g.e 0)).symm

variable {s} [L.Outlook]

lemma good (h : s.Reads D) : (s.scene P).Good D where
  upper := h.tape.upper
  air := P.live_good
  tape := h.tape.pencil
  cap := h.cap.pencil
  epi := h.epi
  fix := h.u
  varEval z := h.v.sendLip (L.D.translate false z)

public lemma forecast [Division.Laws] [PencilExtension.{0}]
    {e : Type} [Fintype e] {G : Diagram e L.H.B} {W}
    (h : s.Budget D G W S c δ) : (s.scene P).Forecast D G W S c δ := by
  obtain ⟨b,d,g,⟨C,kc,rc,dc⟩,⟨T,kt,rt,dt⟩,k⟩ := h
  unfold Scene.Forecast
  rw [s.rank P]
  refine ⟨T,C,kt,kc,by rw [rc,rt],fun z hz A hA => ?_⟩
  obtain ⟨a,j,st,bound⟩ := k z hz
  have e := st.equal Outlook.valid .univ (by rw [joint_univ]; trivial) hA
  rwa [e.2,dc,dt]


variable [T.FeeLift] [B.R.Spot] [L.WindowDepth] [L.Barrack]

public lemma play (t : L.transverse.Tariff) (h : s.Runs D S F U c p q δ) :
    ∃ (Z : B.R.N) (P : L.Plaque (s.pad Z).slot),
      (L.wire Z).rank = 1 ∧
      ((s.pad Z).scene P).Play D S F U c (p - q) (-p - q) δ := by
  obtain ⟨X,hx⟩ := h.move
  obtain ⟨Ω,⟨W,w,pos,hi⟩,bot⟩ := h.sandwich
  let R := {r : ℚ // (r : ℝ) < s.mass}
  choose J hw neg low using (fun r : R => bot _ r.2)
  unfold Lip.Low at low
  choose Y lo using low
  let G : (Option R ⊕ R) → L.H.B :=
    Sum.elim (Option.elim · (s.anchor W).pit (fun i => (s.anchor (J i)).pit)) Y
  obtain ⟨Z,P,z,e,room⟩ := flag_up Outlook.valid h.slot X hx.rank G
  let d := s.pad Z
  change L.Plaque d.slot at P
  refine ⟨Z,P,z,good P (h.toReads.pad z),h.zero,
    mounted_course t X (.hard L Z) z P e hx,Ω,⟨W,w,pos,?_⟩,?_⟩
  · have ⟨j⟩ := room (.inl none)
    exact hi Z z (d.cuff P W)
      ⟨j.pull ((s.anchor W).pit_iso Z).some⟩ (fun z => P.live_strict z W)
  intro r hr
  rw [d.rank P,show d.mass = s.mass from s.mass_pad _ z] at hr
  obtain ⟨r',l,u⟩ := exists_rat_btwn hr
  let i : R := ⟨r',u⟩
  refine ⟨J i,hw i,neg i,?_⟩
  obtain ⟨j⟩ := room (.inl (some i))
  obtain ⟨K,V,g,b,lt,a⟩ := lo i Z z (d.cuff P (J i))
    ⟨j.pull ((s.anchor _).pit_iso Z).some⟩ (room (.inr i))
  exact ⟨K,V,g,b,l.trans lt,a⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Libretto
