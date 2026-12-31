module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Rehearsal
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Script.Chords
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Echo
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Tuned

/-!
# A close performance
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal

open Analysis.Langlands

@[expose] public section

open ArithmeticIntersections ED Pairing HeckeLFunctions Arith Spool
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [Division] [Algebra K0 B.k]
variable {L : T.Level} {X Y Z : L.Spool}
variable {d e : Type} [Fintype d] [Fintype e]
variable {n : ℕ}

attribute [local instance low] InnerProductSpace.complexToReal

open Forms
variable [SecondCountableTopology T.K]
variable [B.Valid] [T.Valid] [HaveHeightSpectrum]
variable [Points B.k] [Points.FramesAPI B.k] [L.CoreScores] [L.Running]


open Align

variable {K : Club L n} {a : Instrument n d X} {w : B.pool.Word}
variable {t : Tens n L.height} {ε : ℝ}

local notation "H" => house L
local notation "b" => room L n
local notation "m" => padMark L n

omit [B.Valid] [T.Valid] [HaveHeightSpectrum] [Points B.k] [Points.FramesAPI B.k] in
lemma roll_lands (R : Roll a w) : Lands a R.cut :=
  ⟨_,echo_placed R.tag,fun p c => by
    change view p (R.ink c).val = _
    rw [R.view_eq, R.ink_eq, echoMap_eq]⟩

omit [L.Running] in
lemma tune_of_close (hg : Gear K) (ha : K.Ready a) (R : Roll a w)
    {d₀ : Dial} {r z u} (hr : d₀.rel a.frame z r) (ht : Tuned _ a (accent m u) z)
    (f : Script (d → ℚ)) (hf : dist (f.tensor (accent m u)) ((m).goal t) < ε) :
    Tune t d₀ ε (R.sound f r) := by
  intro x y
  obtain ⟨Z,v,S,hz,e,hx,hy⟩ := hg.enroll R x y
  have hs := ht.pads (hg.seat ha hz).1 (a.pads_seat hz)
  refine ⟨_,_,f,v,_,_,S,_,_,_,r,hs,hr,?_,hf,hx,hy⟩
  have he : S.cut = R.cut := AlgHom.ext e
  erw [Roll.sound,he]; rfl


omit [L.Running] in
lemma lift_of_close (R : Roll a w) (f : Script (d → ℚ)) (r : Framed.Route d a.C)
    {u} (hu : Represents H b (a.frame.map R.cut) u)
    (hf : dist (f.tensor (accent m u)) ((m).goal t) < ε) :
    ∃ x, Phi.LiftOf ((H).total b) x (R.sound f r) ∧ Close L.metering t ε x := by
  let v j := u (rationalRow j)
  let x := f.total (fun j => (2:ℚ) • Square.sq ℚ (v j))
  have eq : (m).mark x = f.tensor (accent m u) := by
    simp only [x,Script.tensor,Script.total,map_sub,map_list_sum,List.map_map,
      Function.comp_def,two_smul,map_add,Marking.mark_sq]
    rfl
  refine ⟨x,?_,?_⟩
  · rw [Roll.sound,← f.song_map]
    exact f.lift_song _ _ _ v (fun _ => hu _)
  · change dist ((m).mark x) _ ≤ _
    rw [eq]; exact hf.le

lemma craft_one (hn : 0 < n) (hc : North L) (hg : Gear K) (ha : Audition K)
    (t : Tens n L.height) (d₀ : Dial) (he : 0 < ε) :
    ∃ D x, Tune t d₀ ε D ∧ Phi.LiftOf ((H).total b) x D ∧ Close L.metering t ε x := by
  obtain ⟨_,_,f,v,_,hd,he⟩ := Script.chooseScript m t he
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨d,_,_,_,r,hready,h⟩ := reaches hc hg ha v hd Set.univ_nonempty
  obtain ⟨_,a,_,z,ha,hz⟩ := hg.add hready
  obtain ⟨_,⟨R⟩⟩ := hg.showRoll ha
  obtain ⟨u,hu,pu,qu⟩ := h _ ((roll_lands R).pad hz.toPads)
  have represents : Represents H b (a.frame.map R.cut) u := by
    rw [hz.frame]; exact hu
  have tuned : Tuned _ a (accent m u) z := by
    obtain ⟨_,ht,htz⟩ := hz.parameter
    exact .fresh pu ha.1 hz.toPads hz.rank ht htz hz.fresh
  obtain ⟨s,hs⟩ := (tuned.pivots d₀).1
  have hf : dist ((f.map r).tensor (accent m u)) ((m).goal t) < ε := by
    rw [Script.map_tensor]
    exact he _ (fun j i => qu.dist_le j i trivial)
  obtain ⟨_,hl,hc⟩ := lift_of_close R _ s represents hf
  exact ⟨_,_,tune_of_close hg ha R hs tuned _ hf,hl,hc⟩

theorem crafted (hc : North L)
    (h : ∀ n, 0 < n → ∃ K : Club L n, Gear K ∧ Audition K) :
    Crafted L := by
  intro n hn t d₀ ε he
  obtain ⟨_,hg,ha⟩ := h n hn
  exact craft_one hn hc hg ha t d₀ he

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
