module

public import OAI.NumberTheory.RankCircuits.Virtual.InstallSensor

/-!
# A finite slab test suffices to copy a bit
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]


variable {K : Type} [Field K] {v : K →+* L}

lemma bit_band {d ε : ℝ} (hd : 0 < d) (he : 0 < ε) :
    ∃ i : Band, 2*ε ≤ i.a*d ∧ 2*d * Real.log ((2*i.a+i.b)/(i.a+i.b)) ≤ ε := by
  let a := 2*ε/d
  let b := a+2*d*a/ε
  have pa : 0 < a := by cash
  have ab : a < b := by cash
  refine ⟨⟨a,b,pa,ab⟩,show 2*ε ≤ a*d by cash, ?_⟩
  change 2*d * Real.log ((2*a+b)/(a+b)) ≤ ε
  have u := Real.log_le_sub_one_of_pos (show 0 < (2*a+b)/(a+b) by cash -zeta)
  have h : (b-a)*ε = 2*d*a := by dsimp only [b]; cash -zeta
  cash -zeta

abbrev bitWord (S : Scene) (L : Type) [NormedField L] {α : Type} (z : α → Bool) : Word S L α :=
  .leaf (fun j => if z j then 1 else 0)

def Quiet (F : Frame S) (d ε : ℝ) (T : Finset Band) {α : Type}
    (N : Word S L α → ℝ) (z : α → Bool) :=
  ∀ j ∈ T, N ((bitWord S L z).cut F (F.slab j) (F.slab_cell j)) ≤ exp (ε-d*j.a)

lemma copy_bit (I : Integral v) (F : Frame S) (d ε : ℝ) (hd : 0 < d) (he : 0 < ε) :
    ∃ T, ∀ {α : Type} [Finite α] [Nonempty α] (W : World S v α)
      {x : ℝ} {z : α → Bool}, W.c.Holds (S.core x) z →
      Quiet F d ε T (W.profile x) z →
      W.eng.cost (W.c + Config.record (S.core (x+d)) z) W.tape ≤ W.eng.cost W.c W.tape + ε := by
  obtain ⟨i,ia,fee⟩ := bit_band hd he
  obtain ⟨T,m⟩ := mesh F i (div_pos he hd)
  refine ⟨T, ?_⟩
  intro α _ _ W x z hz q
  let b : Sensor K α := ⟨i,fun j => if z j then 1 else 0,x,d⟩
  have hx : Interior b x := by simp [Interior,Sensor.plus,Sensor.minus,b,hd]
  have hr : W.c.Holds (S.core x) b.read := hz.comp (fun o => if o then 1 else 0)
  suffices known : W.Known b x F by
    apply (W.eng.bit W.good z i x d hd).trans
    exact add_le_add (World.install_sensor I hx hr known).le (EReal.coe_le_coe fee)
  have bit : readWord S v b = bitWord S L z := by
    apply congrArg Word.leaf; funext j; cases e : z j <;> simp [readVal,b,e]
  unfold World.Known
  rw [show b.lo x = i.a by simp [Sensor.lo,b,Sensor.plus,hd.ne'],
      show b.hi x = i.b by simp [Sensor.hi,b,Sensor.minus,hd.ne'],bit]
  apply to_slabs
  apply via_mesh_slab (W.realistic x) m
  intro j hj
  refine ⟨d*j.a-ε,fun r hr => ?_,by simpa using q j hj⟩
  apply (min_le_left ..).trans
  simp only [Sensor.plus,b]
  cash [hr.2,(m.tiny j hj).2.2]

end OAI.NumberTheory.RankCircuits.Virtual
