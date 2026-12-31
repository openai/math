module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Spindle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Spool
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.GaugeTrim
import OAI.NumberTheory.Langlands.AG.Cup.Degree.Valid.Descriptor

/-!
Nominal formula via raising and port transport.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R)
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
    [ChartChow R.k] [Good (pt R.k)]
variable {a t m l n : ℕ} {X : Space R.k}

variable [ChartDimAPI R.k] [ECyAPI R.k] [CycleAPI R.k] [FlatAPI R.k]
    [EulerAPI R.k] [CarrierAPI R.k] [ChernAPI R.k] [Cup.API R.k]
    [ArenaLaws R] [TrimOrientLaws R] [AngleLaw R]
variable [S.WeightLaw] [S.ChangeLaw] [S.MeterLaw] [S.Hall] [S.River] [S.Tidy]

open Cup GD

lemma tapestry : S.Nominal := by
  constructor
  intro m l _ h X Y G H a b f p u s F P hx dx hf cx cy U w ls port d k z
  obtain ⟨l',h',pos⟩ : ∃ l' : ℕ, S.Fits l l' ∧ NeZero l' :=
    ⟨l + S.buffer + 1, ⟨by exact_mod_cast NeZero.pos l, by simp [throttle]⟩, inferInstance⟩
  obtain ⟨X',Y',f',p',i,u',j,t,s',t',e⟩ := warp_frame s h' h.le h'.le
  obtain ⟨G',F',I,cx',v⟩ := Shuttle.launch t cx (S.lowerTrimMap _)
  obtain ⟨H',P',U',cy',_⟩ := Shuttle.launch s' cx' (S.bridgeMap h')
  obtain ⟨J,g⟩ := spindle s s' t' e cx cy U w I v U'
  let a' := (R.jetDimens l : ℤ) + ls.length
  let b' := S.overhead l' + ls.length
  have d₀ : a - a' = (R.jetDimens m : ℤ) - R.jetDimens l := by omega
  have d₁ : a'-b' = R.jetDimens l - S.overhead l' := by omega
  obtain ⟨dx',cap⟩ := warp s t s' t' e (hf.rep.domain (hall_PQP _)) dx
    (b:=b) (by omega) d₁ d₀ z
  have hf' := hf.base t.flip
  have hx' := (hf'.rep.domain (hall_PQP _)).charted
  have tx' : Ticket (S.street l) (R.jetDimens l) a' G' f' (ls.map (linePull I)) := by
    refine ⟨⟨hx',hf',_,cx'⟩,dx',by simp [a'],?_⟩
    intro _ ha
    obtain ⟨x,hm,rfl⟩ := List.mem_map.mp ha
    exact spindle_port s s' t' e cx cy U w I v (port x hm)
  have ty : Ticket (S.gd l) (S.overhead l) b H p (ls.map (linePull U)) := by
    have c := (River.bridge h).base s
    refine ⟨⟨c.charted hx,hf.base s.flip,_,cy⟩, (c.dim hx (by omega)).2 dx, by simpa, ?_⟩
    simpa using port
  have sy' : Cup.Stage (S.gd l') H' p' := ⟨(River.bridge h').stays s' hx', hf'.base s'.flip, _, cy'⟩
  let y := ECy.cap ((S.bridgeOp h).base s) b z
  let x' := ECy.cap ((S.lowerTrimOrient h.le).base t) a' z
  have a₁ := (ChangeLaw.shift (S:=S) h'.le).cup
    (S.weight _).valid (S.weight _).valid t' ty sy' J (n':=b') (by omega) y
  obtain ⟨vm,q⟩ := MeterLaw.moves h'
  have a₂ := q.cup vm (S.weight _).valid s' tx' sy' U' d₁ x'
  simp only [List.map_map, Function.comp_def, g,one_mul] at a₁ a₂
  change (S.rawDegree _).cup.app _ _ _ y = _
  rw [← spool t hf dx' d₀ I, ← vm.of_probe (S.trimProbe l) (fun _ _ => rfl)
    tx'.toStage dx' tx'.port tx'.len, ← a₁, ← a₂]
  exact congrArg _ cap

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
