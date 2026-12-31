module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wind
import OAI.NumberTheory.Langlands.LatticeModifications.StepBoost

/-! # Window amplification -/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Bench.Setting.Watts

open scoped Ac
variable {I : Type} {U : UFrame I} {B : I → Bench} {s : Setting U B}
    (w : s.Watts) (i : I)

local notation "T" => Eye.Power.T (w i)
local notation "π" => fiber U B i

@[instance_reducible]
def turn : ActionA (s.H i).C (thread U B) where
  obj x a := T x (π a)
  map f g := (T).map f ((π).map g)
  map_aid x a := (T).map_aid x (π a)
  map_seq f g h k := (T).map_seq f g ((π).map h) ((π).map k)
  add_map f g h := (T).add_map f g ((π).map h)
  map_add f g h := (T).map_add f ((π).map g) ((π).map h)
  assoc x a b := (T).assoc x (π a) (π b)
  unit x := (T).unit x
  assoc_nat f g h := (T).assoc_nat f ((π).map g) ((π).map h)
  unit_nat f := (T).unit_nat f

lemma steady (h : w.Coherent) : (w.turn i).Coherent where
  pentagon x a b c := (h i).pentagon x (π a) (π b) (π c)
  triangle x a := (h i).triangle x (π a)

def cycle : Seasons U s.H (thread U B) where
  t := w.turn
  rate i a := (B i).rank (a.1 i)
  weight := Thread.wt
  scales i a := (w i).scales (a.1 i)
  tendsto := Thread.tendsto

lemma spin [Serre.Available.{0}] : w.stage = w.cycle.stage := rfl

end Bench.Setting.Watts

public theorem wind_law : WindLaw where
  metal w h := by
    obtain ⟨p,b⟩ := w.cycle.boost (fun i => w.steady i h)
    exact ⟨p,b.up,b.H0 (Heart.stepTails ..),b.factor⟩

end OAI.NumberTheory.Langlands.LatticeModifications
