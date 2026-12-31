module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Osc
public import OAI.NumberTheory.Langlands.LatticeModifications.Match

/-!
# Docks

A dock attached to a meromorphic lattice connects it by finitely many
minuscule steps to an integral gauge.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

variable {n : ℕ} {E : Type} {G : Ground} {F : FieldOver G} {Q Q' : Osc F}

variable (n E Q) in
structure Dock where
  len : ℕ
  step : Fin len → Step n E
  tag : Fin len → Tag G.p F.K
  tail : Fin (len + 1) → Gauge n E Q.MF
  lat (i : Fin len) : Coset.mk Q.WB (tail i.succ) =
    Coset.mk Q.WB (tail i.castSucc * (step i).diag (Q.tag (tag i)).merZ)
  last : (tail (Fin.last len)).Pole 0
  balanced (i) : (tail i).Balanced

namespace Dock

variable (d : Dock n E Q)

def Pole (b : ℝ) := ∀ i, (d.tail i).Pole b

def start := Coset.mk Q.WB (d.tail 0)

def map (f : Osc.Hom Q Q') : Dock n E Q' where
  len := d.len
  step := d.step
  tag := d.tag
  tail i := Gauge.map f.mf (d.tail i)
  lat i := by
    have := congrArg (Coset.map f.wb f.mf f.mf_algebraMap) (d.lat i)
    rwa [Coset.map_mk, Coset.map_mk, map_mul, Step.map_diag, f.mf_tag] at this
  last := d.last.map _ f.mf_bound
  balanced i := (d.balanced i).map _ f.mf_bound

variable {d} {b : ℝ}

lemma Pole.map (h : d.Pole b) (f : Osc.Hom Q Q') : (d.map f).Pole b :=
  fun i => (h i).map _ f.mf_bound

def nil (x : Gauge n E Q.Frame) : Dock n E Q where
  len := 0
  step := Fin.elim0
  tag := Fin.elim0
  tail _ := Gauge.map Witt.MF.of x
  lat i := i.elim0
  last := Gauge.pole_mf_of _
  balanced _ := (Gauge.pole_mf_of _).zero_balanced

lemma pole_nil (x : Gauge n E Q.Frame) : (nil x).Pole 0 := fun _ => Gauge.pole_mf_of _

end Dock
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
