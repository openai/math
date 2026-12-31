module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Tail
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Voltage
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Pitch

/-!
# Replacing meromorphic frames up to integral left multipliers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Step

open _root_.OAI.NumberTheory.Langlands.Witt

variable {n p : ℕ} {E : Type} [Fact p.Prime]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharP K p] [PerfectRing K p]

variable {s : Step n E} {t : Tag p K} {x f : Gauge n E (MF p K)} {g : s.Edge t.mer}

omit [CompleteSpace K] in
lemma Adapts.left (h : s.Adapts t f g) (hx : x.Pole 0) : s.Adapts t (x*f) g := by
  unfold Adapts
  rw [mul_assoc]
  simpa using hx.mul h

lemma voltage_left (hx : x.Pole 0) : s.voltage t (x*f) = s.voltage t f := by
  by_cases h : s.Sound t f
  · obtain ⟨_,h⟩ := h; exact (h.left hx).voltage.trans h.voltage.symm
  rw [voltage_of_not_sound h]
  refine voltage_of_not_sound ?_
  rintro ⟨g,hg⟩
  exact h ⟨g,by simpa using hg.left hx.inv⟩

end Step

namespace Wall

namespace Dock

variable {n : ℕ} {E : Type} {G : Ground} {F : FieldOver G} {Q Q' : Osc F} {x : Gauge n E Q.MF} {b : ℝ}

def left (d : Dock n E Q) (hx : x.Pole 0) : Dock n E Q where
  len := d.len
  step := d.step
  tag := d.tag
  tail i := x * d.tail i
  lat i := by
    rw [mul_assoc]
    exact congrArg (x • ·) (d.lat i)
  last := by simpa using hx.mul d.last
  balanced i := hx.zero_balanced.mul (d.balanced i)

lemma Pole.left {d : Dock n E Q} (h : d.Pole b) (hx : x.Pole 0) : (d.left hx).Pole b :=
  fun i => by simpa [Dock.left] using hx.mul (h i)

end Dock

namespace Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F} {Q : Osc F}

namespace MerTune

open AlgebraicGeometry.Langlands

structure Rebases {C' : Scene S F} (x : C.MerTune Q) (y : C'.MerTune Q) : Prop where
  close (i) : ∃ g, y.close i = g * x.close i ∧ g.Pole 0
  tail (i) : ∃ g, y.tail i = g * x.tail i ∧ g.Pole 0

lemma Rebases.harbor {C' : Scene S F} {x : C.MerTune Q} {y : C'.MerTune Q}
    {b N} (h : x.Rebases y) (hx : x.Harbor b N) : y.Harbor b N := by
  choose g e p using h.tail
  refine ⟨hx.nonneg,fun i => by rw [e]; exact (p i).zero_balanced.mul (hx.balanced i),
    fun i => by rw [e]; simpa using (p i).mul (hx.pole i),fun i => ?_⟩
  obtain ⟨a,ea,pa⟩ := h.close i
  obtain ⟨d,hd,pd,ld⟩ := hx.dock i
  exact ⟨d.left pa,by rw [Attached,ea]; exact congrArg (a • ·) hd,pd.left pa,ld⟩

lemma Rebases.voltage {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
    {x y : C.Path A} (h : x.tune.Rebases y.tune) : y.voltage = x.voltage := by
  funext i z
  obtain ⟨g,hg,pg⟩ := h.tail i
  unfold Path.voltage MerTune.voltage Path.evalTune
  rw [tail_map,tail_map,hg,map_mul]
  exact Step.voltage_left (pg.map _ (F.eval z).mf_bound)

end MerTune
end Scene
end Wall
end OAI.NumberTheory.Langlands.LatticeModifications
