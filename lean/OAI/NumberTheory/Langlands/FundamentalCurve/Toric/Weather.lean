module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Coil
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Azimuth.Bins

/-!
# Constructing a coil
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link BS
open scoped Ac Reg

variable {R : Arith} [Compatible R] {T : Press R}
variable {G : Type} [CommGroup G]
variable {U V A B C D : Type} {W X Y Z : Reg R}
variable {s : Spin} {H : Axes R}
variable {m n k : ℕ}

def musicBits (m : ℕ) := m - m/10^16
lemma musicBits_le (m : ℕ) : musicBits m ≤ m := Nat.sub_le ..

structure Weather (i : Ink T) (m : ℕ) (l : Pen) : Prop where
  big : bigDial ≤ m
  rate : i.w = pingRate m
  cap : l.cap = 1
  mesh : l.mesh ≤ 0.000001

namespace Inlet
open ArithmeticIntersections.Toric (DyadRoot)

variable (u : Inlet H k)

def orient (j : u.I) : Azimuth k := ⟨u.pos j, u.inj j⟩

open Classical in
def coil (m : ℕ) (l : Pen) : Coil u (Fin (2^musicBits m)) where
  pen := l
  label j x := if h : x ∈ DyadRoot.grid k then (u.orient j).bin _ ⟨x,h⟩ else 0

variable (l : Pen) (i : Ink T)

lemma label_eq (j : u.I) (h : m ≤ n) (e : n ≤ k) (x : Loop n) :
    (u.coil m l).label j x.1 = ((u.orient j).sub e).bin (musicBits m) x := by
  rw [← (u.orient j).bin_inc e ((musicBits_le m).trans h)]
  have hx : x.val ∈ DyadRoot.grid k := (Loop.inc e x).property
  simp only [coil,dite_eq_left hx]
  rfl

lemma sound_eq (j : u.I) (h : m ≤ n) (e : n ≤ k) :
    (u.coil m l).sound i n j =
      i.scan (stampLoop T n) (((u.orient j).sub e).bin (musicBits m)) l := by
  simp only [Coil.sound, u.label_eq l j h e]
  rfl

lemma sound_end (j : u.I) (h : m ≤ k) :
    (u.coil m l).sound i k j =
      i.scan (stampLoop T k) ((u.orient j).bin (musicBits m)) l :=
  u.sound_eq l i j h le_rfl

lemma beat_eq (j : u.I) (h : m ≤ n) (e : n < k) (z : Loop (n+1)) :
    (u.coil m l).beat i z j =
      i.scan (stampPair T n) (fun x => ((u.orient j).sub e).bin (musicBits m) (z.bit x)) l := by
  simp only [Coil.beat, u.label_eq l j (h.trans n.le_succ) e]
  rfl

lemma inhabited : Nonempty u.I := by
  by_contra! h
  have := u.sum
  simp at this

end Inlet
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
