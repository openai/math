module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.OpenWall
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Assay
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.EnergyCrop

/-!
# Vertical statements at one column

Column = bookkeeping information on one model.
`Column.Story` is the rank & energy claim at that model.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

open AG Wall

variable {R : Roster} {S : Shape R} {A : Ordnance S}

structure Column (X : A.Rig) where
  /-- Calibrated mixed-mass data, units including factorial.
  The final target must use the *specific*, intersection-theoretic crop. -/
  C : X.farm.Crop
  σ : ℝ
  L : EPicR X.farm.special.gd

namespace Column

variable {X : A.Rig} (c : Column X)
local notation "Ht" => VDivR X.farm.param

def polar (h : Ht) := c.L - X.farm.cl h

/-- Height at measured component. -/
def level (h : Ht) (i) := A.depth * (c.C.row i).eval h

/-- `M_h`. -/
def mass (h : Ht) (i) := c.σ * c.C.load (c.polar h) i

def bill (h g : Ht) (u : ℝ) :=
  ∑ i, if u < c.level (h-g) i then c.mass h i else 0

/-- Increase of energy, via mixed intersection formula. -/
def increase (g h : Ht) := c.σ * c.C.delta A.depth c.L g h

def trigger (X : A.Rig) (h g : VDivR X.farm.param) (u : ℝ) :=
  (h - (u / A.depth) • VDivR.scalar _) - g

variable {I : Type} {Y : I → Type} {Ω : Type} [MeasurableSpace Ω]

structure Story (a : Assay Y Ω) (q : Filter I) (r : I → Reading Ω) (b : Ht → Price Y) :
    Prop where
  relative (h g) : a.Relative q r (b h) (b g)
  rank (h g) (u) : 0 ≤ u → OpenWall X (trigger X h g u) (c.polar h) →
    a.Rank q r (b h) (b g) u (c.bill h g u)
  comparison (h g) :
    (∀ i, c.level g i ≤ c.level h i) →
    OpenWall X (g-h) (c.polar g) →
    (∀ t ∈ Set.Ioc (0:ℝ) 1, OpenWall X (h-g) (c.polar (g + t • (h-g)))) →
    a.Energy q r (b g) (b h) (c.increase g h)

lemma mass_zero (i) : c.mass 0 i = c.σ * c.C.load c.L i := by
  simp [mass, polar]

lemma level_sub (h g : Ht) (i) :
    c.level (h-g) i = c.level h i - c.level g i := by simp [level,mul_sub]

lemma positive_trigger (h g : Ht) (u i) :
    0 < (c.C.row i).eval (trigger X h g u) ↔ u < c.level (h-g) i := by
  rw [trigger, map_sub, map_sub, map_smul, Parameter.Touch.eval_scalar,
    smul_eq_mul,mul_one, sub_right_comm, sub_pos, div_lt_iff₀ A.positive, level, map_sub,
    mul_comm]

lemma increase_add (hc : c.C.Honest) (f g h) :
    c.increase f g + c.increase g h = c.increase f h := by
  rw [increase,increase,increase, ← mul_add, hc.delta_trans]

variable {c} {a : Assay Y Ω} {q : Filter I} {r : I → Reading Ω} {b : VDivR X.farm.param → Price Y}

lemma Story.energy (s : c.Story a q r b) (h g : Ht)
    (order : ∀ i, c.level g i ≤ c.level h i)
    (ok : ∀ t ∈ Set.Icc (0:ℝ) 1, Admissible X (c.polar (g + t • (h-g)))) :
    a.Energy q r (b g) (b h) (c.increase g h) := by
  have lo : Admissible X (c.polar g) := by simpa using ok 0 (by simp)
  exact s.comparison h g order (lo.anywhere _) fun t ht => (ok t ⟨ht.1.le,ht.2⟩).anywhere _

lemma Story.rise (s : c.Story a q r b) (h g : Ht)
    (order : ∀ v : X.farm.param.Touch, v.eval g ≤ v.eval h)
    (ok : ∀ t ∈ Set.Ioc (0:ℝ) 1, OpenWall X (h-g) (c.polar (g + t • (h-g)))) :
    a.Energy q r (b g) (b h) (c.increase g h) :=
  s.comparison h g (fun _ => mul_le_mul_of_nonneg_left (order _) A.positive.le)
    (.seen fun v hv => ((order v).not_gt (by rwa [map_sub, sub_pos] at hv)).elim) ok

end Column
end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
