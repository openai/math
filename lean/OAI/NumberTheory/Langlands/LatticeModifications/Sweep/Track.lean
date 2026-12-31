module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Meter
public import OAI.NumberTheory.Langlands.Numeric
public import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
public import OAI.NumberTheory.Langlands.DSeries.DMapTempo
import OAI.NumberTheory.Langlands.Price.Scale
import OAI.NumberTheory.Langlands.Price.Display

/-!
# Following a price dial
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Lab DSeries

variable {X Y Z : Dial}

/-- Fares agree at all prices. -/
def Track (X Y : Dial) (v : X.C.Obj) (w : Y.C.Obj) : Prop :=
  ∀ z, (X.price z).fare v = (Y.price z).fare w

namespace Track

variable {v : X.C.Obj} {w : Y.C.Obj} {u : Z.C.Obj}

lemma refl : Track X X v v := fun _ => rfl
lemma symm (h : Track X Y v w) : Track Y X w v := fun z => (h z).symm
lemma trans (h : Track X Y v w) (k : Track Y Z w u) : Track X Z v u :=
  fun z => (h z).trans (k z)

lemma iso {v'} (i : v ≅ v') : Track X X v v' := by
  intro z
  simp [Price.fare,(X.price z).mass_iso i,(X.price z).Z_iso i,(X.price z).r_iso _ i]

lemma of_shows {f : X.C ⟶ Y.C} (d : X.Shows Y f 1) (v) : Track X Y v (f.obj v) := by
  intro z
  have R (p) : (Y.price z).r p (f.obj v) = (X.price z).r p v := by
    have := (d z).display.r p v
    simpa [(X.price z).scale_r one_pos] using this
  simp [Price.fare,(d z).mass,(d z).charge,R]

lemma mass (h : Track X Y v w) (z) : (X.price z).mass v = (Y.price z).mass w :=
  congrArg Fare.m (h z)
lemma charge (h : Track X Y v w) (z) : (X.price z).Z v = (Y.price z).Z w :=
  congrArg Fare.Z (h z)


lemma r (h : Track X Y v w) (z) (p) : (X.price z).r p v = (Y.price z).r p w :=
  congrFun (congrArg Fare.r (h z)) p

lemma ge (h : Track X Y v w) (z) (p) : (X.price z).Ge p v ↔ (Y.price z).Ge p w := by
  rw [← Price.fare_ge, ← Price.fare_ge, h z]

lemma low (h : Track X Y v w) (z) (p) : (X.price z).Low p v ↔ (Y.price z).Low p w := by
  rw [← Price.fare_low, ← Price.fare_low, h z]

end Track

lemma Meter.Clutches.of_track {X' Y' : Dial}
    {f : X.C.Obj → Y.C.Obj} {g : X'.C.Obj → Y'.C.Obj}
    {m : Meter} {a b r}
    (k : m.Clutches X' Y' g a b r)
    (h : ∀ v, ∃ w, Track X X' v w ∧ Track Y Y' (f v) (g w)) :
    m.Clutches X Y f a b r := by
  intro z δ s v
  obtain ⟨w,i,j⟩ := h v
  have q := k z δ s w
  exact ⟨fun hv => (j.ge ..).mpr (q.lower ((i.ge ..).mp hv)),
    fun hv => (j.low ..).mpr (q.upper ((i.low ..).mp hv)),
    by rw [j.mass,i.mass]; exact q.mass,
    by rw [j.charge,i.charge,i.mass]; exact q.charge⟩


open Filter Topology

variable {ι : Type}

/-- Simultaneous dial stamp. -/
def Floe (U : UFrame ι) (X : Dial) (A : ι → Dial)
    (v : X.C.Obj) (w : ∀ i, (A i).C.Obj) : Prop :=
  ∀ z, (now U _ (fun i => (A i).price z)).Stamp (X.price z) w v

variable {U : UFrame ι} {A B : ι → Dial}
    {v : X.C.Obj} {w : ∀ i, (A i).C.Obj} {u : Y.C.Obj} {t : ∀ i, (B i).C.Obj}

lemma Floe.turn (f : Floe U X A v w)
    (h : Track X Y v u)
    (k : ∀ᶠ i in U.f, Track (A i) (B i) (w i) (t i)) :
    Floe U Y B u t := by
  intro z
  obtain ⟨⟨a,b,g⟩,c,e⟩ := (f z).bulk
  refine ⟨⟨⟨a-1,b,?_⟩,c,?_⟩,?_,?_,?_⟩
  · filter_upwards [k,g] with i tr l
    have g : ((A i).price z).Ge a (w i) := fun _ h => ((A i).price z).high_mono l.1 h.le
    exact ⟨(tr.ge ..).mp g (by linarith), (tr.low z _).mp l.2⟩
  · filter_upwards [k,e] with i tr l
    exact (tr.mass z).symm.trans_le l
  · rw [← h.charge]
    exact (f z).tendsto_Z.congr' (k.mono fun _ e => e.charge z)
  · rw [← h.mass]
    exact (f z).tendsto_mass.congr' (k.mono fun _ e => e.mass z)
  · intro p
    rw [← h.r]
    exact ((f z).tendsto_r p).congr' (k.mono fun _ e => e.r z p)

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
