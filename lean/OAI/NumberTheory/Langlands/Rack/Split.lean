module

public import OAI.NumberTheory.Langlands.Rack.Ark
public import OAI.NumberTheory.Langlands.Rack.Transfer

/-!
# Exact positive-sample comparisons

Extraction of two-part transfer.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Rack


/-- Weighted samples determine a three-part Jensen test: center,
weighted terminals, and one outer point. -/
structure Split (η : ℝ) where
  eta : η ∈ Set.Ioc (0 : ℝ) 1
  B : Shares
  total : B.total = 1

namespace Split

variable {η : ℝ} (d : Split η)

abbrev Ω := Unit ⊕ d.B ⊕ Unit

def ν : Mean d.B :=
  Mean.finset Finset.univ (fun i => (d.B.wt i).val)
    (fun i _ => (d.B.wt i).property.le) d.total

def J : JensenTest d.Ω := JensenTest.three d.eta d.ν (Mean.dirac ())

/-- Pack center, samples, outer. -/
def vec {X : Type*} (x : X) (y : d.B → X) (z : X) : d.Ω → X :=
  Sum.elim (fun _ => x) (Sum.elim y (fun _ => z))

lemma center_vec {X : Type*} (x : X) y z :
    d.vec x y z d.J.center = x := rfl

lemma source (f : d.Ω → ℝ) :
    d.J.source f = (1-η) * f (.inr (.inr ())) + η * d.B.avg (fun i => f (.inr (.inl i))) :=
  rfl

lemma source_vec (x : ℝ) y z :
    d.J.source (d.vec x y z) = (1-η) * z + η * d.B.avg y :=
  rfl

variable {d}
variable {X : Type*} [Lattice X] [Ranked X] [BT X] [MetricSpace X]
  (T : Transfer d.J X)


private lemma vec_le (c b : X) y z :
    T (d.vec c y z) ≤ T (d.vec b y z) := by
  have h := T.gap_le (HasBound.of_finite (d.vec c y z)) (HasBound.of_finite (d.vec b y z))
  rw [source] at h
  change gap _ _ ≤ (1-η)*gap z z + η*d.B.avg (fun i => gap (y i) (y i)) at h
  simpa [gap_self, Shares.avg_const] using h

/-- Center value at input is immaterial. -/
lemma vec_eq (c b : X) y z :
    T (d.vec c y z) = T (d.vec b y z) :=
  le_antisymm (vec_le ..) (vec_le ..)

lemma vec_mem (a b : ℝ) :
    d.vec (η*a+(1-η)*b) (fun _ => a) b ∈ d.J.h := by
  refine ⟨b, a-b, ?_⟩
  rintro (_|(_|_))
  · change _*a+_*b = b + (a-b)*η
    ring
  · change a = b + (a-b)*1
    ring
  · change b = b + (a-b)*0
    ring

variable (d) in
/-- Two-part map from transfer. -/
def ark : Ark X d.B η where
  total := d.total
  pos := d.eta.1
  le := d.eta.2
  map x y := T (d.vec y x y)
  gap_le x z y t := by
    rw [add_comm]
    exact T.gap_le (.of_finite _) (.of_finite _)
  rank x y := by
    rw [add_comm]
    exact T.rank (.of_finite _)

  shifts x y a b := by
    refine (vec_eq T _ (shift y (η*a+(1-η)*b)) ..).trans
      (Eq.trans ?_ (T.map_shift (.of_finite (d.vec y x y)) (vec_mem a b)))
    exact congrArg _ (funext fun i => by rcases i with _|(_|_) <;> rfl)
  const y := Eq.trans (congrArg _ (funext fun i => by rcases i with _|(_|_) <;> rfl)) (T.map_const _)

lemma map_ark (c : X) x y : (d.ark T).map x y = T (d.vec c x y) :=
  vec_eq T ..

end Split

end OAI.NumberTheory.Langlands.Rack
