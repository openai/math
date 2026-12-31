module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Camp
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Nest
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.BoxPad

/-!
# Extending the box fleet
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open Filter Set Topology

namespace Camp

variable {D : Type} {B : Book D} {m : ℕ}

def old : StageVertex B m ↪ StageVertex B (m+1) :=
  ⟨fun i => ⟨i.1,Nat.lt_succ_of_lt i.2⟩,
    fun _ _ h => Subtype.ext (congrArg (fun a : StageVertex B (m+1) => a.1) h)⟩

abbrev Fresh (B : Book D) (m : ℕ) :=
  {i : StageVertex B (m+1) // ¬ (B.cluster i).val < m}

def fresh : Fresh B m ↪ StageVertex B (m+1) := Function.Embedding.subtype _

theorem bijective : Function.Bijective
    (Sum.elim (old (B := B) (m := m)) fresh) := by
  have dis (i : StageVertex B m) (j : Fresh B m) : old i ≠ fresh j := by
    intro h
    exact j.2 (show (B.cluster (fresh j)).val < m by rw [← h]; exact i.2)
  constructor
  · rintro (x|x) (y|y) h
    · exact congrArg _ (old.injective h)
    · exact (dis _ _ h).elim
    · exact (dis _ _ h.symm).elim
    · exact congrArg _ (fresh.injective h)
  · intro i
    by_cases h : (B.cluster i).val < m
    · exact ⟨.inl ⟨_,h⟩,rfl⟩
    · exact ⟨.inr ⟨_,h⟩,rfl⟩

variable (C : Camp B m)

def extend (j : ℝ × C.N) : Vec (StageVertex B (m+1)) :=
  ⟨fun i => if h : (B.cluster i).val < m then C.w j.2 ⟨_,h⟩ else max 1 j.1, fun i => by
    split
    · exact Vec.pos ..
    · positivity⟩

variable [Fintype B.I]

def succ : Camp B (m+1) where
  N := ℝ × C.N
  u := nest C.u
  w := C.extend
  wide := by
    refine Vec.wide (fun i => ?_)
    by_cases h : (B.cluster i).val < m
    · simp only [extend,dite_eq_left h]
      exact (Vec.tendsto (I := StageVertex B m) ⟨_,h⟩).comp (C.wide.comp (nest_snd C.u))
    · simp only [extend,dite_eq_right h]
      exact nest_fst _

def grid (r : ℝ) : Vec (Fresh B m) := Vec.const (max 1 r) (by positivity)

def gauze (B : Book D) [Fintype B.I] (m : ℕ) (r : ℝ) :
    Mesh (grid (B := B) (m := m) r) :=
  mesh _ 1 ((max 1 r)⁻¹) (by positivity)


variable [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {E : Experiments D} (F : Family D) (T : Tape E B)

def joint (j : ℝ × C.N) :
    Joint F (C.w j.2) (grid j.1) (C.extend j) old fresh :=
  F.joint _ _ _ _ _ bijective (fun i => by
    simp only [extend, dite_eq_left (show (B.cluster (old i)).val < m from i.2)]
    rfl) (fun i => by
    simp only [extend, dite_eq_right (show ¬(B.cluster (fresh i)).val < m from i.2)]
    rfl)

def wire (t : ℝ) (ht : 0 ≤ t) :
    Fleet.Wire (C.fleet F T) (C.succ.fleet F T) where
  le := Nat.le_succ _
  atIx := Prod.snd
  tendsto := nest_snd C.u
  pad j := (C.joint F j).pad (gauze B m _) t ht
  links j p := (C.joint F j).links _ t ht (Tag.label T p)


private theorem step {L : Type} [Lattice L] [Ranked L] [Window L] {x y : L} {a}
    (h : roll (-a) x ≤ y ∧ y ≤ x) : gap x y ≤ a := by
  have k := rk_mono h.1
  rw [rk_roll] at k
  rw [gap,inf_eq_right.mpr h.2]
  linarith

theorem det {i : Fin B.n} (C : Camp B i.val) (t : ℝ) (ht : 0 ≤ t)
    (z) (hz : z ∈ B.zone) (hz' : z i = t) :
    UL.Approx (C.succ.fleet F T).u ((C.wire F T t ht).apply (C.rate F T z))
      (C.succ.rate F T z) := by
  rw [C.at_rate F T hz,C.succ.at_rate F T hz]
  have h (j : ℝ × C.N) :=
    (C.joint F j).approx (gauze B i.val _) t ht (T.vec i.val hz) (T.vec (i.val+1) hz)
      (fun _ => rfl) (fun k => by
        have e : B.cluster k.1 = i :=
          Fin.ext (le_antisymm (Nat.lt_succ_iff.mp k.1.2) (not_lt.mp k.2))
        change z (B.cluster k.1) = t * 1
        rw [e,hz',mul_one])
  have d : Tendsto (fun j : ℝ × C.N => (max 1 j.1)⁻¹ * t) (nest C.u) (𝓝 0) := by
    simpa using ((nest_fst C.u).inv_tendsto_atTop.mul_const t)
  exact ⟨.of_le (fun j => (h j).2), .bound d (fun j => step (h j))⟩

end Camp
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
