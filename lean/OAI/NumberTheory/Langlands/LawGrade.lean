module

public import OAI.NumberTheory.Langlands.LeadingSubobject
public import OAI.NumberTheory.Langlands.FlagSeparation

/-!
# Integer flag grading by an ordered biproduct

The order is explicit, as in `Sb.head`: the component at i consists
of last coefficients from vectors supported on ≤ i.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands

open bipro

variable {C : Ac} [Abel C] {I J : Type*} [Finite I] [Finite J]
  {X Y : I → C} {Z : J → C}

namespace Sb

variable (U : Sb (bipro X)) (o : LinearOrder I)

/-- Grading put back on the ambient object. -/
def grade : Sb (bipro X) := prodPi (U.head o)

@[simp] theorem grade_prodPi (V : ∀ i, Sb (X i)) :
    (prodPi V).grade o = prodPi V := by
  simp [grade, funext (head_prodPi o V)]

@[simp] theorem grade_top : (⊤ : Sb (bipro X)).grade o = ⊤ := by
  simpa using grade_prodPi o (fun i => (⊤ : Sb (X i)))

@[simp] theorem grade_bot : (⊥ : Sb (bipro X)).grade o = ⊥ := by
  simpa using grade_prodPi o (fun i => (⊥ : Sb (X i)))

theorem grade_mono {U V : Sb (bipro X)} (h : U ≤ V) :
    U.grade o ≤ V.grade o :=
  prodPi_le_prodPi.mpr (head_mono o h)

end Sb

namespace Mor.Sends

variable {U : Sb (bipro X)} {V : Sb (bipro Y)} {W : Sb (bipro Z)}
  (o : LinearOrder I)

theorem head_entry (q : LinearOrder J) {f : Mor (bipro X) (bipro Z)}
    (h : f.Sends U W) (i : I) (j : J)
    (hzero : ∀ a b, a ≤ i → j ≤ b → (a,b) ≠ (i,j) → entry f b a = 0) :
    (entry f j i).Sends (U.head o i) (W.head q j) := by
  let := Fintype.ofFinite I
  intro x hx
  obtain ⟨y, hy, hs, rfl⟩ := (U.mem_head_iff_tuple o).mp hx
  apply (W.mem_head q).mpr
  refine ⟨_, h hy, ?_, ?_⟩
  · intro b hb
    rw [apply_tuple, proj_tuple]
    apply Finset.sum_eq_zero
    intro a _
    rcases le_or_gt a i with ha | ha
    · rw [hzero a b ha hb.le (by simp [hb.ne'])]; simp
    · rw [hs _ ha]; simp
  · rw [apply_tuple, proj_tuple]
    apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    intro a _ hai
    rcases le_or_gt a i with ha | ha
    · rw [hzero a j ha le_rfl (by simp [hai])]; simp
    · rw [hs _ ha]; simp

theorem head_map {f : ∀ i, Mor (X i) (Y i)} (h : (bipro.map f).Sends U V) (i : I) :
    (f i).Sends (U.head o i) (V.head o i) := by
  intro x hx
  obtain ⟨y, hy, hs, rfl⟩ := (U.mem_head o).mp hx
  exact (V.mem_head o).mpr ⟨_, h hy, fun _ he => by simp [hs _ he], by simp⟩

end Mor.Sends

@[simp] theorem Length.sb_grade {G : Type*} [AddCommMonoid G] [PartialOrder G] (ℓ : Length C G)
    (U : Sb (bipro X)) (o : LinearOrder I) :
    ℓ.sb (U.grade o) = ℓ.sb U := by
  let := Fintype.ofFinite I
  rw [Sb.grade, ℓ.sb_prodPi, ℓ.sum_sb_head]

namespace NFlag

variable {n m : ℕ}
  (F : NFlag n (Sb (bipro X))) (o : LinearOrder I)

/-- Flag of last coefficients at i. -/
def head (i : I) : NFlag n (Sb (X i)) :=
  F.map (fun U => U.head o i) (fun _ _ h => Sb.head_mono o h i)
    (Sb.head_top o i) (Sb.head_bot o i)

@[simp] theorem ge_head (i : I) (t) : (F.head o i).ge t = (F.ge t).head o i := rfl

/-- Grade by the ordered biproduct. -/
def grade : NFlag n (Sb (bipro X)) := direct (F.head o)

@[simp] theorem ge_grade (t) : (F.grade o).ge t = (F.ge t).grade o := rfl

@[simp] theorem head_direct (U : ∀ i, NFlag n (Sb (X i))) (i : I) :
    (direct U).head o i = U i := by exact ext (by simp)

@[simp] theorem grade_direct (U : ∀ i, NFlag n (Sb (X i))) :
    (direct U).grade o = direct U := by exact ext (by simp)

variable {k : ℕ}

theorem loss_direct {U : ∀ i, NFlag n (Sb (X i))} {V : ∀ i, NFlag n (Sb (Y i))}
    {f : ∀ i, Mor (X i) (Y i)}
    (h : ∀ i, Loss (f i) (U i) (V i) k) :
    Loss (bipro.map f) (direct U) (direct V) k := by
  intro t x hx
  rw [ge_direct, Sb.mem_prodPi] at *
  intro i
  rw [proj_map_apply]
  exact h i t (hx i)

namespace Loss

variable {F} {G : NFlag n (Sb (bipro Y))} {H : NFlag n (Sb (bipro Z))}

theorem head_entry (q : LinearOrder J) {f : Mor (bipro X) (bipro Z)}
    (h : Loss f F H k) (i : I) (j : J)
    (hzero : ∀ a b, a ≤ i → j ≤ b → (a,b) ≠ (i,j) → entry f b a = 0) :
    Loss (entry f j i) (F.head o i) (H.head q j) k :=
  fun t => (h t).head_entry o q i j hzero

theorem grade_upper {f : Mor (bipro X) (bipro Y)}
    (h : Loss f F G k) (upper : ∀ a b, a < b → entry f b a = 0) :
    Loss (bipro.map fun i => entry f i i) (F.grade o) (G.grade o) k := by
  refine loss_direct (fun i => h.head_entry o o i i ?_)
  intro a b ha hb ne
  refine upper _ _ (lt_of_le_of_ne (ha.trans hb) ?_)
  rintro rfl
  exact ne (by rw [le_antisymm ha hb])

variable {f : ∀ i, Mor (X i) (Y i)}

theorem head_map (h : Loss (bipro.map f) F G k) (i : I) :
    Loss (f i) (F.head o i) (G.head o i) k :=
  fun t => (h t).head_map o i

theorem grade_map (h : Loss (bipro.map f) F G k) :
    Loss (bipro.map f) (F.grade o) (G.grade o) k :=
  loss_direct (h.head_map o)

end Loss

variable [Measured C] (G : NFlag m (Sb (bipro X)))

@[simp] theorem mass_grade (U : Sb (bipro X)) : mass (U.grade o) = mass U := by
  simp [mass_sb]

@[simp] theorem tr_grade : (F.grade o).tr = F.tr := by simp [tr]

theorem le_mass_inf_grade (U V : Sb (bipro X)) :
    mass (U ⊓ V) ≤ mass (U.grade o ⊓ V.grade o) := by
  rw [← mass_grade o (U ⊓ V)]
  exact mass_mono (le_inf (Sb.grade_mono o inf_le_left) (Sb.grade_mono o inf_le_right))

theorem le_slice_grade (U : Sb (bipro X)) :
    F.slice U ≤ (F.grade o).slice (U.grade o) :=
  Finset.sum_le_sum fun _ _ => le_mass_inf_grade ..

theorem le_dot_grade : F.dot G ≤ (F.grade o).dot (G.grade o) :=
  Finset.sum_le_sum fun _ _ => le_slice_grade ..

@[simp] theorem energy_grade : (F.grade o).energy = F.energy := by
  unfold energy dot slice
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rcases le_total (i+1) (j+1) with h|h
  · rw [inf_of_le_right ((F.grade o).anti h), inf_of_le_right (F.anti h), ge_grade, mass_grade]
  · rw [inf_of_le_left ((F.grade o).anti h), inf_of_le_left (F.anti h), ge_grade, mass_grade]

theorem cost_grade_le : (F.grade o).cost (G.grade o) ≤ F.cost G := by
  rw [cost, cost, energy_grade, energy_grade]
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (le_dot_grade ..) (by norm_num))

theorem d2_grade_le : (F.grade o).d2 (G.grade o) ≤ F.d2 G :=
  Real.sqrt_le_sqrt (cost_grade_le ..)

theorem rms_grade_le : (F.grade o).rms (G.grade o) ≤ F.rms G :=
  div_le_div_of_nonneg_right (d2_grade_le ..) (Real.sqrt_nonneg _)

theorem d1_grade_le (H : NFlag n (Sb (bipro X))) :
    (F.grade o).d1 (H.grade o) ≤ F.d1 H := by
  have gap_le (U V : Sb (bipro X)) : gap (U.grade o) (V.grade o) ≤ gap U V := by
    have h := le_mass_inf_grade o U V
    have g := mass_grade o U
    unfold mass at h g
    unfold gap
    linarith only [h,g]
  exact Finset.sum_le_sum fun _ _ => add_le_add (gap_le _ _) (gap_le _ _)

end NFlag
end OAI.NumberTheory.Langlands

