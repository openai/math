module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Boiler
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Positive

/-!
# Widths for the winter schedule
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow

open Supply Filter


variable {A F : Face} {m : ℤ} (r : Run A m)

abbrev c (n : ℕ) := A.extend (r.center n)
abbrev floor := A.extend r.floor
abbrev ceiling := A.extend r.ceiling

lemma floor_c (n) : floor r ≤ c r n :=
  A.extend_mono (fun i => (r.floor_lt n i).le)

lemma c_mono : Monotone (c r) := A.extend_mono.comp r.center_mono

lemma c_ceiling (n) : c r n ≤ ceiling r :=
  A.extend_mono (r.center_le n)

def step (n) := r.slope * (r.offset n - r.offset (n+1))
abbrev Gap (n : ℕ) := Set.Ioc 0 (step r n)

lemma step_pos (n) : 0 < step r n :=
  mul_pos r.up (sub_pos.mpr (r.dec (Nat.lt_succ_self n)))

lemma gap (n) {a : ℝ} (h : 0 < a) : ∃ d : Gap r n, (d.val:ℝ) ≤ a := by
  obtain ⟨d,p,u⟩ := exists_rat_btwn h
  exact ⟨⟨min d (step r n),lt_min (by exact_mod_cast p) (step_pos r n),min_le_right ..⟩,
    le_trans (by exact_mod_cast min_le_left d (step r n)) u.le⟩

variable {r} {n : ℕ} (d : Gap r n)

def mid (i : A) := r.center (n+1) i - d.val

lemma mid_lt (i) : mid d i < r.center (n+1) i :=
  sub_lt_self _ d.property.1

abbrev z := A.extend (mid d)

lemma z_max : z d ≤ c r (n+1) := A.extend_mono (fun i => (mid_lt d i).le)

lemma z_min : c r n ≤ z d :=
  A.extend_mono (fun i => le_sub_iff_add_le.mpr
    ((add_le_add (le_refl _) d.property.2).trans (r.center_gap _ _ i).le))

lemma z_gap (i : A) : (c r (n+1) - z d) i = d.val := by
  simp only [Pi.sub_apply, z, c, Face.extend_val, mid, sub_sub_cancel]

lemma z_gap_le (i : Col) : (c r (n+1) - z d) i ≤ d.val := by
  by_cases h : i ∈ A
  · exact (z_gap d ⟨i,h⟩).le
  · rw [Pi.sub_apply, c, z, A.supports_extend _ _ h, A.supports_extend _ _ h, sub_self]
    exact d.property.1.le

lemma margin {D : Tokens} (s : A ⊆ F) (t : A.slots = F.slots)
    (w : D.width = c r (n+1) - z d) :
    Margin F d.val D := by
  intro j h
  rw [← t] at h
  obtain ⟨⟨j,k⟩,q,rfl⟩ := Finset.mem_image.mp h
  refine ⟨k,s q,?_⟩
  rw [Tokens.widthR,w]
  exact_mod_cast (z_gap d ⟨(j,k),q⟩).symm.le

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow
