module

public import OAI.NumberTheory.Langlands.Format
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Observations and virtual phase bounds
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.CategoryTheory
open scoped Ac

variable {C : TriCat.{0}} {X Y Z : C}

namespace AF

variable {E : Ac.{0}}

abbrev sample (F : AF C.ac E) (X : C) : E := F (C.pack X)
abbrev onTri (F : AF C.ac E) (f : X ⟶ Y) : Mor (F.sample X) (F.sample Y) :=
  F.map (C.packMor f)

theorem onTri_comp (F : AF C.ac E) (f : X ⟶ Y) (g : Y ⟶ Z) :
    F.onTri (f ≫ g) = F.onTri f ≫ₐ F.onTri g :=
  F.map_seq (C.packMor f) (C.packMor g)

def sampleIso (F : AF C.ac E) (e : X ≅ Y) : IsoA (F.sample X) (F.sample Y) :=
  F.iso ⟨C.packMor e.hom, C.packMor e.inv, e.hom_inv_id, e.inv_hom_id⟩

end AF

namespace LatticeModifications.Pair

variable {E : Ac.{0}} (F : AF C.ac E)

@[simp] theorem obs_zero (X : C) : obs F X 0 = F.sample X := by
  rw [obs, C.shift_zero]

def obsIso (e : X ≅ Y) (j : ℤ) : IsoA (obs F X j) (obs F Y j) :=
  F.sampleIso (TriCat.shift_iso e j).some

def obsShift (X : C) (j k : ℤ) :
    IsoA (obs F (C.shift X j) k) (obs F X (j+k)) :=
  (F.sampleIso (C.shift_add X j k).some).symm


variable {F} {a b : ℝ}

theorem Above.mono (h : Above F a X) (r : b ≤ a) : Above F b X :=
  fun j t => h j (t.trans_le r)

theorem Below.mono (h : Below F a X) (r : a ≤ b) : Below F b X :=
  fun j t => h j (r.trans_lt t)

theorem Above.of_iso (h : Above F a X) (e : X ≅ Y) : Above F a Y :=
  fun j t => (h j t).of_iso (obsIso F e j).symm

theorem Below.of_iso (h : Below F a X) (e : X ≅ Y) : Below F a Y :=
  fun j t => (h j t).of_iso (obsIso F e j).symm

theorem Above.shift (h : Above F a X) (j : ℤ) : Above F (a+j) (C.shift X j) :=
  fun k t => (h _ (by push_cast; linarith)).of_iso (obsShift F X j k)

theorem Below.shift (h : Below F a X) (j : ℤ) : Below F (a+j) (C.shift X j) :=
  fun k t => (h _ (by push_cast; linarith)).of_iso (obsShift F X j k)

theorem Above.zero (h : Above F a X) (t : 0 < a) : IsZeroA (F.sample X) := by
  simpa using h 0 (by simpa)

theorem Below.zero (h : Below F a X) (t : a < 0) : IsZeroA (F.sample X) := by
  simpa using h 0 (by simpa)

theorem Above.step (h : Above F a X) (j : ℤ) (t : j-1 < a) : Above F j X := by
  intro k lt
  have hk : -k < j := by exact_mod_cast lt
  apply h k
  refine lt_of_le_of_lt ?_ t
  exact_mod_cast Int.le_sub_one_of_lt hk

theorem Below.step (h : Below F a X) (j : ℤ) (t : a < j+1) : Below F j X := by
  intro k lt
  have hk : j < -k := by exact_mod_cast lt
  apply h k
  refine lt_of_lt_of_le t ?_
  exact_mod_cast Int.add_one_le_of_lt hk

theorem Above.step_zero (h : Above F a X) (t : -1 < a) : Above F 0 X := by
  simpa using h.step 0 (by simpa)

theorem Below.step_zero (h : Below F a X) (t : a < 1) : Below F 0 X := by
  simpa using h.step 0 (by simpa)

end LatticeModifications.Pair

open LatticeModifications.Pair

variable {E : Ac.{0}} [Abel E]

namespace AF.Cohom

variable {F : AF C.ac E} {f : X ⟶ Y} {g : Y ⟶ Z}

theorem pair (h : F.Cohom) (u : C.tri f g) : ExactA (F.onTri f) (F.onTri g) :=
  h u

theorem epic (h : F.Cohom) (u : C.tri f g) (hz : IsZeroA (F.sample Z)) :
    (F.onTri f).Epic :=
  (h.pair u).epic_iff.mpr (hz.eq_to _)

theorem epic' (h : F.Cohom) (u : C.tri f g) (hx : IsZeroA (obs F X 1)) :
    (F.onTri g).Epic := by
  obtain ⟨_, t⟩ := u.rot (C.shift_one _)
  exact h.epic t hx

theorem monic' (h : F.Cohom) (u : C.tri f g) (hx : IsZeroA (F.sample X)) :
    (F.onTri g).Monic :=
  (h.pair u).monic_iff.mpr (hx.eq_from _)


theorem monic (h : F.Cohom) (u : C.tri f g) (hz : IsZeroA (obs F Z (-1))) :
    (F.onTri f).Monic := by
  obtain ⟨_, t⟩ := u.rot' (C.shift_neg_one _)
  exact h.monic' t hz

theorem zero (h : F.Cohom) (u : C.ext X Y Z) (hx : IsZeroA (F.sample X))
    (hz : IsZeroA (F.sample Z)) : IsZeroA (F.sample Y) := by
  obtain ⟨f, g, t⟩ := u
  unfold IsZeroA
  apply (h.monic' t hx).cancel.mp
  exact (hz.eq_to _).trans (hz.eq_to _).symm

theorem obs_zero_mid (h : F.Cohom) (u : C.ext X Y Z) {j : ℤ}
    (hx : IsZeroA (obs F X j)) (hz : IsZeroA (obs F Z j)) : IsZeroA (obs F Y j) :=
  h.zero (u.shift j) hx hz

variable {a : ℝ}

theorem above (h : F.Cohom) (u : C.ext X Y Z)
    (hx : Above F a X) (hz : Above F a Z) : Above F a Y :=
  fun j t => h.obs_zero_mid u (hx j t) (hz j t)

theorem below (h : F.Cohom) (u : C.ext X Y Z)
    (hx : Below F a X) (hz : Below F a Z) : Below F a Y :=
  fun j t => h.obs_zero_mid u (hx j t) (hz j t)


theorem short (h : F.Cohom) (u : C.tri f g)
    (hx : Above F 0 X) (hz : Below F 0 Z) : ShortExactA (F.onTri f) (F.onTri g) :=
  ⟨h.monic u (hz _ (by norm_num)), h.pair u, h.epic' u (hx _ (by norm_num))⟩

theorem obs_epic (h : F.Cohom) (u : C.ext X Y Z) {j : ℤ}
    (hz : IsZeroA (obs F Z j)) :
    ∃ f : Mor (obs F X j) (obs F Y j), f.Epic := by
  obtain ⟨f,g,t⟩ := u.shift j
  exact ⟨F.onTri f, h.epic t hz⟩

theorem obs_monic' (h : F.Cohom) (u : C.ext X Y Z) {j : ℤ}
    (hx : IsZeroA (obs F X j)) :
    ∃ f : Mor (obs F Y j) (obs F Z j), f.Monic := by
  obtain ⟨f,g,t⟩ := u.shift j
  exact ⟨F.onTri g, h.monic' t hx⟩

theorem obs_epic' (h : F.Cohom) (u : C.ext X Y Z) (j : ℤ)
    (hx : IsZeroA (obs F X (j+1))) :
    ∃ f : Mor (obs F Y j) (obs F Z j), f.Epic := by
  obtain ⟨f,g,t⟩ := u.shift j
  exact ⟨F.onTri g, h.epic' t (hx.of_iso (obsShift F _ _ _))⟩

theorem obs_monic (h : F.Cohom) (u : C.ext X Y Z) (j : ℤ)
    (hz : IsZeroA (obs F Z (j-1))) :
    ∃ f : Mor (obs F X j) (obs F Y j), f.Monic := by
  obtain ⟨f,g,t⟩ := u.shift j
  exact ⟨F.onTri f, h.monic t (hz.of_iso (obsShift F _ _ _))⟩

end AF.Cohom
end OAI.NumberTheory.Langlands
