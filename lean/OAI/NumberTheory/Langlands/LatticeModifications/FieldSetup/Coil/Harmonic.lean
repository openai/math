module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil.Normal
public import OAI.NumberTheory.Langlands.Fr.Trace
import OAI.NumberTheory.Langlands.Duo

/-!
# Association through depth
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil

open Fr Matrix

variable {p : Nat.Primes}

local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "P" => ((p : ℕ) : ℝ)

def sndRel (d : ℝ) : Con Rˣ where
  r x y := IsInt d (x/y).val ∧ IsInt d (y/x).val
  iseqv := by
    constructor
    · intro x; simp
    · intro x y h; exact h.symm
    · intro x y z h g
      constructor
      · simpa only [← Units.val_mul, div_mul_div_cancel] using h.1.mul g.1
      · simpa only [← Units.val_mul, div_mul_div_cancel] using g.2.mul h.2
  mul' := by
    intro x y z w h g
    rw [mul_div_mul_comm,mul_div_mul_comm]
    exact ⟨h.1.mul g.1,h.2.mul g.2⟩

abbrev Sound (d : ℝ) (x y : Rˣ) := sndRel d x y

namespace Sound

variable {d e : ℝ} {x y : (FrameC p)ˣ}

lemma mono (h : Sound d x y) (le : e ≤ d) : Sound e x y :=
  ⟨h.1.mono le,h.2.mono le⟩

lemma ft (h : Sound d x y) (k) : Sound (P^k*d) (ft p k x) (ft p k y) := by
  constructor
  · rw [← map_div]; exact (turn_isInt k).mpr h.1
  · rw [← map_div]; exact (turn_isInt k).mpr h.2


lemma of_near (h : near d x y) : Sound d x y := by
  have imp {x y : Rˣ} (h : near d x y) : IsInt d (x/y).val := by
    have h' := (near d).div h ((near d).refl y)
    rw [div_self',near_iff,Units.val_one] at h'
    simpa using (isInt_of_mem h').add isInt_one
  exact ⟨imp h,imp ((near d).symm h)⟩

lemma of_associate (h : ∃ c : Aˣ,
    x.val - y.val * algebraMap A _ c ∈ ideal p d) :
    Sound d x y := by
  obtain ⟨c,h⟩ := h
  let u := Units.map (algebraMap A R).toMonoidHom
  refine (sndRel d).trans (of_near (y := y * u c) h) ?_
  have : Sound d (u c) 1 := by
    constructor
    · rw [div_one]; exact isInt_algebraMap _
    · rw [one_div,← map_inv]; exact isInt_algebraMap _
  simpa using (sndRel d).mul ((sndRel d).refl y) this

lemma tally_eq (h : Sound d x y) (hd : 0 < d) (n) :
    Sound d (tally x n) (tally y n) := by
  induction n with
  | zero => exact (sndRel d).refl 1
  | succ n ih =>
    refine (sndRel d).mul ((ih.ft 1).mono ?_) ((sndRel d).div ((sndRel d).refl _) h)
    rw [zpow_one]
    exact le_mul_of_one_le_left hd.le (by exact_mod_cast p.prop.one_le)


lemma load_eq (s t : StringTag p) (h : Sound d s.z t.z) (hd : 0 < d) (k) :
    Sound (P^k*d) (load s.z k) (load t.z k) := by
  refine (sndRel _).mul ((sndRel _).refl _) (Sound.ft ?_ k)
  obtain ⟨a,ha,hs⟩ := mist_tag s
  obtain ⟨b,hb,ht⟩ := mist_tag t
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (max (d/a) (d/b))
    (by exact_mod_cast p.prop.one_lt : 1 < P)
  exact (sndRel _).trans ((of_near (tail_tally hs ha n)).mono
    ((div_le_iff₀ ha).mp (le_trans (le_max_left ..) hn.le)))
    ((sndRel _).trans (h.tally_eq hd n) ((sndRel _).symm
      ((of_near (tail_tally ht hb n)).mono
        ((div_le_iff₀ hb).mp (le_trans (le_max_right ..) hn.le)))))

lemma prod {ι : Type*} {x y : ι → Rˣ} (h : ∀ i, Sound d (x i) (y i)) (s : Finset ι) :
    Sound d (∏ i ∈ s, x i) (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (sndRel d).refl (1 : Rˣ)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (sndRel _).mul (h i) ih


variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "sc" => GeneralLinearGroup.scalar

lemma act (h : Sound d x y) {X Y : Fr p ι} (g : Mate d X Y) :
    Mate d (sc _ x * X) (sc _ y * Y) := by
  have imp (u v : Rˣ) (hu : IsInt d (u/v).val) :
      SubAt d (sc _ u * Y) (sc _ v * Y) := by
    nth_rw 1 [← div_mul_cancel u v]
    rw [map_mul, mul_assoc]
    exact (duo_self hu _).1
  exact (g.left _).trans ⟨imp x y h.1,imp y x h.2⟩

end Sound
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil

