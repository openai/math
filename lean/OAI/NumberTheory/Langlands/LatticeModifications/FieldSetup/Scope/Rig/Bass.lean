module

public import OAI.NumberTheory.Langlands.LatticeModifications.Native

/-!
# Bass and capacities, combining positive depths with limiting depth 0
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig

open Tags.String MGL Set

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {a : l.Rig} {z : S.Timbre p}
    {u : a.U z} {d : AutoSpace S.n F} {x y : a.String z}
    {k : ℕ} {C s t : ℝ}

/-- Through depth t and also depth 0+. -/
def Around (t : ℝ) (x y : a.String z) : Prop :=
  ∃ h > (0 : ℝ), t ≤ h ∧ Synch h x y

lemma Around.synch (h : Around t x y) : Synch t x y := by
  obtain ⟨_,_,le,hh⟩ := h
  exact hh.mono le

lemma around_iff (ht : 0 < t) : Around t x y ↔ Synch t x y :=
  ⟨Around.synch, fun h => ⟨_,ht,le_rfl,h⟩⟩

namespace Around

@[refl] lemma refl (x : a.String z) : Around t x x := by
  obtain ⟨h,ht⟩ := exists_gt (max 0 t)
  rw [max_lt_iff] at ht
  exact ⟨_,ht.1,ht.2.le,Synch.refl x⟩

@[symm] lemma symm (h : Around t x y) : Around t y x := by
  obtain ⟨_,hp,le,hh⟩ := h
  exact ⟨_,hp,le,hh.symm⟩

@[trans] lemma trans {w} (h : Around t x y) (h' : Around t y w) :
    Around t x w := by
  obtain ⟨_,hp,le,hh⟩ := h
  obtain ⟨_,hp',le',hh'⟩ := h'
  exact ⟨_,lt_min hp hp',le_min le le',(hh.mono (min_le_left ..)).trans (hh'.mono (min_le_right ..))⟩

lemma mono (h : Around t x y) (hle : s ≤ t) : Around s x y := by
  obtain ⟨_,hp,le,hh⟩ := h
  exact ⟨_,hp,hle.trans le,hh⟩

lemma zero (h : Around t x y) : Around 0 x y := by
  obtain ⟨_,hp,_,hh⟩ := h
  exact ⟨_,hp,hp.le,hh⟩

lemma bound {n} (h : Around t x y) (hx : x.Bounded n) : y.Bounded n := by
  obtain ⟨_,hp,_,hh⟩ := h
  exact (hh.bounded_iff hp).mp hx

lemma shift (j : l.J) (h : Around t x y) :
    Around t ((a.cue z).shift j x) ((a.cue z).shift j y) := by
  obtain ⟨_,hp,le,hh⟩ := h
  exact ⟨_,hp,le,(Quake.synch_shift ..).mpr hh⟩

end Around

def cap (u : a.U z) (d : AutoSpace S.n F) (x : a.String z) (t : ℝ) : ℝ :=
  sInf (u d '' {y | Around t x y})

@[simp] lemma cap_zero : cap u d x 0 = bass u d x := by
  unfold cap bass
  congr! 2
  ext
  exact ⟨fun ⟨_,hp,_,hh⟩ => ⟨_,hp,hh⟩, fun ⟨_,hp,hh⟩ => ⟨_,hp,hp.le,hh⟩⟩

lemma Around.cap_eq (h : Around t x y) : cap u d x t = cap u d y t := by
  have e : {w | Around t x w} = {w | Around t y w} :=
    Set.ext fun _ => ⟨h.symm.trans,h.trans⟩
  unfold cap
  rw [e]

lemma Around.bass_eq (h : Around t x y) : bass u d x = bass u d y := by
  rw [← cap_zero, ← cap_zero]
  exact h.zero.cap_eq

lemma le_cap {b : ℝ} (h : ∀ y, Around t x y → b ≤ u d y) : b ≤ cap u d x t :=
  le_csInf ⟨_,x,Around.refl _,rfl⟩ (by rintro _ ⟨_,hy,rfl⟩; exact h _ hy)

lemma pick_cap {b : ℝ} (h : cap u d x t < b) :
    ∃ y, Around t x y ∧ u d y < b := by
  by_contra! hf
  exact h.not_ge (le_cap hf)

lemma le_bass {b : ℝ} (h : ∀ y, Around 0 x y → b ≤ u d y) : b ≤ bass u d x :=
  (le_cap h).trans_eq cap_zero

lemma pick_bass {b : ℝ} (h : bass u d x < b) :
    ∃ y, Around 0 x y ∧ u d y < b :=
  pick_cap (cap_zero.trans_lt h)

abbrev mark (d : AutoSpace S.n F) (j : l.J) : AutoSpace S.n F :=
  l.view d (1,j,1)

namespace Tested

variable (hu : Tested u k C)

include hu

lemma shift (d : AutoSpace S.n F) (x : a.String z) (j : l.J) :
    u (mark d j) ((a.cue z).shift j⁻¹ x) = u d x := by
  obtain ⟨_,_,h⟩ := hu
  exact Tests.shift h d x j

lemma shift_cap (d : AutoSpace S.n F) (x : a.String z) (j : l.J) (t : ℝ) :
    cap u (mark d j) ((a.cue z).shift j⁻¹ x) t = cap u d x t := by
  unfold cap
  apply congrArg
  ext
  constructor
  · rintro ⟨y,(hy : Around _ _ _),rfl⟩
    refine ⟨(a.cue z).shift j y, ?_, ?_⟩
    · show Around t x _
      simpa only [← Quake.shift_mul, mul_inv_cancel, Quake.shift_one] using hy.shift j
    · rw [← hu.shift d _ j, ← Quake.shift_mul, inv_mul_cancel, Quake.shift_one]
  · rintro ⟨y,(hy : Around _ _ _),rfl⟩
    exact ⟨_,hy.shift _,hu.shift ..⟩

lemma shift_bass (d : AutoSpace S.n F) (x : a.String z) (j : l.J) :
    bass u (mark d j) ((a.cue z).shift j⁻¹ x) = bass u d x := by
  rw [← cap_zero, ← cap_zero]
  exact hu.shift_cap ..

variable (hd : d ∈ levels S k) (hx : x.Bounded k)

include hd hx

lemma cap_le (hy : Around t x y) : cap u d x t ≤ u d y := by
  obtain ⟨_,_,h⟩ := hu
  obtain ⟨b,hb⟩ := Tests.lower h d hd
  refine csInf_le ⟨b,?_⟩ ⟨_,hy,rfl⟩
  rintro _ ⟨_,(h : Around _ _ _),rfl⟩
  exact hb _ (h.bound hx)

lemma cap_mono : Monotone (cap u d x) :=
  fun _ _ h => le_cap fun _ hy => hu.cap_le hd hx (hy.mono h)

lemma bass_le (hy : Around t x y) : bass u d x ≤ u d y :=
  cap_zero.symm.trans_le (hu.cap_le hd hx hy.zero)

lemma bass_le_self : bass u d x ≤ u d x :=
  hu.bass_le hd hx (Around.refl (t := 0) x)

lemma bass_le_cap (t : ℝ) : bass u d x ≤ cap u d x t :=
  le_cap fun _ hy => hu.bass_le hd hx hy
