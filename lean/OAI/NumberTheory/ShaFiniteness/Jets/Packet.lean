module

public import OAI.NumberTheory.ShaFiniteness.Jets.Observation
public import OAI.NumberTheory.ShaFiniteness.Jets.Fiber

/-! # Elliptic interpolation on the torsion grid -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits.EC FF Jet Divisor Classical Module
open scoped Matrix

/-- Poles are allowed at `[d] w = -b`, with multiplicity `j`.
The nonvanishing condition is precisely that the interpolation
divisor (allowed poles minus `j` times the torsion grid) has nonzero
Abel sum. -/
@[ext] structure Packet (E : Geo) (d j : ℕ) [NeZero d] where
  b : Pt
  nonzero : (j*d) • b ≠ 0

namespace Packet

variable {E : Geo} {d j : ℕ} [NeZero d] (H : Packet E d j)
  {P Q : Pt} {f g : FF E}

def α := (j*d) • H.b

lemma b_ne : H.b ≠ 0 := fun e => H.nonzero (by rw [e, smul_zero])

include H in
lemma j_pos : 0 < j := Nat.pos_of_ne_zero fun e => H.nonzero (by simp [e])

def poles : Divisor := j • fiber d (-H.b)

lemma poles_apply (P) :
    H.poles P = if H.b + d • P = 0 then (j : ℤ) else 0 := by
  simp [poles, fiber_apply, atom, Finsupp.single_apply, ← neg_eq_iff_add_eq_zero]

lemma poles_degree : degree H.poles = j * (d : ℤ)^2 := by simp [poles]

def Clear (P : Pt) : Prop := H.b + d • P ≠ 0

def Safe (P : Pt) : Prop := (j*d) • (H.b + d • P) ≠ 0

lemma Safe.clear {H : Packet E d j} (h : H.Safe P) : H.Clear P :=
  fun e => h (by rw [e, smul_zero])

lemma safe0 : H.Safe 0 := by simpa [Safe] using H.nonzero

lemma clear0 : H.Clear 0 := H.safe0.clear

@[simp] lemma clear_grid (t : Grid d) :
    H.Clear (P+t.val) ↔ H.Clear P := by simp [Clear, smul_add, t.val_killed]

lemma safe_grid (t : Grid d) : H.Safe t.val := by simpa [Safe, t.val_killed] using H.nonzero

lemma regular (h : H.Clear P) (hf : f.Fits H.poles) : f.Reg P :=
  hf.reg (by rw [poles_apply, ite_eq_right h])

lemma regular_grid (h : H.Clear P) (hf : f.Fits H.poles) : RegularGrid d P f :=
  fun t => H.regular (by simpa) hf

/-- Translate the space. -/
def slide (h : H.Safe P) : Packet E d j := ⟨H.b + d • P, h⟩

@[simp] lemma slide_b (h : H.Safe P) : (H.slide h).b = H.b + d • P := rfl

lemma slide_poles (h : H.Safe P) (Q) :
    (H.slide h).poles Q = H.poles (Q+P) := by
  simp [poles_apply, add_comm Q P, smul_add, add_assoc]

lemma slide_fits (h : H.Safe P) (hf : f.Fits H.poles) :
    (shift P f).Fits (H.slide h).poles := by
  intro Q; rw [slide_poles, van_shift]; exact hf _

lemma slide_clear (h : H.Safe P) : (H.slide h).Clear Q ↔ H.Clear (P+Q) := by
  simp [Clear, smul_add, add_assoc]

lemma slide_safe (h : H.Safe P) : (H.slide h).Safe Q ↔ H.Safe (P+Q) := by
  simp [Safe, smul_add, add_assoc]

lemma shift_grid (t : Grid d) (hf : f.Fits H.poles) :
    (shift t.val f).Fits H.poles := by
  have h : H.slide (H.safe_grid t) = H := by ext; simp [t.val_killed]
  simpa [h] using H.slide_fits (H.safe_grid t) hf

abbrev V := space E H.poles

lemma dim : finrank ℂ H.V = Fintype.card (Coord d j) := by
  have := H.j_pos
  have hd := NeZero.pos d
  rw [rr E (by rw [poles_degree]; positivity), card_coord, poles_degree]
  norm_cast

/-- Poles minus interpolation conditions. -/
def diff : Divisor := H.poles - j • fiber d 0

lemma diff_degree : degree H.diff = 0 := by simp [diff, poles_degree]

lemma diff_abel : abelSum H.diff = -H.α := by
  simp [diff, poles, abel_fiber d E, α, mul_smul]

lemma diff_grid (t : Grid d) : H.diff t.val = -j := by
  simp [diff, poles_apply, t.val_killed, H.b_ne, fiber_apply]

lemma diff_outside (h : d • P ≠ 0) : H.diff P = H.poles P := by
  simp [diff, fiber_apply, h]

end Packet

def input (d j : ℕ) {E : Geo} (f : FF E) : Coord d j → ℂ :=
  (Read.here E 0).obs d j f

lemma input_apply {E : Geo} {d j} (f : FF E) (i) :
    input d j f i = cf i.2 ((taylorAt E j i.1.val).get f) := by
  rw [input, Read.obs_here, zero_add]

namespace Packet

variable {E : Geo} {d j : ℕ} [NeZero d] (H : Packet E d j)
  {P Q : Pt} {f g : FF E} {R : Type*} [CommRing R] [Algebra ℂ R]

lemma unique_zero (hf : f.Fits H.poles) (hz : input d j f = 0) : f = 0 := by
  have h : f.Fits H.diff := by
    intro P
    by_cases hP : d • P = 0
    · let t : Grid d := ⟨P, mem_grid.mpr hP⟩
      have hr := H.regular (H.safe_grid t).clear hf
      change f.Van t.val (-H.diff t.val)
      rw [diff_grid, neg_neg, (Chart.std E _).van_iff hr]
      ext i
      have hi := congrFun hz (t,i)
      rw [input_apply] at hi
      rw [map_zero]; exact hi
    rw [H.diff_outside hP]; exact hf _
  exact h.zero_of_abel H.diff_degree.le (by rw [diff_abel, neg_ne_zero]; exact H.nonzero)

def observe (h : H.Clear P) (A : Read E P R) :
    H.V →ₗ[ℂ] (Coord d j → R) where
  toFun x := A.obs d j x.val
  map_add' x y := A.obs_add (H.regular_grid h x.property) (H.regular_grid h y.property)
  map_smul' c x := A.obs_smul (H.regular_grid h x.property) c

lemma observe_bijective :
    Function.Bijective (H.observe H.clear0 (Read.here E 0)) := by
  have hi : Function.Injective (H.observe H.clear0 (Read.here E 0)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun x h => Subtype.ext (H.unique_zero x.property h)
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [dim, finrank_fintype_fun_eq_card])).mp hi⟩

/-- The interpolation isomorphism. -/
@[no_expose] def encode : H.V ≃ₗ[ℂ] (Coord d j → ℂ) :=
  LinearEquiv.ofBijective _ H.observe_bijective

lemma encode_apply (x : H.V) : H.encode x = input d j x.val := by rfl

lemma unique (hf : f.Fits H.poles) (hg : g.Fits H.poles)
    (he : input d j f = input d j g) : f = g :=
  congrArg Subtype.val (show (⟨f,hf⟩ : H.V) = ⟨g,hg⟩ from
    H.encode.injective (by rw [encode_apply, encode_apply]; exact he))

/-- Functions solving the elementary interpolation problems. -/
def column (i : Coord d j) : FF E := (H.encode.symm (Pi.single i 1)).val

lemma column_fits (i) : (H.column i).Fits H.poles := space_fits _

@[simp] lemma input_column (i) : input d j (H.column i) = Pi.single i 1 := by
  rw [column, ← H.encode_apply, LinearEquiv.apply_symm_apply]

lemma taylor_column (i) (t : Grid d) :
    (taylorAt E j t.val).get (H.column i) =
      if t = i.1 then ind ^ i.2.val else 0 := by
  rcases i with ⟨u,n⟩
  ext k
  rw [← input_apply (d := d) _ (t,k), input_column]
  by_cases e : t = u <;> simp [Pi.single_apply, e, Fin.val_inj]

lemma column_vanish {i} {t : Grid d} (hne : t ≠ i.1) :
    (H.column i).Van t.val j := by
  have hr := H.regular (H.safe_grid t).clear (H.column_fits i)
  exact ((Chart.std E _).van_iff hr).mpr ((H.taylor_column i t).trans (ite_eq_right hne))

lemma column_center (n : Fin j) :
    (H.column (0,n) - u E ^ n.val).Van 0 j := by
  have hr := H.regular H.clear0 (H.column_fits (0,n))
  rw [← (Chart.std E _).get_eq_iff hr ((reg_u E).power _),
    Read.pow _ (reg_u E)]
  change (taylorAt E j 0).get _ = (taylorAt E j 0).get _ ^ _
  rw [taylor_u]
  exact (H.taylor_column _ 0).trans (ite_eq_left rfl)

lemma column_translate (i : Coord d j) :
    shift i.1.val (H.column i) = H.column (0,i.2) := by
  apply H.unique (H.shift_grid _ (H.column_fits _)) (H.column_fits _)
  funext k
  rw [input_apply, taylor_shift, input_apply, show k.1.val + i.1.val = (k.1+i.1).val from rfl,
    H.taylor_column i (k.1 + i.1), taylor_column]
  simp

variable {K : Amb}

structure Based (K : Amb) (H : Packet E d j) : Prop where
  point : H.b ∈ Defined E K
  grid_le : grid d ≤ Defined E K

variable {H}

lemma Based.grid (h : H.Based K) (t : Grid d) : t.val ∈ Defined E K :=
  h.grid_le t.property

lemma Based.galois (h : H.Based K) (hf : f.Fits H.poles) {s} (hs : Fixes s K) :
    (FF.galois s f).Fits H.poles := by
  intro Q
  obtain ⟨Q,rfl⟩ := (E.auto s).surjective Q
  have he : H.poles (E.auto s Q) = H.poles Q := by
    rw [poles_apply, poles_apply]
    have : H.b + d • E.auto s Q = E.auto s (H.b + d • Q) := by
      rw [map_add, map_nsmul, h.point s hs]
    simp only [this, map_eq_zero_iff _ (E.auto s).injective]
  rw [van_galois, he]
  exact hf Q

lemma Based.column (h : H.Based K) (i) : (H.column i).Based K := by
  intro s hs
  apply H.unique (h.galois (H.column_fits i) hs) (H.column_fits i)
  funext k
  rw [input_apply, ← h.grid k.1 s hs, Chart.taylor_galois, cf_extend,
    ← input_apply _ k, input_column]
  simp [Pi.single_apply]

end Packet
end OAI.NumberTheory.ShaFiniteness.Jets
