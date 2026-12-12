module

public import Mathlib.Algebra.Group.Pi.Units
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Top

/-!
# Line bundles on a ringed space

Concrete model: identify each stalk with the ring (discontinuous framing).
We then have a sheaf structure with the property that locally it is just a
(possibly discontinuous) unit times the ring sheaf. Raw sections of every
line bundle all have the same type. The line bundles form an actual commutative
group, while isomorphisms correspond to nowhere-vanishing sections of quotients.

For ergonomic calculations we recommend working directly with regularity
predicates `L.RegAt`, `L.RegOn`, `L.Reg` on raw sections. To construct a line bundle
from local data, use `LineBundle.Atlas`. For extensionality it suffices to exhibit a
common local frame around each point (see `LineBundle.ext_frame`).

Also defines `ModSh.twist` on modules (same stalks, twisted regularity).
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence
noncomputable section
open Filter Topology

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}

structure LineBundle (R : RingSh (TopSite X)) where
  sheets : TopSheets (fun x : X => R x)
  trivialization (x : X) :
    ∃ u : R.Rawˣ, ∀ᶠ y in 𝓝 x, ∀ s, sheets.RegAt y s ↔ R.RegAt y (↑(u⁻¹) * s)

namespace LineBundle

abbrev RegAt (L : LineBundle R) (x : X) (s : R.Raw) := L.sheets.RegAt x s
def RegOn (L : LineBundle R) (W : Set X) (s : R.Raw) := ∀ ⦃x⦄, x ∈ W → L.RegAt x s
def Reg (L : LineBundle R) (s : R.Raw) := ∀ x, L.RegAt x s

variable {L M : LineBundle R} {s t : R.Raw} {u v : R.Rawˣ} {x : X} {U : Set X}

theorem exists_frame (L : LineBundle R) (x : X) : ∃ u : R.Rawˣ, L.RegAt x u := by
  obtain ⟨u, hu⟩ := L.trivialization x
  refine ⟨u, (hu.self_of_nhds u).mpr ?_⟩
  rw [Units.inv_mul]
  exact R.regAt_one x

theorem RegAt.left_mul (hs : L.RegAt x s) (ht : R.RegAt x t) :
    L.RegAt x (t * s) := by
  obtain ⟨u, hu⟩ := L.trivialization x
  apply (hu.self_of_nhds _).mpr
  rw [mul_left_comm]
  exact ht.mul ((hu.self_of_nhds _).mp hs)

theorem isUnit_apply (u : R.Rawˣ) (x : X) : IsUnit (u.val x) :=
  u.isUnit.map (Pi.evalRingHom R x)

theorem RegAt.mul_frame_iff (hu : L.RegAt x u) :
    L.RegAt x (s * u.val) ↔ R.RegAt x s :=
  ⟨Sheets.regAt_reflect (f := fun y z => z * u.val y) (fun _ => hu.left_mul)
    (Eventually.of_forall fun y => (isUnit_apply u y).isRegular.right),
    hu.left_mul⟩

theorem RegAt.frame_iff (hu : L.RegAt x u) :
    L.RegAt x s ↔ R.RegAt x (↑(u⁻¹) * s) := by
  rw [← hu.mul_frame_iff, mul_comm _ u.val, Units.mul_inv_cancel_left]

theorem RegAt.eventually (h : L.RegAt x s) : ∀ᶠ y in 𝓝 x, L.RegAt y s :=
  Sheets.RegAt.eventually h

theorem RegAt.congr (h : L.RegAt x s) (e : ∀ᶠ y in 𝓝 x, s y = t y) :
    L.RegAt x t :=
  Sheets.RegAt.congr h e

theorem RegAt.exists_regOn (h : L.RegAt x s) :
    ∃ U : TopologicalSpace.Opens X, x ∈ U ∧ L.RegOn U s :=
  Sheets.RegAt.exists_regOn h

@[ext]
theorem ext (h : ∀ x s, L.RegAt x s ↔ M.RegAt x s) : L = M := by
  have : L.sheets = M.sheets := Sheets.eq_of_regAt h
  cases L; cases M; exact (LineBundle.mk.injEq ..).mpr this

theorem ext_frame (h : ∀ x, ∃ u : R.Rawˣ, L.RegAt x u ∧ M.RegAt x u) : L = M :=
  ext fun x _ =>
    let ⟨_, h₁, h₂⟩ := h x
    h₁.frame_iff.trans h₂.frame_iff.symm

@[simp] theorem regAt_zero (L : LineBundle R) (x : X) : L.RegAt x 0 := by
  obtain ⟨u, hu⟩ := L.exists_frame x
  rw [hu.frame_iff, mul_zero]
  exact R.regAt_zero x

theorem RegAt.add (hs : L.RegAt x s) (ht : L.RegAt x t) : L.RegAt x (s + t) := by
  obtain ⟨u, hu⟩ := L.exists_frame x
  rw [hu.frame_iff, mul_add]
  exact (hu.frame_iff.mp hs).add (hu.frame_iff.mp ht)

theorem RegAt.neg (hs : L.RegAt x s) : L.RegAt x (-s) := by
  obtain ⟨u, hu⟩ := L.exists_frame x
  rw [hu.frame_iff, mul_neg]
  exact (hu.frame_iff.mp hs).neg

instance (L : LineBundle R) : L.sheets.Additive where
  zero := Sheets.global_of_regAt (L.regAt_zero)
  add := Sheets.map₂_of_regAt fun _ _ _ => RegAt.add
  neg := Sheets.map_of_regAt fun _ _ => RegAt.neg

instance (L : LineBundle R) : R.sheets.HasSMul L.sheets where
  smul := Sheets.map₂_of_regAt fun _ _ _ h h' => RegAt.left_mul h' h

theorem RegAt.sub (hs : L.RegAt x s) (ht : L.RegAt x t) : L.RegAt x (s - t) :=
  Sheets.RegAt.sub hs ht

theorem regAt_sum {ι : Type*} {I : Finset ι} {f : ι → R.Raw}
    (h : ∀ i ∈ I, L.RegAt x (f i)) : L.RegAt x (∑ i ∈ I, f i) :=
  Sheets.regAt_sum h

@[implicit_reducible]
def toMod (L : LineBundle R) : ModSh R where
  stalk := R
  sheets := L.sheets
  good_zero := L.sheets.good_zero _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_smul := Sheets.Good.smul

@[simp] theorem toMod_regAt : L.toMod.RegAt x s ↔ L.RegAt x s := Iff.rfl
@[simp] theorem toMod_regOn : L.toMod.RegOn U s ↔ L.RegOn U s := Iff.rfl

instance : One (LineBundle R) :=
  ⟨⟨R.sheets, fun _ => ⟨1, Eventually.of_forall fun _ _ => by
    rw [inv_one, Units.val_one, one_mul]⟩⟩⟩

@[simp] theorem toMod_one : (1 : LineBundle R).toMod = R.self := rfl
@[simp] theorem one_regAt : (1 : LineBundle R).RegAt x s ↔ R.RegAt x s := Iff.rfl
@[simp] theorem one_regOn : (1 : LineBundle R).RegOn U s ↔ R.RegOn U s := Iff.rfl

theorem regAt_one (R : RingSh (TopSite X)) (x : X) :
    (1 : LineBundle R).RegAt x 1 :=
  R.regAt_one x

/-- Local frames with regular transition functions define a line. -/
structure Atlas (R : RingSh (TopSite X)) where
  Frame (x : X) (u : R.Rawˣ) : Prop
  eventually {x : X} {u : R.Rawˣ} : Frame x u → ∀ᶠ y in 𝓝 x, Frame y u
  cover (x : X) : ∃ u, Frame x u
  compat {x : X} {u v : R.Rawˣ} : Frame x u → Frame x v → R.RegAt x (↑(u⁻¹) * v.val)

def atlas (L : LineBundle R) : Atlas R where
  Frame x u := L.RegAt x u
  eventually := RegAt.eventually
  cover := L.exists_frame
  compat hu hv := hu.frame_iff.mp hv

namespace Atlas

section

variable (a : Atlas R) (N : ModSh R)

def Twisted (x : X) (n : N.Raw) : Prop :=
  ∃ u, a.Frame x u ∧ N.RegAt x ((u⁻¹).val • n)

variable {a} {N}

theorem twisted_iff {n : N.Raw} (hu : a.Frame x u) :
    a.Twisted N x n ↔ N.RegAt x ((u⁻¹).val • n) := by
  refine ⟨?_, fun h => ⟨u, hu, h⟩⟩
  rintro ⟨v, hv, h⟩
  have := (a.compat hu hv).smul h
  rwa [← mul_smul, mul_assoc, Units.mul_inv, mul_one] at this

variable (a) (N)

def twistData : ModSh.GermData R N where
  RegAt := a.Twisted N
  congr h e := by
    obtain ⟨u, hu, h⟩ := h
    exact ⟨u, hu, h.congr (e.mono fun y hy =>
      congrArg (fun z : N y => (u⁻¹).val y • z) hy)⟩
  eventually h := by
    obtain ⟨u, hu, h⟩ := h
    filter_upwards [a.eventually hu, h.eventually] with _ h₁ h₂ using ⟨u, h₁, h₂⟩
  exists_regAt {x} z := by
    obtain ⟨u, hu⟩ := a.cover x
    obtain ⟨w, hw⟩ := MulAction.surjective (isUnit_apply u x).unit z
    obtain ⟨n, hn, rfl⟩ := N.exists_regAt w
    exact ⟨u.val • n, ⟨u, hu, by rwa [← mul_smul, Units.inv_mul, one_smul]⟩, hw⟩
  local_eq h h' e := by
    obtain ⟨u, hu, h⟩ := h
    exact (h.eventuallyEq ((twisted_iff hu).mp h')
      (by rw [Pi.smul_apply', Pi.smul_apply', e])).mono fun y hy =>
        MulAction.injective (isUnit_apply (u⁻¹) y).unit hy
  zero {x} := by
    obtain ⟨u, hu⟩ := a.cover x
    exact ⟨u, hu, by rw [smul_zero]; apply N.regAt_zero⟩
  add h h' := by
    obtain ⟨u, hu, h⟩ := h
    exact ⟨u, hu, by rw [smul_add]; exact h.add ((twisted_iff hu).mp h')⟩
  neg h := by
    obtain ⟨u, hu, h⟩ := h
    exact ⟨u, hu, by rw [smul_neg]; exact h.neg⟩
  smul h h' := by
    obtain ⟨u, hu, h'⟩ := h'
    exact ⟨u, hu, by rw [smul_comm]; exact h.smul h'⟩

theorem twistData_iff (hu : a.Frame x u) {n : N.Raw} :
    (a.twistData N).sheets.RegAt x n ↔ N.RegAt x ((u⁻¹).val • n) :=
  (a.twistData N).regAt_sheets.trans (twisted_iff hu)

end

/-- Line bundle constructed from local frames. -/
def line (a : Atlas R) : LineBundle R where
  sheets := (a.twistData R.self).sheets
  trivialization x := by
    obtain ⟨u, hu⟩ := a.cover x
    exact ⟨u, (a.eventually hu).mono fun _ hy _ => a.twistData_iff R.self hy⟩

theorem regAt_line (a : Atlas R) (h : a.Frame x u) : a.line.RegAt x u := by
  refine (a.twistData_iff R.self h).mpr ?_
  change R.RegAt _ (↑(u⁻¹) * u.val)
  rw [Units.inv_mul]
  exact R.regAt_one x

end Atlas

end LineBundle

/-- Twist of a module by a line bundle. -/
abbrev ModSh.twist (M : ModSh R) (L : LineBundle R) : ModSh R :=
  { (L.atlas.twistData M).modSh with
    stalk := M
    instAddCommGroup := M.instAddCommGroup
    instModule := M.instModule }

namespace LineBundle

variable {L M : LineBundle R} {s t : R.Raw} {u v : R.Rawˣ} {x : X} {U : Set X}

theorem RegAt.twist_iff (hu : L.RegAt x u) {N : ModSh R} {n : N.Raw} :
    (N.twist L).RegAt x n ↔ N.RegAt x ((u⁻¹).val • n) :=
  L.atlas.twistData_iff N hu

instance : Mul (LineBundle R) :=
  ⟨fun L M => {
    sheets := (M.toMod.twist L).sheets
    trivialization x := by
      obtain ⟨u, hu⟩ := L.exists_frame x
      obtain ⟨v, hv⟩ := M.exists_frame x
      refine ⟨u * v, ?_⟩
      filter_upwards [hu.eventually, hv.eventually] with y hy hy' s
      rw [mul_inv_rev, Units.val_mul, mul_assoc]
      exact (hy.twist_iff (N := M.toMod)).trans hy'.frame_iff
  }⟩

theorem toMod_mul : (L * M).toMod = M.toMod.twist L := rfl

theorem RegAt.line_mul_iff (hu : L.RegAt x u) :
    (L * M).RegAt x s ↔ M.RegAt x (↑(u⁻¹) * s) :=
  hu.twist_iff (N := M.toMod)

theorem RegAt.mul (hs : L.RegAt x s) (ht : M.RegAt x t) :
    (L * M).RegAt x (s * t) := by
  obtain ⟨u, hu⟩ := L.exists_frame x
  rw [hu.line_mul_iff, ← mul_assoc]
  exact ht.left_mul (hu.frame_iff.mp hs)

def invAtlas (L : LineBundle R) : Atlas R where
  Frame x u := L.RegAt x ↑(u⁻¹)
  eventually := RegAt.eventually
  cover x := by
    obtain ⟨u, hu⟩ := L.exists_frame x
    exact ⟨u⁻¹, by rwa [inv_inv]⟩
  compat hu hv := by
    have := hv.frame_iff.mp hu
    rwa [inv_inv, mul_comm] at this

instance : Inv (LineBundle R) := ⟨fun L => L.invAtlas.line⟩

theorem RegAt.inv (hu : L.RegAt x u) :
    (L⁻¹).RegAt x ↑(u⁻¹) :=
  L.invAtlas.regAt_line (show L.RegAt x ↑(u⁻¹⁻¹) by rwa [inv_inv])

instance : CommGroup (LineBundle R) where
  mul_assoc L M N := ext_frame fun x => by
    obtain ⟨u, hu⟩ := L.exists_frame x
    obtain ⟨v, hv⟩ := M.exists_frame x
    obtain ⟨w, hw⟩ := N.exists_frame x
    exact ⟨u * v * w, (hu.mul hv).mul hw, by rw [mul_assoc u]; exact hu.mul (hv.mul hw)⟩
  mul_comm L M := ext_frame fun x => by
    obtain ⟨u, hu⟩ := L.exists_frame x
    obtain ⟨v, hv⟩ := M.exists_frame x
    exact ⟨u * v, hu.mul hv, by rw [mul_comm u]; exact hv.mul hu⟩
  one_mul L := ext_frame fun x => by
    obtain ⟨u, hu⟩ := L.exists_frame x
    exact ⟨u, by simpa only [one_mul] using (regAt_one R x).mul hu, hu⟩
  mul_one L := ext_frame fun x => by
    obtain ⟨u, hu⟩ := L.exists_frame x
    exact ⟨u, by simpa only [mul_one] using hu.mul (regAt_one R x), hu⟩
  inv_mul_cancel L := ext_frame fun x => by
    obtain ⟨u, hu⟩ := L.exists_frame x
    exact ⟨1, by simpa only [Units.inv_mul, Units.val_one] using hu.inv.mul hu, regAt_one R x⟩

theorem RegAt.pow (hs : L.RegAt x s) (n : ℕ) :
    (L ^ n).RegAt x (s ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact regAt_one R x
  | succ _ ih => rw [pow_succ, pow_succ]; exact ih.mul hs

theorem RegAt.zpow (hu : L.RegAt x u) (n : ℤ) :
    (L ^ n).RegAt x ↑(u ^ n) := by
  have h (k : ℕ) : (L ^ k).RegAt x ↑(u ^ k) := by
    rw [Units.val_pow_eq_pow_val]
    exact hu.pow _
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using h n
  | negSucc n => simpa only [zpow_negSucc] using (h (n+1)).inv

theorem regAt_prod {ι : Type*} {I : Finset ι} {N : ι → LineBundle R} {f : ι → R.Raw}
    (h : ∀ i ∈ I, (N i).RegAt x (f i)) :
    (∏ i ∈ I, N i).RegAt x (∏ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact regAt_one R x
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem RegAt.exists_inv (hs : L.RegAt x s) (h : IsUnit (s x)) :
    ∃ t, (L⁻¹).RegAt x t ∧ ∀ᶠ y in 𝓝 x, s y * t y = 1 := by
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp h
  obtain ⟨t, ht, rfl⟩ := (L⁻¹).sheets.exists_regAt v
  have := hs.mul ht
  rw [mul_inv_cancel] at this
  exact ⟨t, ht, this.eventuallyEq (regAt_one R x) hv⟩

theorem RegAt.eventually_isUnit (hs : L.RegAt x s) (h : IsUnit (s x)) :
    ∀ᶠ y in 𝓝 x, IsUnit (s y) :=
  let ⟨_, _, e⟩ := hs.exists_inv h
  e.mono fun _ hy => isUnit_iff_exists_inv.mpr ⟨_, hy⟩

theorem RegAt.of_mul (h : (L * M).RegAt x (s * t)) (hs : L.RegAt x s)
    (hu : IsUnit (s x)) : M.RegAt x t := by
  obtain ⟨a, ha, e⟩ := hs.exists_inv hu
  have := ha.mul h
  rw [inv_mul_cancel_left] at this
  exact this.congr (e.mono fun y hy => by
    rw [Pi.mul_apply, Pi.mul_apply, ← mul_assoc, mul_comm _ (s y), hy, one_mul])

section unitize

variable {ι : Type*} {A : ι → Type*} [∀ i, Monoid (A i)]

open Classical in
/-- Modify a family to be pointwise a unit, keeping values where already a unit. -/
def unitize (f : ∀ i, A i) : (∀ i, A i)ˣ :=
  (show IsUnit (fun i => if IsUnit (f i) then f i else 1) from
    Pi.isUnit_iff.mpr <| by
      intro i
      split
      · assumption
      · exact isUnit_one).unit

open Classical in
theorem unitize_apply {f : ∀ i, A i} {i} (h : IsUnit (f i)) :
    (unitize f).val i = f i :=
  ite_eq_left h

end unitize

theorem RegAt.unitize (hs : L.RegAt x s) (h : IsUnit (s x)) :
    L.RegAt x ↑(unitize s) :=
  hs.congr ((hs.eventually_isUnit h).mono fun _ hy => (unitize_apply hy).symm)

theorem ext_unit (h : ∀ x, ∃ s, L.RegAt x s ∧ M.RegAt x s ∧ IsUnit (s x)) : L = M :=
  ext_frame fun x =>
    let ⟨_, h₁, h₂, h₃⟩ := h x
    ⟨_, h₁.unitize h₃, h₂.unitize h₃⟩

@[simp] theorem regOn_zero (L : LineBundle R) (U : Set X) : L.RegOn U 0 :=
  fun x _ => L.regAt_zero x

theorem RegOn.add (hs : L.RegOn U s) (ht : L.RegOn U t) :
    L.RegOn U (s + t) :=
  fun _ hx => (hs hx).add (ht hx)

theorem RegOn.neg (hs : L.RegOn U s) : L.RegOn U (-s) :=
  fun _ hx => (hs hx).neg

theorem RegOn.sub (hs : L.RegOn U s) (ht : L.RegOn U t) :
    L.RegOn U (s - t) :=
  fun _ hx => (hs hx).sub (ht hx)

theorem regOn_one (R : RingSh (TopSite X)) (U : Set X) :
    (1 : LineBundle R).RegOn U 1 :=
  fun x _ => regAt_one R x

theorem RegOn.mul (hs : L.RegOn U s) (ht : M.RegOn U t) :
    (L * M).RegOn U (s * t) :=
  fun _ hx => (hs hx).mul (ht hx)

theorem RegOn.pow (hs : L.RegOn U s) (n : ℕ) :
    (L ^ n).RegOn U (s ^ n) :=
  fun _ hx => (hs hx).pow n

theorem RegOn.inv (hu : L.RegOn U u) :
    (L⁻¹).RegOn U ↑(u⁻¹) :=
  fun _ hx => (hu hx).inv

theorem RegOn.zpow (hu : L.RegOn U u) (n : ℤ) :
    (L ^ n).RegOn U ↑(u ^ n) :=
  fun _ hx => (hu hx).zpow n

theorem regOn_sum {ι : Type*} {I : Finset ι} {f : ι → R.Raw}
    (h : ∀ i ∈ I, L.RegOn U (f i)) : L.RegOn U (∑ i ∈ I, f i) :=
  fun _ hx => regAt_sum fun i hi => h i hi hx

theorem regOn_prod {ι : Type*} {I : Finset ι} {N : ι → LineBundle R} {f : ι → R.Raw}
    (h : ∀ i ∈ I, (N i).RegOn U (f i)) :
    (∏ i ∈ I, N i).RegOn U (∏ i ∈ I, f i) :=
  fun _ hx => regAt_prod fun i hi => h i hi hx

theorem RegOn.left_mul (hs : L.RegOn U s) (ht : R.RegOn U t) :
    L.RegOn U (t * s) :=
  fun _ hx => (hs hx).left_mul (ht hx)

@[simp] theorem reg_zero (L : LineBundle R) : L.Reg 0 :=
  fun x => L.regAt_zero x

theorem Reg.add (hs : L.Reg s) (ht : L.Reg t) :
    L.Reg (s + t) :=
  fun x => (hs x).add (ht x)

theorem Reg.neg (hs : L.Reg s) : L.Reg (-s) :=
  fun x => (hs x).neg

theorem Reg.sub (hs : L.Reg s) (ht : L.Reg t) :
    L.Reg (s - t) :=
  fun x => (hs x).sub (ht x)

theorem reg_one (R : RingSh (TopSite X)) :
    (1 : LineBundle R).Reg 1 :=
  fun x => regAt_one R x

theorem Reg.mul (hs : L.Reg s) (ht : M.Reg t) :
    (L * M).Reg (s * t) :=
  fun x => (hs x).mul (ht x)

theorem Reg.pow (hs : L.Reg s) (n : ℕ) :
    (L ^ n).Reg (s ^ n) :=
  fun x => (hs x).pow n

theorem Reg.inv (hu : L.Reg u) :
    (L⁻¹).Reg ↑(u⁻¹) :=
  fun x => (hu x).inv

theorem Reg.zpow (hu : L.Reg u) (n : ℤ) :
    (L ^ n).Reg ↑(u ^ n) :=
  fun x => (hu x).zpow n

theorem reg_sum {ι : Type*} {I : Finset ι} {f : ι → R.Raw}
    (h : ∀ i ∈ I, L.Reg (f i)) : L.Reg (∑ i ∈ I, f i) :=
  fun x => regAt_sum fun i hi => h i hi x

theorem reg_prod {ι : Type*} {I : Finset ι} {N : ι → LineBundle R} {f : ι → R.Raw}
    (h : ∀ i ∈ I, (N i).Reg (f i)) :
    (∏ i ∈ I, N i).Reg (∏ i ∈ I, f i) :=
  fun x => regAt_prod fun i hi => h i hi x

theorem Reg.left_mul (hs : L.Reg s) (ht : ∀ x, R.RegAt x t) :
    L.Reg (t * s) :=
  fun x => (hs x).left_mul (ht x)

theorem RegOn.mono (hs : L.RegOn U s) {V} (i : V ⊆ U) : L.RegOn V s :=
  fun _ hx => hs (i hx)

theorem RegOn.congr (hs : L.RegOn U s) (ho : IsOpen U) (e : ∀ x ∈ U, s x = t x) :
    L.RegOn U t :=
  Sheets.RegOn.congr hs ho e

theorem RegOn.unitize (hs : L.RegOn U s) (h : ∀ x ∈ U, IsUnit (s x)) :
    L.RegOn U ↑(unitize s) :=
  fun x hx => (hs hx).unitize (h x hx)

theorem Reg.regOn (hs : L.Reg s) (U : Set X) : L.RegOn U s :=
  fun x _ => hs x

@[simp] theorem regOn_univ : L.RegOn Set.univ s ↔ L.Reg s :=
  ⟨fun h x => h (Set.mem_univ x), fun h => h.regOn _⟩

theorem reg_iff_global : L.Reg s ↔ L.sheets.Global s :=
  Sheets.global_iff_regAt.symm

@[simp] theorem sheets_regOn : L.sheets.RegOn U s ↔ L.RegOn U s := Iff.rfl
@[simp] theorem sheets_global : L.sheets.Global s ↔ L.Reg s := reg_iff_global.symm

@[simp] theorem toMod_global : L.toMod.sheets.Global s ↔ L.Reg s :=
  reg_iff_global.symm

def principalAtlas (u : R.Rawˣ) : Atlas R where
  Frame _ v := u = v
  eventually h := Eventually.of_forall fun _ => h
  cover _ := ⟨u, rfl⟩
  compat := by
    rintro x _ _ rfl rfl
    rw [Units.inv_mul]
    exact R.regAt_one x

/-- Change of discontinuous framing by a unit.
`principal R u * L` is obtained from `L` via multiplication by `u`. -/
def principal (R : RingSh (TopSite X)) : R.Rawˣ →* LineBundle R where
  toFun u := (principalAtlas u).line
  map_one' := ext_frame fun x => ⟨1, Atlas.regAt_line _ rfl, regAt_one R x⟩
  map_mul' u v := ext_frame fun _ =>
    ⟨u * v, Atlas.regAt_line _ rfl,
      ((principalAtlas u).regAt_line rfl).mul ((principalAtlas v).regAt_line rfl)⟩

theorem reg_principal (R : RingSh (TopSite X)) (u : R.Rawˣ) : (principal R u).Reg u :=
  fun _ => (principalAtlas u).regAt_line rfl

theorem Reg.eq_principal (h : L.Reg u) : L = principal R u :=
  ext_frame fun x => ⟨u, h x, reg_principal R u x⟩

theorem principal_mul_eq_iff :
    principal R u * L = M ↔ (M / L).Reg u := by
  constructor
  · rintro rfl
    rw [mul_div_cancel_right]
    exact reg_principal R u
  · exact fun h => (div_eq_iff_eq_mul.mp h.eq_principal).symm

@[simp]
theorem regAt_principal_mul :
    (principal R u * L).RegAt x (u.val * s) ↔ L.RegAt x s := by
  rw [(reg_principal R u x).line_mul_iff, Units.inv_mul_cancel_left]

@[simp]
theorem reg_principal_mul :
    (principal R u * L).Reg (u.val * s) ↔ L.Reg s :=
  forall_congr' fun _ => regAt_principal_mul

/-- The equivalence relation of being isomorphic as line bundles. -/
def Isomorphic (L M : LineBundle R) : Prop :=
  ∃ u, principal R u * L = M

namespace Isomorphic

@[refl]
theorem refl (L : LineBundle R) : L.Isomorphic L :=
  ⟨1, by rw [map_one, one_mul]⟩

@[symm]
theorem symm (h : L.Isomorphic M) : M.Isomorphic L := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u⁻¹, by rw [map_inv, inv_mul_cancel_left]⟩

theorem trans {N} (h : L.Isomorphic M) (h' : M.Isomorphic N) :
    L.Isomorphic N := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨v, rfl⟩ := h'
  exact ⟨v * u, by rw [map_mul, mul_assoc]⟩

instance : Trans Isomorphic Isomorphic (@Isomorphic X _ R) := ⟨trans⟩

theorem mul {N P} (h : L.Isomorphic M) (h' : Isomorphic N P) :
    (L * N).Isomorphic (M * P) := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨v, rfl⟩ := h'
  exact ⟨u * v, by rw [map_mul, mul_mul_mul_comm]⟩

theorem inv (h : L.Isomorphic M) : (L⁻¹).Isomorphic M⁻¹ := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u⁻¹, by rw [map_inv, mul_inv]⟩

theorem pow (h : L.Isomorphic M) (n : ℕ) : (L ^ n).Isomorphic (M ^ n) := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u ^ n, by rw [map_pow, mul_pow]⟩

theorem zpow (h : L.Isomorphic M) (n : ℤ) : (L ^ n).Isomorphic (M ^ n) := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u ^ n, by rw [map_zpow, mul_zpow]⟩

end Isomorphic

end LineBundle

end
end OAI.NumberTheory.Transcendence
