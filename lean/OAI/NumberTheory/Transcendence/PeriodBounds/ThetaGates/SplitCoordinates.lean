module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ShiftedGrids
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PlaneCharts
import Mathlib.Algebra.Field.ZMod

/-!
# Split coordinates on shifted grids

SectorChoice/lifting API, split equations and uniqueness, covariance including
carry. Cf. PeriodBounds.StateSpace.Mesh (radix-power integral generator); here we need
the full carry, shift, arbitrary levels and the specific equivalences.
 In particular, the tiny `red_token` proof
is as in PadicLogarithms.Spectrum's `cast_freq` (not bringing in the imports
for it); `zPair` uses the same Fin-pair encoding as, e.g.,
MumfordTate.B.PacketPartition.
-/

@[expose] public section

noncomputable section

open Metric Filter Set
open scoped Matrix MatrixGroups Topology UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

variable {n : ℕ}

lemma inc_neg (a : Plane ℤ) : inc (-a) = -inc a := by ext; simp [inc]

lemma inc_nsmul (n : ℕ) (a : Plane ℤ) :
    inc (n • a) = (n:ℝ) • inc a := by ext; simp [inc]

lemma red_zero (n : ℕ) : red n 0 = 0 := by ext; simp [red]

lemma red_add (n : ℕ) (a b : Plane ℤ) :
    red n (a+b) = red n a + red n b := by ext; simp [red]

lemma red_sub (n : ℕ) (a b : Plane ℤ) :
    red n (a-b) = red n a - red n b := by ext; simp [red]

lemma red_nsmul (n : ℕ) (a : Plane ℤ) : red n (n • a) = 0 := by ext; simp [red]

/-- Standard integer lift. -/
def token (a : Plane (ZMod n)) : Plane ℤ := fun i => (a i).val

lemma inc_token (a : Plane (ZMod n)) : inc (token a) = digit a := by
  ext; simp [inc,token,digit]

lemma red_eq {u v : Plane ℤ} :
    red n u = red n v ↔ ∃ z, inc u = inc v + (n:ℝ) • inc z := by
  simp_rw [← inc_nsmul, ← inc_add, inc_isometry.injective.eq_iff]
  refine ⟨fun e => ?_, ?_⟩
  · choose z h using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp (congrFun e.symm i)
    exact ⟨z, funext fun i => by simpa using (sub_eq_iff_eq_add'.mp (h i))⟩
  · rintro ⟨z,rfl⟩; rw [red_add, red_nsmul, add_zero]

lemma red_token [NeZero n] (a : Plane (ZMod n)) : red n (token a) = a := by
  ext; simp [red,token]

lemma red_eq_digit [NeZero n] {u : Plane ℤ} {a : Plane (ZMod n)} :
    red n u = a ↔ ∃ z, inc u = digit a + (n:ℝ) • inc z := by
  rw [← inc_token, ← red_eq, red_token]

lemma digit_inj [NeZero n] : Function.Injective (digit (n := n)) := by
  intro a b e
  rw [← inc_token, ← inc_token, inc_isometry.injective.eq_iff] at e
  rw [← red_token a, ← red_token b, e]

/-- Vector floor to the pair lattice; its remainder below. -/
def pluck (v : Plane ℝ) : Plane ℤ := fun i => ⌊v i⌋

def residualCoordinate (v : Plane ℝ) : Plane ℝ := v - inc (pluck v)

def unitCell (v : Plane ℝ) : Prop := ∀ i, v i ∈ Ico 0 1

lemma tidbit_unitCell (v) : unitCell (residualCoordinate v) :=
  fun _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

lemma tidbit_add (v) : residualCoordinate v + inc (pluck v) = v := sub_add_cancel ..

lemma pluck_add {v} (hv : unitCell v) (u) : pluck (inc u + v) = u := by
  ext i; simp [pluck,inc,Int.floor_eq_zero_iff.mpr (hv i)]

lemma pluck_unique {v w} (hv : unitCell v) (hw : unitCell w) {u y}
    (e : inc u + v = inc y + w) : u = y ∧ v = w := by
  have h := congrArg pluck e
  rw [pluck_add hv, pluck_add hw] at h
  subst y
  exact ⟨rfl, add_left_cancel e⟩

lemma pluck_red {v w} (hv : unitCell v) (hw : unitCell w) {u y} (z)
    (e : inc u + v = inc y + w + (n:ℝ) • inc z) :
    red n u = red n y ∧ v = w := by
  rw [add_right_comm, ← inc_nsmul, ← inc_add] at e
  obtain ⟨rfl,h⟩ := pluck_unique hv hw e
  exact ⟨by rw [red_add, red_nsmul, add_zero], h⟩

lemma digit_unique [NeZero n] {v w} (hv : unitCell v) (hw : unitCell w)
    (a b : Plane (ZMod n)) (z)
    (e : digit a + v = digit b + w + (n:ℝ) • inc z) :
    a = b ∧ v = w := by
  rw [← inc_token, ← inc_token] at e
  simpa only [red_token] using pluck_red hv hw z e

lemma unitCell_norm {v} (hv : unitCell v) : ‖v‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
    rw [Real.norm_of_nonneg (hv i).1]; exact (hv i).2.le

/-! ## Mesh -/

/-- A mesh of side 1/n in the unit cell, with fixed offset given by `v`. -/
def unitShift (v : Plane ℝ) (x : Plane (ZMod n)) : Plane ℝ :=
  fun i => (digit x i + Int.fract (v i)) / n

lemma frac_eq (x : Plane (ZMod n)) : frac x = unitShift 0 x := by
  ext; simp [frac,unitShift, div_eq_inv_mul]

namespace unitShift

variable [NeZero n] (v : Plane ℝ)

lemma cell (x : Plane (ZMod n)) : unitCell (unitShift v x) := by
  intro i
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  simp only [unitShift,digit]
  have h1 := Int.fract_nonneg (v i)
  refine ⟨by positivity, (div_lt_one hn).mpr ?_⟩
  have : ((x i).val : ℝ) + 1 ≤ n := by exact_mod_cast (x i).val_lt
  linarith only [this, Int.fract_lt_one (v i)]

lemma scale (x : Plane (ZMod n)) :
    (n:ℝ) • unitShift v x = digit x + residualCoordinate v := by
  ext i; exact mul_div_cancel₀ _ (NeZero.ne _ : (n:ℝ) ≠ 0)

lemma sub (x y : Plane (ZMod n)) :
    (n:ℝ) • (unitShift v x - unitShift v y) = digit x - digit y := by
  rw [smul_sub, scale, scale, add_sub_add_right_eq_sub]

lemma inj : Function.Injective (unitShift (n := n) v) := by
  intro x y h
  apply digit_inj
  rw [← sub_eq_zero, ← sub v, h, sub_self, smul_zero]

end unitShift

lemma frac_cell [NeZero n] (x : Plane (ZMod n)) : unitCell (frac x) :=
  frac_eq x ▸ unitShift.cell 0 x

lemma frac_scale [NeZero n] (x : Plane (ZMod n)) :
    (n:ℝ) • frac x = digit x := smul_inv_smul₀ (NeZero.ne _) _

/-! ## Mixed radix -/

/-- General form of `Level.zPair`. Low digit first. -/
def splitResidue (m n : ℕ) [NeZero m] [NeZero n] : ZMod (m*n) ≃ ZMod n × ZMod m :=
  (ZMod.finEquiv _).toEquiv.symm.trans <| finProdFinEquiv.symm.trans <|
    (Equiv.prodComm ..).trans <| Equiv.prodCongr
      (ZMod.finEquiv _).toEquiv (ZMod.finEquiv _).toEquiv

lemma domino_val (m n : ℕ) [NeZero m] [NeZero n] (a : ZMod (m*n)) :
    a.val = (splitResidue m n a).1.val + n * (splitResidue m n a).2.val := by
  obtain ⟨⟨b,c⟩,rfl⟩ := (splitResidue m n).symm.surjective a
  rw [Equiv.apply_symm_apply]
  obtain (_|m) := m; · exact (NeZero.ne 0 rfl).elim
  obtain (_|n) := n; · exact (NeZero.ne 0 rfl).elim
  exact finProdFinEquiv_apply_val ((c : Fin _), (b : Fin _))

def splitResiduePair (m n : ℕ) [NeZero m] [NeZero n] :
    Plane (ZMod (m*n)) ≃ Plane (ZMod n) × Plane (ZMod m) :=
  (Equiv.piCongrRight fun _ => splitResidue m n).trans (Equiv.arrowProdEquivProdArrow ..)

lemma domino_dig (m n : ℕ) [NeZero m] [NeZero n] (a : Plane (ZMod (m*n))) :
    digit a = digit (splitResiduePair m n a).1 + (n:ℝ) • digit (splitResiduePair m n a).2 := by
  ext i
  simpa [digit,splitResiduePair] using congrArg (Nat.cast (R := ℝ)) (domino_val m n (a i))

namespace Level

variable (l : Level) (b : Frame)

lemma coord_mesh :
    l.coord b = unitShift ((l.M:ℝ) • l.shift b) := rfl

lemma coord_cell (f) : unitCell (l.coord b f) := unitShift.cell _ _

lemma coord_inj : Function.Injective (l.coord b) := unitShift.inj _

lemma split_domino (s) :
    l.split b s = splitResiduePair l.N l.M (s + red _ (pluck ((l.M:ℝ) • l.shift b))) := rfl

/-- Split the torus label in fractional notation, normalizing by N on the left. -/
lemma split_frac (s) :
    ∃ v, (l.N:ℝ) • (frac s + frac b.val) =
      digit (l.split b s).2 + l.coord b (l.split b s).1 + (l.N:ℝ) • inc v := by
  let u := (l.M:ℝ) • l.shift b
  obtain ⟨z,h⟩ := (red_eq_digit (n := l.N*l.M) (u := token s + pluck u)).mp
    (by rw [red_add, red_token])
  rw [inc_add, inc_token, domino_dig l.N l.M (_ + _), ← split_domino, Nat.cast_mul] at h
  refine ⟨z, smul_right_injective _ (NeZero.ne (l.M:ℝ)) ?_⟩
  dsimp only
  rw [smul_add (l.N:ℝ), smul_add, smul_smul, mul_comm, ← Nat.cast_mul, frac_scale]
  change digit s + u = _
  rw [smul_add, smul_add, smul_smul, mul_comm (l.M:ℝ), coord_mesh, unitShift.scale]
  change _ = _ + (_ + residualCoordinate u) + _
  rw [residualCoordinate, eq_sub_iff_add_eq.mpr h]
  abel

lemma split_eq {P : ℝ} (hP : P ≠ 0) (s) :
    ∃ v, P • l.spos P s + l.shift b =
      digit (l.split b s).2 + l.coord b (l.split b s).1 + (l.N:ℝ) • inc v := by
  have : P • l.spos P s = (l.N:ℝ) • frac s := by
    rw [spos, frac, smul_smul, smul_smul, Nat.cast_mul]
    congr 1
    field_simp [NeZero.ne (l.N:ℝ)]
  rw [this, shift, ← smul_add]
  exact split_frac ..

end Level

/-! ## Integral transformations -/

abbrev IntegralGridChange := (Matrix Bool Bool ℤ)ˣ

namespace IntegralGridChange

variable (g : IntegralGridChange)

def tilt (R : Type*) [CommRing R] : Equiv.Perm (Plane R) :=
  MulAction.toPerm (Units.map (((Int.castRingHom R).mapMatrix).toMonoidHom) g)

lemma tilt_apply (R : Type*) [CommRing R] (v) :
    tilt g R v = g.val.map (Int.castRingHom R) *ᵥ v := rfl

lemma red_tilt (n) (u) : red n (g.val *ᵥ u) = tilt g _ (red n u) :=
  funext ((Int.castRingHom (ZMod n)).map_mulVec _ _)

lemma inc_tilt (u) : inc (g.val *ᵥ u) = tilt g ℝ (inc u) :=
  funext ((Int.castRingHom ℝ).map_mulVec _ _)

lemma tilt_add {R : Type*} [CommRing R] (u v) :
    tilt g R (u+v) = tilt g R u + tilt g R v := by simp only [tilt_apply, Matrix.mulVec_add]

lemma tilt_smul {R : Type*} [CommRing R] (x : R) (u) :
    tilt g R (x • u) = x • tilt g R u := by simp only [tilt_apply, Matrix.mulVec_smul]

def facetFrame (b : Frame) : Frame :=
  ⟨tilt g _ b.val, by
    have h := (tilt g _).injective.ne b.prop
    rwa [tilt_apply _ _ 0, Matrix.mulVec_zero] at h⟩

lemma digit_tilt [NeZero n] (a : Plane (ZMod n)) :
    ∃ u, tilt g ℝ (digit a) = digit (tilt g _ a) + (n:ℝ) • inc u := by
  rw [← inc_token, ← inc_tilt, ← red_eq_digit, red_tilt, red_token]

lemma frac_tilt [NeZero n] (a : Plane (ZMod n)) :
    ∃ u, tilt g ℝ (frac a) = frac (tilt g _ a) + inc u := by
  obtain ⟨u,h⟩ := digit_tilt g a
  refine ⟨u, smul_right_injective _ (NeZero.ne (n:ℝ)) ?_⟩
  dsimp only
  rw [← tilt_smul, smul_add, frac_scale, frac_scale, h]

variable (l : Level) (b : Frame)

/-- Unpack the transformed label in the new frame. -/
def braid : Equiv.Perm (l.F × l.A) :=
  (l.split b).symm.trans ((tilt g _).trans (l.split (g.facetFrame b)))

/-- Changing frame: fractional part and carry. -/
lemma braid_eq (f : l.F) (a : l.A) :
    let w := tilt g ℝ (l.coord b f)
    l.coord (g.facetFrame b) (g.braid l b (f,a)).1 = residualCoordinate w ∧
    (g.braid l b (f,a)).2 = tilt g _ a + red l.N (pluck w) := by
  intro w
  let p := g.braid l b (f,a)
  let s := (l.split b).symm (f,a)
  -- Transport the split equation by g, compare with the transformed split. Use
  -- uniqueness after adjusting by the target carry per floor of w (`pluck w`).
  obtain ⟨z,h⟩ := l.split_frac b s
  rw [show l.split b s = (f,a) from Equiv.apply_symm_apply ..] at h
  have h := congrArg (tilt g ℝ) h
  obtain ⟨zb,hb⟩ := g.frac_tilt b.val
  obtain ⟨zs,hs⟩ := g.frac_tilt s
  obtain ⟨zp,hp⟩ := l.split_frac (g.facetFrame b) (tilt g _ s)
  change _ = frac (g.facetFrame b).val + _ at hb
  rw [tilt_smul, tilt_add, hs, hb, add_add_add_comm, smul_add, hp, tilt_add, tilt_add,
    ← inc_token (f,a).2, ← inc_tilt, tilt_smul, ← inc_tilt] at h
  have e : inc (token p.2) + l.coord (g.facetFrame b) p.1 =
      inc (g.val *ᵥ token a + pluck w) + residualCoordinate w +
        (l.N:ℝ) • inc (g.val *ᵥ z - zp - (zs + zb)) := by
    rw [inc_token, residualCoordinate, inc_add, inc_sub, inc_sub, inc_add, smul_sub, smul_sub,
      ← add_sub_assoc, ← add_sub_assoc, eq_sub_iff_add_eq, eq_sub_iff_add_eq, add_right_comm]
    refine h.trans ?_
    rw [add_assoc _ (inc (pluck w)), add_sub_cancel]
  obtain ⟨e₁,e₂⟩ := pluck_red (l.coord_cell _ _) (tidbit_unitCell _) _ e
  rw [red_token, red_add, red_tilt, red_token] at e₁
  exact ⟨e₂,e₁⟩

/-- Fractional part itself is transformed by a permutation, since
it doesn't depend on the integer part a. -/
lemma braid_frac :
    ∃ e : Equiv.Perm l.F,
      (∀ f, tilt g ℝ (l.coord b f) =
        l.coord (g.facetFrame b) (e f) + inc (pluck (tilt g ℝ (l.coord b f)))) ∧
      ∀ f a, (g.braid l b (f,a)).1 = e f := by
  let e (f : l.F) := (g.braid l b (f,0)).1
  have key (f a) : (g.braid l b (f,a)).1 = e f :=
    l.coord_inj _ ((g.braid_eq l b f a).1.trans (g.braid_eq l b f 0).1.symm)
  have he : Function.Surjective e := by
    intro y
    obtain ⟨⟨f,a⟩,eq⟩ := (g.braid l b).surjective (y,0)
    exact ⟨f,(key f a).symm.trans (congrArg Prod.fst eq)⟩
  refine ⟨Equiv.ofBijective e (Finite.surjective_iff_bijective.mp he), fun f => ?_, key⟩
  change _ = l.coord _ (g.braid l b (f,0)).1 + _
  rw [(g.braid_eq l b f 0).1, tidbit_add]

lemma mesh :
    ∃ (b' : Frame) (e : Equiv.Perm l.F), ∀ f, ∃ v,
      (g.val.map (Int.castRingHom ℝ)) *ᵥ l.coord b f = l.coord b' (e f) + inc v := by
  obtain ⟨e,he,-⟩ := g.braid_frac l b
  exact ⟨_, e, fun f => ⟨_, he f⟩⟩

end IntegralGridChange

def aspect (γ : SL(2,ℤ)) : IntegralGridChange := motion.toHomUnits γ

lemma aspect_tilt (γ : SL(2,ℤ)) (R : Type*) [CommRing R] :
    (aspect γ).tilt R = LPerm R γ := by
  refine Equiv.ext fun v => ?_
  change ((motion γ).map _) *ᵥ v = _
  rw [map_motion]
  rfl

lemma aspect_frame (γ : SL(2,ℤ)) (b : Frame) :
    (aspect γ).facetFrame b = refract γ b := by
  apply Subtype.ext
  exact DFunLike.congr_fun (aspect_tilt γ _) b.val

lemma refract_level (γ : SL(2,ℤ)) (h : γ ∈ CongruenceSubgroup.Gamma 3) (b) :
    refract γ b = b := by
  apply Subtype.ext
  change motion (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 3)) γ) *ᵥ b.val = _
  rw [show (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 3)) γ) = 1 from h,
    map_one, Matrix.one_mulVec]

lemma Level.shift_change (l : Level) (b) (γ : SL(2,ℤ)) :
    ∃ v, LPerm ℝ γ (l.shift b) =
      l.shift (refract γ b) + (l.N : ℝ) • inc v := by
  obtain ⟨v,h⟩ := (aspect γ).frac_tilt b.val
  refine ⟨v, ?_⟩
  rw [← aspect_tilt, ← aspect_frame, shift, IntegralGridChange.tilt_smul, h, smul_add]
  rfl

lemma Level.carry (l : Level) (b b') (γ : SL(2,ℤ)) (h : refract γ b = b') :
    Nonempty (l.Carry b b' γ) := by
  rw [← aspect_frame] at h
  subst b'
  obtain ⟨e,he,hf⟩ := (aspect γ).braid_frac l b
  let t (f) := pluck ((aspect γ).tilt ℝ (l.coord b f))
  refine ⟨{
    e := e
    t := t
    d f := Equiv.prodCongr ((LPerm _ γ).trans (Equiv.addRight (red _ (t f)))) (Equiv.refl _)
    eqn f := by rw [← aspect_tilt]; exact he f
    wire := fun _ _ _ => rfl
    pixel := ?_
  }⟩
  rintro f ⟨a,j⟩
  rw [faceChange, ← aspect_tilt, ← aspect_tilt]
  exact Prod.ext (hf f a) (Prod.ext ((aspect γ).braid_eq l b f a).2 rfl)

/-! ## Denominators -/

namespace Level

variable (l : Level)

lemma prime_to_three : ¬3 ∣ 2*l.M*l.N := by
  have p : Nat.Prime 3 := Nat.prime_three
  simp [p.dvd_mul, l.threeM, l.threeN]

def shiftedGridIndex (b : Frame) (f : l.F) : Plane ℤ :=
  token f - pluck ((l.M:ℝ) • l.shift b)

lemma cursor_eq (b f) :
    (l.M:ℝ) • l.coord b f = inc (l.shiftedGridIndex b f) + (l.M:ℝ) • l.shift b := by
  rw [coord_mesh, unitShift.scale, residualCoordinate, shiftedGridIndex, inc_sub, inc_token]
  abel

def code (b : Frame) (f : l.F) : Plane ℤ :=
  3 • l.shiftedGridIndex b f + (l.M * l.N) • token b.val

lemma code_eq (b f) : ((3:ℝ)*l.M) • l.coord b f = inc (l.code b f) := by
  rw [← smul_smul, cursor_eq, code, inc_add, inc_nsmul, inc_nsmul,
    inc_token, shift, smul_add, ← frac_scale b.val]
  push_cast
  rw [smul_smul (l.M:ℝ), smul_smul 3, smul_smul, mul_comm _ 3]

lemma denom (b f) : ((3:ℝ)*l.M) • l.coord b f ∈ range inc := ⟨_, (l.code_eq b f).symm⟩

/-- Any nonzero component in the frame gives a witness modulo 3. -/
lemma double_miss {b : Frame} {i} (h : b.val i ≠ 0) (f) (a : ℤ) :
    2 * l.coord b f i ≠ a := by
  intro e
  have ee := congrFun (l.code_eq b f) i
  change _ * l.coord b f i = ((l.code b f i:ℤ):ℝ) at ee
  have : 2 * (l.code b f i) = 3*l.M*a := by
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [← ee, mul_left_comm, e]
  have n : ((2*l.M*l.N:ℕ) : ZMod 3) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff ..).not.mpr l.prime_to_three
  apply mul_ne_zero n h
  have z : (3:ZMod 3) = 0 := rfl
  simpa [code, token, z, mul_assoc] using congrArg (Int.cast (R := ZMod 3)) this

lemma double_not_mem (b f) : (2:ℝ) • l.coord b f ∉ range inc := by
  rintro ⟨a,e⟩
  refine b.prop (funext fun i => by_contra fun h => ?_)
  exact l.double_miss h f (a i) (congrFun e.symm i)

lemma base_shift : l.shift base false = l.N/3 ∧ l.shift base true = 0 := by
  have d : digit base.val = fun i => if i then 0 else 1 := by
    ext i; cases i
    · change ((1:ℕ):ℝ) = 1; simp
    · change ((0:ℕ):ℝ) = 0; simp
  simp [shift, frac, d, div_eq_mul_inv]

lemma first (f) : ∃ j : ℤ, l.coord base f false = (j:ℝ) / l.M + l.N / 3 ∧
      ∀ a : ℤ, 2 * l.coord base f false ≠ a := by
  refine ⟨l.shiftedGridIndex base f false, ?_, l.double_miss (by decide) f⟩
  apply mul_left_cancel₀ (NeZero.ne (l.M:ℝ))
  rw [mul_add, mul_div_cancel₀ _ (NeZero.ne _)]
  rw [← l.base_shift.1]
  exact congrFun (l.cursor_eq base f) false

end Level

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
