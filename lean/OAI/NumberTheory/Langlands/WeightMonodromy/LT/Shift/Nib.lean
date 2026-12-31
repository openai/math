module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Reel
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Blend

/-!
# Programming the pen

Pivotal monomial coordinates. The kicking pulse addresses
exactly the pivot slot, switching it from zero to the detected
Taylor combination.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift

open ArithmeticGeometry.Langlands

open Real Word Incidence Incidence.Packets Packets.Smooth Panel RankMotion
open scoped Ac Classical
open _root_.NumberField

local notation "G" => AbsGal ℚ
variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable (c : Codec E K) (R : Rows G K)
variable {a b n k N : ℕ}
variable {L₀ L : GField} {l : L₀ ≤ L} {bad : Set (FinPlace ℚ)}
variable {η μ T r A B d ε : ℝ}


structure Nib (E : Type) [Field E] [NumberField E] (k : ℕ) where
  p : Pivot (Slot E k)
  row : Axis E
  u : ℝ
  d : ℝ

namespace Nib

open SetTheory.Langlands

variable (b₀ : Nib E k)

def W (s : ℝ) := (exp s - 1)/b₀.d

def readout : 𝓞 E →+ ℝ where
  toFun x := coords x b₀.row / b₀.u
  map_zero' := by simp
  map_add' _ _ := by simp [add_div]

def here : ℤ →+ Cell (Slot E k) N where
  toFun z := Pi.single b₀.p.i z
  map_zero' := by simp
  map_add' _ _ := by simp [Pi.single_add]

def cast (s : ℝ) (m : Word K a) : Cell (Slot E k) N :=
  store N (b₀.p.write (stream c k (b₀.W s) m))

def target (s : ℝ) (m : Word K a) :=
  b₀.p.w ⬝ᵥ stream c k (b₀.W s) m

def pen (a n N : ℕ) : Pen K a n (ZMod N) (Cell (Slot E k) N) where
  eye :=
    { tap := Pi.evalAddMonoidHom _ b₀.p.i
      plug := fun x => Pi.single b₀.p.i x
      tap_plug _ := Pi.single_eq_same ..
      plug_zero := by simp }
  F x := b₀.here ⌊b₀.readout (c.τ x)⌋
  τ s m := b₀.cast c s m - b₀.here ⌊b₀.target c s m⌋
  σ := b₀.cast c

def tolls (k : ℕ) : ℕ :=
  1 + c.carry * count 3 * count 3 + Pivot.upFee (Slot E k) +
    Pivot.overFee (Slot E k) (strength k) + c.carryBound 1 * count 4

theorem tolls_one : 1 ≤ tolls c k := by unfold tolls; omega

theorem adds : FewAdd (tolls c k) (b₀.pen c a n N).F := by
  change FewAdd _ (fun x => b₀.here ⌊b₀.readout (c.τ x)⌋)
  exact (((few_floor.precomp b₀.readout).comp (c.fewAdd_τ n)).postcomp (b₀.here (N := N))).weaken
    (by unfold tolls; omega)

theorem blind (s m) :
    (b₀.pen c a n N).eye.tap ((b₀.pen c a n N).τ s m) = 0 := by
  simp [pen, cast, store, snap, here, target, Pivot.write]

def decode (s t : ℝ) (w : ℤ) (u : Fin k → Word K a) (z : Cell (Slot E k) N) :
    U K (Fin k) a :=
  reduceBy c u (blend w 1 (b₀.p.unpack (blend s t) z))

theorem near [NeZero N] {s t x : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) (w z : ℤ) (u v : Fin k → Word K a)
    (room : ∀ m : Word K a, 2*(‖b₀.p.write (stream c k (b₀.W x) m)‖+1)<N)
    (shift : ∀ (m : Word K a) l,
      |stream c k (s+t*b₀.W x) m l - stream c k (z-w) m l| ≤ 1)
    (link : ∀ j, u j * z^j.val = v j) :
    Decodes (tolls c k) (b₀.decode c s t w u) ((b₀.pen c a n N).σ x) v := by
  constructor
  · unfold decode
    exact (((b₀.p.few_unpack (N := N) (blend s t)).postcomp (blend w 1)).postcomp
      (reduceBy c u)).weaken (by unfold tolls; omega)
  · have h := b₀.p.few_unpack_store (blend s t) _ (iray c k (z-w)) room
      (by unfold strength; positivity) (norm_blend hs ht)
      (fun m l => by rw [blend_stream, iray_cast, Int.cast_sub]; exact shift m l)
    refine (((h.map (blend w 1)).map (reduceBy c u)).weaken
      (show _ ≤ tolls c k by unfold tolls; omega)).congr fun m => ?_
    have e : reduceBy c u (iray c k z m) = m • v := by
      funext j
      rw [reduceBy_iray, link]; rfl
    rw [map_sub, blend_iray, map_sub, e]
    rfl

lemma strike_plug (ha : a ≤ n) (g : G) (θ : Rod R n) (z : 𝓞 E)
    (lift : θ ⬝ᵥ redVec n (R.col g) = c.red n z)
    (m : Word K a) :
    strike R θ ((pull c R ha g).plug m) = c.red n (z*c.τ m) := by
  change θ ⬝ᵥ (c.red n (c.τ m) • redVec n (R.col g)) = _
  rw [dotProduct_smul, lift, smul_eq_mul, mul_comm, map_mul]

theorem delivered (ha : a ≤ n) (g : G) (s : ℝ) (θ : Rod R n) (z : 𝓞 E)
    (lift : θ ⬝ᵥ redVec n (R.col g) = c.red n z)
    (room : ∀ m : Word K a, house ((z * c.τ m : 𝓞 E):E) ≤ c.base^n)
    (final : Bool)
    (strike_ok : ∀ m : Word K a, |b₀.readout (z * c.τ m) -
      (if final then b₀.target c s m else 0)| ≤ 1) :
    let p := b₀.pen c a n N
    Delivered c R p.F (strike R θ) ha g (p.τ s) (if final then p.σ s else p.τ s) (tolls c k) := by
  intro p
  let liftWord (m : Word K a) := c.τ (c.red n (z*c.τ m))
  let want (m : Word K a) := if final then b₀.target c s m else 0
  let spill (m : Word K a) := ⌊b₀.readout (liftWord m - z*c.τ m)⌋
  have carry : Few (c.carryBound 1) spill :=
    (c.few_τ_red (n := n) (T := 1) (f := fun m : Word K a => z*c.τ m) (by simpa using room)).map
      (fun v => ⌊b₀.readout v⌋)
  have h : Few (count 4) (fun m => ⌊b₀.readout (liftWord m)⌋ - ⌊want m⌋ - spill m) := by
    apply few_count
    intro m
    dsimp only [spill]
    rw [map_sub]
    have ok : |b₀.readout (z*c.τ m) - want m| ≤ 1 := strike_ok m
    rw [Int.cast_sub, Int.cast_sub, abs_le]
    constructor <;> linarith only [abs_le.mp ok,
      abs_le.mp (fl (b₀.readout (liftWord m))), abs_le.mp (fl (want m)),
      abs_le.mp (fl (b₀.readout (liftWord m)-b₀.readout (z*c.τ m)))]
  refine (((carry.add h).map (b₀.here (N := N))).weaken
    (show _ ≤ tolls c k by unfold tolls; omega)).congr fun m => ?_
  rw [add_sub_cancel, strike_plug c R ha g θ z lift, map_sub]
  by_cases hf : final
  · dsimp only [want, p, pen, liftWord]
    rw [ite_eq_left hf, ite_eq_left hf]
    abel
  · simp [hf, want, p, pen, liftWord]

def desired (s : ℝ) (i : Axis E) :=
  ∑ j : Fin k, b₀.p.w (j, i)* (b₀.W s)^j.val

def received : 𝓞 E →+ Axis E → ℝ where
  toFun z i := actionRow b₀.row z i / b₀.u
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [add_div]

theorem target_formula (s) (m : Word K a) :
    b₀.target c s m = b₀.desired s ⬝ᵥ coords (c.τ m) := by
  rw [target, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  simp [desired, stream, ray, dotProduct, Finset.sum_mul, mul_assoc]

theorem received_formula (z) (m : Word K a) :
    b₀.readout (z*c.τ m) = b₀.received z ⬝ᵥ coords (c.τ m) := by
  simp [readout, coords_mul, dotProduct, received, Finset.sum_div, div_mul_eq_mul_div]

theorem drift (s) (z) (final : Bool) {r}
    (h : ∀ i, |b₀.received z i - (if final then b₀.desired s i else 0)| ≤ r)
    (m : Word K a) :
    |b₀.readout (z*c.τ m) - (if final then b₀.target c s m else 0)| ≤
    Fintype.card (Axis E) * (r * (axisFactor E * (c.C * c.base ^ a))) := by
  let v i := b₀.received z i - (if final then b₀.desired s i else 0)
  have eq : b₀.readout (z*c.τ m) - (if final then b₀.target c s m else 0) = v ⬝ᵥ coords (c.τ m) := by
    rw [received_formula, target_formula]
    by_cases hf : final <;> simp [v, hf, dotProduct, sub_mul, Finset.sum_sub_distrib]
  rw [eq]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul]
  exact mul_le_mul (h i) ((coords_val _ _).trans
    (mul_le_mul_of_nonneg_left (c.house_τ _) (zero_le_one.trans factor_one)))
    (abs_nonneg _) ((abs_nonneg _).trans (h i))

end Nib
end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift
