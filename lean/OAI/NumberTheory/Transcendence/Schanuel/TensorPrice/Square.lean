module

public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Mask
public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Extension
public import OAI.NumberTheory.Transcendence.Tensor.Robust.Spec
public import OAI.NumberTheory.Transcendence.Tensor.Dual.Separation
public import OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic
import OAI.NumberTheory.Transcendence.Tensor.Price.Width

/-!
# TensorPrice: non-tree and assembly.

Why do wire metrics of these prices realize plane distances? Otherwise
they'd all be trees. Then separation would give an asymptotically cheap
purchase of a crossing by planar pairings; we contradict the six papers'
robust Euclidean price and mesh separator.

Square setup analogous to Tensor/Tropical/Crossing (there for different
prices, building *towards* robust Euclidean price).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor Tensor.WireGeometry
open scoped Classical

open Filter Topology
open scoped Pointwise

namespace Square

abbrev S := Fin 4

/-- Rectangle 3×4 so diagonals are 5. -/
def put : S → Plane :=
  ![!₂[0,0], !₂[3,0], !₂[3,4], !₂[0,4]]

abbrev bridge (a b : S) := (Raw.edge ℚ a b (Fin 2)).obj
abbrev Side₁ := bridge 0 1 * bridge 2 3
abbrev Side₂ := bridge 0 3 * bridge 2 1
abbrev diagonal := (Raw.edge ℚ (0 : S) 2 (Fin 2)).prod (Raw.edge ℚ (1 : S) 3 (Fin 2))
abbrev cross := diagonal.obj

def stock : Set (Obj ℚ S) := {Side₁, Side₂}

lemma distdata :
    dist (put 0) (put 1) = 3 ∧ dist (put 2) (put 3) = 3 ∧
    dist (put 0) (put 3) = 4 ∧ dist (put 2) (put 1) = 4 ∧
    dist (put 0) (put 2) = 5 ∧ dist (put 1) (put 3) = 5 := by
  rw [show put 2 = !₂[3,4] from rfl, show put 3 = !₂[0,4] from rfl]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals rw [EuclideanSpace.dist_eq]
  all_goals apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  all_goals norm_num [put, Fin.sum_univ_two, Real.dist_eq]

lemma bridge_ne {a b : S} : bridge a b ≠ 0 := Raw.edge_ne _ _ _ _

lemma live : Live stock :=
  ⟨Side₁, .inl rfl, mul_ne_zero bridge_ne bridge_ne⟩

lemma buy (h : ∀ p : Price ℚ S, ¬ NonTree p.d) : AsymptoticSpan cross stock := by
  refine AsymptoticOrder.buy (AsymptoticOrder.of_prices {cross} stock (Set.finite_singleton _) ?_
    ((Set.finite_singleton _).insert _) live ?_) rfl
  · exact ⟨cross, rfl, mul_ne_zero bridge_ne bridge_ne⟩
  rintro p _ (rfl : _ = cross)
  have pair (a b c d : S) : p (bridge a b * bridge c d) = p.d a b + p.d c d :=
    p.mul bridge_ne bridge_ne
  have g : p cross ≤ max (p Side₁) (p Side₂) := by
    unfold cross diagonal Side₁ Side₂
    rw [Raw.prod_obj, pair, pair, pair]
    exact le_of_not_gt fun e => h p ⟨0,2,1,3,e⟩
  rcases le_max_iff.mp g with g|g
  · exact ⟨Side₁, .inl rfl, g⟩
  · exact ⟨Side₂, .inr rfl, g⟩

abbrev Cheap (b : ℝ) (r : Raw ℚ S) :=
  TP (r.lay.map put) (fun i => (r.val i : ℂ)) b

lemma cheap_res {b : ℝ} {r s : Raw ℚ S} (h : Cheap b r) (g : r.obj.Res s.obj) :
    Cheap b s :=
  h.res (Obj.res_obj.mp ((g.map put).base (Rat.castHom ℂ)))

/-- Objects cheap after square placement, also integral and tiny.
Here `f=1` to charge for format size before masking, `f=0` afterwards. -/
def Safe (f a b : ℝ) (x : Obj ℚ S) :=
  ∀ r : Raw ℚ S, r.obj = x →
    (∀ i, ShortEntry (a - f * bits r.X) (r.val i)) ∧ Cheap b r

variable {f a b a' b' : ℝ} {x y : Obj ℚ S}

lemma safe {r : Raw ℚ S} (t : ∀ i, ShortEntry (a - f * bits r.X) (r.val i)) (h : Cheap b r) :
    Safe f a b r.obj := by
  intro s g
  refine ⟨fun i => ?_,cheap_res h (g ▸ Obj.Res.refl _)⟩
  by_cases z : s.obj = 0
  · rw [Raw.obj_zero.mp z]
    exact ShortEntry.zero _
  obtain ⟨e,-,v⟩ := Raw.iso_of g z
  rw [v, bits_congr e]
  exact t _

lemma Safe.mul (h : Safe f a b x) (h' : Safe f a' b' y) :
    Safe f (a + a') (b + b') (x * y) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  obtain ⟨t,c⟩ := h r rfl
  obtain ⟨t',c'⟩ := h' s rfl
  rw [← Raw.prod_obj]
  apply safe
  · rintro ⟨i,j⟩
    have : Nonempty r.X := ⟨i⟩
    have : Nonempty s.X := ⟨j⟩
    change ShortEntry (_ - _ * bits (r.X × s.X)) (r.val i * s.val j)
    rw [bits_prod, mul_add, add_sub_add_comm]
    exact (t _).mul (t' _)
  · change TP ((r.lay.prod _).map _) _ _
    rw [Layout.map_prod]
    exact (c.tmul c').congr fun i => (Rat.cast_mul ..).symm

lemma Safe.one : Safe f 0 0 1 := by
  rw [← Raw.one_obj]
  apply safe
  · intro i
    rw [bits_subsingleton, mul_zero, sub_zero]
    exact ShortEntry.one
  · exact TP.const ((Raw.one ℚ S).lay.map _) (1 : ℚ)

lemma Safe.mask {r s : Raw ℚ S} (h : Safe 1 a b r.obj) (m : Mask r s) : Safe 0 a b s.obj := by
  obtain ⟨t,c⟩ := h r rfl
  refine safe (fun j => ?_) (cheap_res c m.res)
  obtain ⟨k,-,k01,e⟩ := m
  let := Fintype.ofFinite r.X
  rw [e, finsum_eq_sum_of_fintype]
  apply ShortEntry.mono (ShortEntry.sum (a := a - 1 * bits r.X) _ _) (by linarith)
  intro i
  rcases k01 (i,j) with v|v
  · rw [v, Int.cast_zero, mul_zero]
    exact ShortEntry.zero _
  · rw [v, Int.cast_one, mul_one]
    exact t i

lemma bit : bits (Fin 2) = 1 := by norm_num [bits_eq]

lemma safe_bridge {a b : S} (h : dist (put a) (put b) ≤ 4) : Safe 1 2 4 (bridge a b) := by
  apply safe
  · intro i
    change ShortEntry (2-1*bits (Fin 2 × Fin 2)) (wire (Fin 2) ℚ i)
    norm_num [bits_prod, bit]
    unfold wire
    split
    · exact ShortEntry.one
    · exact ShortEntry.zero _
  · change TP ((Layout.wire ..).map put) (fun i => (wire _ ℚ i : ℂ)) _
    simp only [Layout.wire, Layout.map_prod, Layout.map_atom]
    exact ((tp_wire (put a) (put b) (Fin 2)).mono (by rwa [bit, mul_one])).congr
      fun i => by unfold wire; split <;> simp

def SafeAt (f : ℝ) (m : ℕ) (x : Obj ℚ S) :=
  Safe f (4*m) (8*m) x

lemma safeAt_mul {m n : ℕ} (h : SafeAt f m x) (g : SafeAt f n y) : SafeAt f (m+n) (x*y) := by
  simpa [SafeAt,mul_add] using Safe.mul h g

lemma safeAt_one : SafeAt f 0 1 := by
  simpa [SafeAt] using Safe.one (f := f)

lemma stocked {m : ℕ} (h : x ∈ stock^m) : SafeAt 1 m x := by
  induction m generalizing x with
  | zero =>
    rw [pow_zero, Set.mem_one] at h
    exact h.symm ▸ safeAt_one
  | succ m ih =>
    rw [pow_succ] at h
    obtain ⟨y,hy,z,hz,rfl⟩ := h
    apply safeAt_mul (ih hy)
    unfold SafeAt
    rw [show 4 * ((1:ℕ):ℝ) = 2+2 by norm_num, show 8 * ((1:ℕ):ℝ) = 4+4 by norm_num]
    obtain ⟨h₁,h₂,h₃,h₄,-⟩ := distdata
    rcases hz with (rfl|hz)
    · exact (safe_bridge (by linarith)).mul (safe_bridge (by linarith))
    · obtain rfl : z = Side₂ := hz
      exact (safe_bridge h₃.le).mul (safe_bridge h₄.le)

def alphabet : Alpha ℚ S := {p | SafeAt 0 p.1 p.2}

lemma receives : Receives alphabet stock := by
  intro m _ x hx
  obtain ⟨r,rfl⟩ := x.exists_rep
  refine ⟨r,rfl,fun n _ s h => Safe.mask (stocked ?_) h⟩
  rw [Raw.power_obj, pow_mul]
  exact Set.pow_mem_pow hx

lemma safe_word {n : ℕ} (h : x ∈ Words alphabet n) : SafeAt 0 n x :=
  word_induction h safeAt_one (fun _ _ _ g => g) (fun _ _ _ _ => safeAt_mul)

abbrev X := diagonal.X
abbrev I (n : ℕ) := Fin n → X
abbrev layout : Layout Plane X := diagonal.lay.map put
abbrev Y : X → ℂ := tmul (wire (Fin 2) ℂ) (wire (Fin 2) ℂ)
abbrev Yn (n : ℕ) : I n → ℤ := tpow (tmul (wire (Fin 2) ℤ) (wire (Fin 2) ℤ)) n

variable {n : ℕ}

lemma bitsI (n) : bits (I n) = 4*n := by
  change bits (Fin n → (Fin 2 × Fin 2) × Fin 2 × Fin 2) = _
  simp only [bits_fun,bits_prod,bit,Nat.card_fin]
  ring

lemma cardI (n) : (Fintype.card (I n) : ℝ) = 2 ^ (4*n) := by
  rw [← rpow_bits, bitsI, ← Real.rpow_natCast]
  norm_cast

lemma target : IsTarget layout Y 10 := by
  have z := (IsTarget.wire (put 0) (put 2) (Fin 2)).prod
    (IsTarget.wire (put 1) (put 3) (Fin 2))
  obtain ⟨-,-,-,-,d,d'⟩ := distdata
  rw [d,d',bit, mul_one, show (5+5:ℝ) = 10 by norm_num] at z
  change IsTarget (((Layout.wire ..).prod (Layout.wire ..)).map put) _ _
  simpa only [Layout.wire,Layout.map_prod,Layout.map_atom] using z

lemma YnQ (i : I n) : (Yn n i : ℚ) = (diagonal.power n).val i := by
  change _ = tpow (tmul (wire _ ℚ) (wire _ ℚ)) n i
  simp [Yn,tpow,wire,apply_ite]
  refine Finset.prod_congr rfl fun _ _ => ?_
  split_ifs <;> rfl

lemma YnC (i : I n) : (Yn n i : ℂ) = tpow Y n i := by
  simp [Yn,Y,tpow,wire,apply_ite]
  refine Finset.prod_congr rfl fun _ _ => ?_
  split_ifs <;> rfl

lemma width (n) : Width (layout.pow n).supp 7 := by
  obtain ⟨a,b,c,d,-⟩ := distdata
  have h := width_quad (put 0) (put 1) (put 2) (put 3)
  rw [dist_comm (put 3),dist_comm (put 1),a,b,c,d] at h
  norm_num at h
  apply h.subset
  refine (layout.supp_pow n).trans ?_
  rw [layout, Layout.supp_map]
  rintro _ ⟨i,-,rfl⟩
  fin_cases i <;> simp

def GoodSpace (n : ℕ) (V : Submodule ℂ (I n → ℂ)) :=
  ∀ t ∈ V, TP (layout.pow n) t (9*n)

def gap (n : ℕ) (V : Submodule ℂ (I n → ℂ)) :=
  ¬ ∃ z d : I n → ℤ, (fun i => (z i : ℂ)) ∈ V ∧
      ∀ i, |(Yn n i : ℝ) - z i / (↑((2:ℤ)^(22*n)) : ℝ) - ↑((2:ℤ)^(400*n)) * d i| ≤
        (Fintype.card (I n) : ℝ)^2 / 2^(13*n)

lemma far [RobustPrice] : ∀ᶠ n in atTop, ∀ V, GoodSpace n V → gap n V := by
  filter_upwards [RobustPrice.obstruction target (u := 22) (v := 400) (g := 1) (h := 18)
    (by norm_num) (by norm_num) (by norm_num)] with n h
  rintro V good ⟨z,d,mem,close⟩
  apply h
  refine ⟨(fun i => z i / (2:ℂ)^(22*n)), (fun i => (2:ℂ)^(400*n) * d i),
    ?_, ?_, fun i => ⟨_,rfl⟩, fun i => ⟨_,rfl⟩, ?_⟩
  · rw [show (10-1:ℝ)=9 by norm_num]
    apply good
    simp only [div_eq_inv_mul]
    exact V.smul_mem _ mem
  · exact (tp_format (width n) _).mono (by rw [bitsI]; linarith)
  · refine le_trans (Finset.sum_le_sum (g := fun _ =>
      (Fintype.card (I n) : ℝ)^2 / 2^(13*n)) fun i _ => ?_) ?_
    · have t := close i
      rw [← Real.norm_eq_abs, ← Complex.norm_real] at t
      push_cast at t
      rwa [← YnC]
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cardI, ← mul_div_assoc,
        ← pow_mul, ← pow_add, inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add,
        show 4*n + 4*n*2 + n = 13*n by omega]

lemma needle [Arith.TransferLaws] (hn : 0 < n)
    (V : Submodule ℂ (I n → ℂ)) (h : gap n V) :
    ∃ f : I n → ℚ, (∀ i, ShortEntry (413*n) (f i)) ∧
      ∑ i, f i * (diagonal.power n).val i ≠ 0 ∧
      ∀ w : I n → ℚ, (∀ i, ShortEntry (4*n) (w i)) → (fun i => (w i : ℂ)) ∈ V →
        ∑ i, f i * w i = 0 := by
  obtain ⟨f,b,ne,ann⟩ := Dual.mesh_separate V (Yn n) (2^(22*n)) (2^(400*n))
    (by positivity) (by positivity) (2^(13*n)) (2^(4*n)) (by positivity)
    (by rw [cardI, ← pow_add, ← pow_add]; push_cast
        exact pow_lt_pow_right₀ (by norm_num) (by omega)) h
  refine ⟨(fun i => f i),fun i => ShortEntry.int _ ((b i).trans ?_),?_,fun w t m => ?_⟩
  · push_cast
    rw [← pow_add, ← Real.rpow_natCast]
    push_cast
    exact le_of_eq (by ring_nf)
  · rw [← show (fun i => (Yn n i : ℚ)) = (diagonal.power n).val from funext YnQ]
    unfold dotProduct at ne
    beta_reduce
    exact_mod_cast ne
  · have p := ann (fun i => (w i : qbar))
      (fun i => (t i inferInstance).1.map ((Rat.castHom qbar).toIntAlgHom))
      (fun σ i => by
        rw [map_ratCast, ← Real.rpow_natCast]
        push_cast
        exact (t i inferInstance).2 (Rat.castHom ℂ))
      (fun σ => by simpa only [Function.comp_def,map_ratCast] using m)
    apply (Rat.castHom qbar).injective
    simpa [dotProduct] using p

lemma nonTree [Arith.TransferLaws] [RobustPrice] :
    ∃ p : Price ℚ S, NonTree p.d := by
  by_contra! h
  obtain ⟨D,-,sub,bought⟩ := (buy h).mask live receives 413 (by norm_num) (1/8) (by norm_num)
  obtain ⟨n,hn,gaps,tk⟩ := ((eventually_gt_atTop 0).and (far.and bought)).exists
  rw [one_mul, zero_add] at tk
  obtain ⟨W,card,mem,test⟩ := tk (I n) (diagonal.power n).lay (diagonal.power n).val
    (diagonal.power_obj n)
  have hm (w) (hw : w ∈ W) :
      (∀ i, ShortEntry (4*n) (w i)) ∧ TP (layout.pow n) (fun i => (w i : ℂ)) (8*n) := by
    obtain ⟨t,p⟩ := safe_word (words_mono sub (mem w hw)) _ rfl
    rw [zero_mul, sub_zero] at t
    change TP ((Layout.pi (fun _ => diagonal.lay)).map _) _ _ at p
    rw [Layout.map_pi] at p
    exact ⟨t,p⟩
  let G (w : W) (i : I n) := (w.val i : ℂ)
  let V := Submodule.span ℂ (Set.range G)
  have good : GoodSpace n V := by
    intro z m
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp m
    rw [Finset.sum_fn]
    apply (TP.sum (width n) (fun w : W => (hm _ w.2).2.smul (c w))).mono
    have b : bits W ≤ 1/8*n := by
      cases isEmpty_or_nonempty (↥W)
      · rw [bits_subsingleton]; positivity
      · rwa [bits_le_iff, Fintype.card_coe]
    linarith
  obtain ⟨f,t,ne,ann⟩ := needle hn V (gaps _ good)
  exact ne (test f t fun w m => ann w (hm _ m).1
    (Submodule.subset_span (Set.mem_range_self (⟨w,m⟩ : W))))

end Square

lemma plane [Arith.TransferLaws] [RobustPrice] [PriceGeometry] (K : Type) [Field K] [CharZero K] :
    ∃ q : Price K Plane, q.d = dist := by
  obtain ⟨p,h⟩ := Square.nonTree
  have : Cube.Geodesic.Geometry ℚ := ⟨wirelaws (Rat.castHom ℂ), Price.compact, stretch⟩
  obtain ⟨u,e⟩ := Cube.Geodesic.plane p h
  obtain ⟨q,g⟩ := extend_field (Rat.castHom K) u
  exact ⟨q, (extended_d _ u q g).trans e⟩

public theorem of_estimates [Arith.TransferLaws] [RobustPrice] [PriceGeometry] :
    Laws where
  splice := splice
  compare := AsymptoticOrder.of_prices
  wirelaws := wirelaws
  stretch := stretch
  plane K := plane K
  compact := Price.compact
  lift := extend_field
  profile := profile
  summation p := p.summation
  wire p a b _ := p.edge a b
  label p := fun g _ => p.label g
  width_mono p := fun _ _ => p.width_mono
  d_width p := p.d_width
  width_star p := p.width_star
  cost p r := p.cost r
  colocate := Price.colocate
  move := Price.move

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
