module
public import OAI.NumberTheory.Transcendence.Schanuel.Recenter.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Geodesic
import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Crossing

/-!
# Flow and split for recentering

Products place the young coordinate before the old coordinate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Recenter.Proof

open StateSpace Broadcast Circuit CAT Filter
open scoped NNReal Topology

section
variable {Z : Type*} [MetricSpace Z]

def idle (x : Z) : Ray Z where
  path _ := x
  speed := 0
  dist_eq _ _ := by simp

lemma idle_bus (x y : Z) : (idle x).bus y = 0 :=
  tendsto_nhds_unique ((idle x).tendsto_bus y) (by simp [idle])

lemma idle_flow [Space Z] [CompleteSpace Z] (x y : Z) (t : ℝ≥0) :
    (idle x).flow t y = y := by
  rw [eq_comm, ← dist_eq_zero, (idle x).dist_flow]
  simp [idle]

end

variable (B : Broadcast) (X : Type) [Alphabet X]

/-! ## Opposite rays -/

def heat : Ray (B X) where
  path t := B.ghz X 0 t
  speed := √(width X)
  dist_eq s t := by
    apply (sq_eq_sq₀ dist_nonneg (mul_nonneg dist_nonneg (Real.sqrt_nonneg _))).mp
    rw [B.dist_ghz_sq X s.coe_nonneg t.coe_nonneg, mul_pow, Real.sq_sqrt (width_nonneg _)]
    simp [NNReal.dist_eq]

def gold : Ray (B.Late (B.young X)) := (heat B X).map B.isometry_still

def r : Ray (B.Late (B.young X ◇ B.old X)) :=
  (idle (gold B X 0)).pack (B.ancLine X).neg

lemma r_speed : (r B X).speed = √(width X) := by
  apply (sq_eq_sq₀ (r B X).speed_nonneg (Real.sqrt_nonneg _)).mp
  simp [r, idle]

lemma r_apply (s : ℝ≥0) :
    r B X s = gold B X 0 ⊠ B.anc X (-s : ℝ) := rfl

variable [AddCommGroup X]

/-- From X,P to Y,X coordinates: Y=X+P. -/
def g : B.old X ◇ B.young X ⇝ B.young X ◇ B.old X :=
  B.keyG Equiv.addLeft ⨟ swapG

def c : Ray (B.Late (B.young X ◇ B.old X)) :=
  ((idle (B.anc X 0)).pack (gold B X)).map (isometry_run (g B X))

lemma c_speed : (c B X).speed = √(width X) := by
  apply (sq_eq_sq₀ (c B X).speed_nonneg (Real.sqrt_nonneg _)).mp
  change ((idle _).pack (gold B X)).speed ^ 2 = _
  rw [Ray.pack_speed_sq]
  simp only [idle, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  rfl

/-- The two rays are opposite. -/
lemma opposite (s : ℝ≥0) :
    dist (r B X s) (c B X s) = (s+s : ℝ) * √(width X) := by
  rw [r_apply]
  change dist (_ ⊠ _) (run (g B X) (_ ⊠ _)) = _
  rw [g, run_seq, ← run_swap _ (gold B X 0), dist_run]
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (width_nonneg X)]
  apply tendsto_nhds_unique
    ((((B.lim_anc X (-s : ℝ)).pack (B.lim_still (heat B X 0))).dist
      (((B.lim_anc X 0).pack (B.lim_still (heat B X s))).run _)).pow 2)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_bottom (-s : ℝ), eventually_bottom 0] with n hs h
  simpa only [sub_neg_eq_add] using! (B.dist_cross_sq X Equiv.addLeft
    (fun p => (Equiv.addRight p).bijective)
    h le_rfl hs (neg_nonpos.mpr s.coe_nonneg) s.coe_nonneg).symm

lemma bus_sum (x : B.Late (B.young X ◇ B.old X)) :
    0 ≤ (r B X).bus x + (c B X).bus x := by
  refine ge_of_tendsto' (((r B X).tendsto_bus x).add ((c B X).tendsto_bus x)) fun s => ?_
  rw [r_speed, c_speed, ← mul_add]
  refine mul_nonneg (Real.sqrt_nonneg _) ?_
  have h := dist_triangle (r B X s) x (c B X s)
  rw [opposite, dist_comm _ x] at h
  linarith

/-! ## Shear algebra -/

-- On Y,X + fresh X': S adds X into X', U subtracts X' from X.
-- L adds X' into Y, j adds X into Y.
local notation "D" => B.young X ◇ B.old X
local notation "D+" => (D) ◇ B.old X

def pairG (p : Equiv.Perm (X × X)) : (D+) ⇝ (D+) :=
  let old := B.oldZip X X ⨟ B.oldPerm p ⨟ invG (B.oldZip X X)
  assocG ⨟ idG ⨷ old ⨟ invG assocG

def S : (D+) ⇝ (D+) := pairG B X (byKey Equiv.addLeft)

def U : (D+) ⇝ (D+) := pairG B X (swapG (A := X) (B := X) ⨟ shear (id : X → X) ⨟ swapG)

def L : (D+) ⇝ (D+) :=
  swapG ⨟ invG assocG ⨟ B.keyG Equiv.addLeft ⨷ idG ⨟ assocG ⨟ swapG

def j : (D) ⇝ (D) := swapG ⨟ g B X

def j₃ : (D+) ⇝ (D+) := j B X ⨷ idG

def changeG : (D+) ⇝ (D+) :=
  assocG ⨟ idG ⨷ swapG ⨟ invG assocG

lemma js : j₃ B X ⨟ S B X = S B X ⨟ j₃ B X := rfl

lemma ju : j₃ B X ⨟ U B X = U B X ⨟ L B X ⨟ j₃ B X := by
  apply Postcard.ext
  apply Equiv.ext
  rintro ⟨⟨y, x⟩, a⟩
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  change X at x y a
  change (x + y : X) = x - a + (a + y)
  abel

lemma sl : S B X ⨟ L B X = L B X ⨟ S B X ⨟ j₃ B X := by
  apply Postcard.ext
  apply Equiv.ext
  rintro ⟨⟨y, x⟩, a⟩
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  change X at x y a
  exact add_assoc x a y

lemma usu : U B X ⨟ S B X ⨟ U B X =
    idG ⨷ (B.oldPerm (Equiv.neg X)) ⨟ changeG B X := by
  apply Postcard.ext
  apply Equiv.ext
  rintro ⟨⟨y, x⟩, a⟩
  change X at x y a
  change ((y, x-a-(x-a+a)), x-a+a) = ((y, -a), x)
  rw [sub_add_cancel, sub_right_comm, sub_self, zero_sub]

lemma L_fix (t : ℝ≥0) (x : B.Late (B.old X)) :
    run (L B X) ((gold B X t ⊠ x) ⊠ B.anc X t) =
      (gold B X t ⊠ x) ⊠ B.anc X t := by
  have h : run (B.keyG Equiv.addLeft) (B.anc X t ⊠ gold B X t) = _ :=
    B.run_keyG _ t.coe_nonneg le_rfl
  rw [L, run_seq, run_swap, run_seq, run_inv_assoc, run_seq, run_par, run_id, h, run_seq,
    run_assoc, run_swap]
  rfl

variable {B X} {A : StateSpace} (m : B.LimitEmbedding A)

omit [AddCommGroup X] in
lemma pairG_fix {p : Equiv.Perm (X × X)} {x y : A X}
    (h : run p (x ⊠ y) = x ⊠ y) (w : B.Late (B.young X)) :
    run (pairG B X p) ((w ⊠ m.put x) ⊠ m.put y) =
      (w ⊠ m.put x) ⊠ m.put y := by
  unfold pairG
  rw [run_seq, run_assoc, run_seq, run_par, run_id, run_seq, ← m.put_pack,
    run_seq, ← m.put_run, h, m.put_pack, run_inv, run_inv_assoc]

lemma S_fix {x : A X} (hx : Lower 0 x) (w : B.Late (B.young X)) :
    run (S B X) ((w ⊠ m.put x) ⊠ B.anc X 0) = (w ⊠ m.put x) ⊠ B.anc X 0 := by
  rw [← m.put_anchor]
  exact pairG_fix m (hx _) w

lemma U_fix {x : A X} {v : ℝ} (hx : Upper v x) (w : B.Late (B.young X)) :
    run (U B X) ((w ⊠ m.put x) ⊠ B.anc X v) = (w ⊠ m.put x) ⊠ B.anc X v := by
  rw [← m.put_anchor]
  apply pairG_fix
  rw [run_seq, run_swap, run_seq, hx, run_swap]

def z (t : ℝ≥0) (x : A X) : B.Late (D) :=
  run (g B X) (m.put x ⊠ gold B X t)

def y (t : ℝ≥0) (x : A X) : B.Late (D) := (r B X).flow t (z m t x)

lemma z_extra (t : ℝ≥0) (x : A X) (v : ℝ) :
    z m t x ⊠ B.anc X v =
      run (j₃ B X) ((gold B X t ⊠ m.put x) ⊠ B.anc X v) := by
  rw [j₃, run_par, run_id, j, run_seq, run_swap]
  rfl

variable {x : A X} {t : ℝ≥0}

lemma S_z (hx : Lower 0 x) (t : ℝ≥0) :
    run (S B X) (z m t x ⊠ B.anc X 0) = z m t x ⊠ B.anc X 0 := by
  rw [z_extra, ← run_seq, js, run_seq, S_fix m hx]

lemma U_z (hx : Upper t x) :
    run (U B X) (z m t x ⊠ B.anc X t) = z m t x ⊠ B.anc X t := by
  rw [z_extra, ← run_seq, ju, run_seq, U_fix m hx, run_seq, L_fix]

/-- At initial temperature the label change is free (for change-of-law estimate). -/
lemma z_initial (hx : Lower 0 x) :
    z m 0 x = gold B X 0 ⊠ m.put x := by
  have h := congrArg (fun p => run p ((gold B X 0 ⊠ m.put x) ⊠ B.anc X 0)) (sl B X)
  have hl := L_fix B X 0 (m.put x)
  rw [NNReal.coe_zero] at hl
  rw [run_seq, S_fix m hx, hl, run_seq, hl, run_seq, S_fix m hx, ← z_extra] at h
  exact (isometry_pack_right _).injective h.symm

/-! ## Computation after flowing -/

lemma fresh_flow (B : Broadcast) (X : Type) [Alphabet X] (t : ℝ≥0) :
    (B.ancLine X).neg.flow t (B.anc X t) = B.anc X 0 := by
  rw [← (B.ancLine X).shift_neg, ← ancLine_apply, Line.shift_line]
  simp

section
variable [StateSpace.Facts]

include m in
lemma U_r (s : ℝ≥0) (v : ℝ) (hv : -↑s ≤ v) :
    run (U B X) (r B X s ⊠ B.anc X v) = r B X s ⊠ B.anc X v := by
  rw [r_apply, ← m.put_anchor _ (-↑s)]
  exact U_fix m (A.caps_anchor le_rfl hv).upper _

lemma U_y (hx : Upper t x) :
    run (U B X) (y m t x ⊠ B.anc X 0) = y m t x ⊠ B.anc X 0 := by
  let r' := (r B X).pack (B.ancLine X).neg
  have he : r'.map (isometry_run (U B X)) = r' := Ray.ext fun s => U_r m s _ le_rfl
  have hf := r'.flow_map (isometry_run (U B X)) t (z m t x ⊠ B.anc X t)
  rw [he, U_z m hx, Ray.flow_pack, fresh_flow] at hf
  exact hf.symm

lemma US_y (hx : Upper t x) :
    run (U B X) (run (S B X) (y m t x ⊠ B.anc X 0)) =
      run (changeG B X) (y m t x ⊠ B.anc X 0) := by
  have h := congrArg (fun p => run p (y m t x ⊠ B.anc X 0)) (usu B X)
  rw [run_seq, U_y m hx, run_seq, run_seq, run_par, run_id, run_anc] at h
  exact h

lemma bus_S_y (hx : Upper t x) :
    ((r B X).pack (idle (B.anc X 0))).bus
      (run (S B X) (y m t x ⊠ B.anc X 0)) = 0 := by
  let r' := (r B X).pack (idle (B.anc X 0))
  have he : r'.map (isometry_run (U B X)) = r' :=
    Ray.ext fun s => U_r m s _ (neg_nonpos.mpr s.coe_nonneg)
  let fresh := (idle (gold B X 0 ⊠ B.anc X 0)).pack (B.ancLine X).neg
  have hr : fresh.map (isometry_run (changeG B X)) = r' := by
    refine Ray.ext fun s => ?_
    change run (changeG B X) ((_ ⊠ _) ⊠ _) = _
    rw [changeG, run_seq, run_assoc, run_seq, run_par, run_id, run_swap, run_inv_assoc]
    rfl
  change r'.bus _ = 0
  rw [← r'.bus_map (isometry_run (U B X)), he, US_y m hx, ← hr, fresh.bus_map,
    Ray.bus_pack, idle_bus, ← ancLine_apply, Line.neg_bus, zero_mul, zero_add]

end

lemma c_z (t : ℝ≥0) (x : A X) : (c B X).bus (z m t x) = -t * (r B X).speed ^ 2 := by
  rw [c, z, Ray.bus_map, Ray.bus_pack, idle_bus, zero_add, Ray.bus_ray, r_speed]
  rfl

variable [StateSpace.Facts]

/-- Shearing the would-be result preserves the distance allowance and has
Busemann value zero via swap, so is itself the precise flow. -/
lemma S_y (hx : Caps 0 t x) :
    run (S B X) (y m t x ⊠ B.anc X 0) = y m t x ⊠ B.anc X 0 := by
  let r' := (r B X).pack (idle (B.anc X 0))
  have hs : r'.speed = (r B X).speed := by
    apply (sq_eq_sq₀ r'.speed_nonneg (r B X).speed_nonneg).mp
    simp [r', idle]
  have hf : r'.flow t (z m t x ⊠ B.anc X 0) = y m t x ⊠ B.anc X 0 := by
    rw [Ray.flow_pack, idle_flow]
    rfl
  refine Eq.trans (r'.eq_flow ?_ ?_) hf
  · rw [hs, ← S_z m hx.lower t, dist_run, dist_pack_right, y, Ray.dist_flow]
  · rw [hs]
    unfold r'
    rw [bus_S_y m hx.upper, Ray.bus_pack, idle_bus, add_zero, sub_eq_add_neg,
      ← neg_mul, ← c_z m t x]
    exact bus_sum ..

/-- The exact spectator split. -/
lemma splits (hx : Caps 0 t x) :
    ∃ a, y m t x = a ⊠ B.anc X 0 := by
  have h := US_y m hx.upper
  rw [S_y m hx, U_y m hx.upper, changeG] at h
  obtain ⟨a, h'⟩ := Saturated.split (y m t x) (B.anc X 0)
  rw [← h, dist_self, dist_le_zero] at h'
  exact ⟨a, h'⟩

lemma r_y (hx : Caps 0 t x) : (r B X).bus (y m t x) = 0 := by
  obtain ⟨a, h⟩ := splits m hx
  rw [h, r, Ray.bus_pack, idle_bus, ← ancLine_apply, Line.neg_bus, zero_mul, zero_add]

lemma recover (hx : Caps 0 t x) :
    z m t x = (c B X).flow t (y m t x) := by
  apply Ray.eq_flow
  · rw [dist_comm, y, Ray.dist_flow, r_speed, c_speed]
  · have h := bus_sum B X (y m t x)
    rw [r_y m hx, zero_add] at h
    rw [c_z, r_speed, c_speed]
    linarith

lemma r_z (hx : Caps 0 t x) : (r B X).bus (z m t x) = t * (r B X).speed ^ 2 :=
  sub_eq_zero.mp (by rw [← Ray.bus_flow]; exact r_y m hx)

lemma persists (hx : Caps 0 t x) (s : ℝ≥0) :
    y m (t+s) x = y m t x := by
  have hx' : Caps 0 ↑(t+s) x := hx.mono le_rfl (by simp)
  have h : z m t x = (r B X).flow s (z m (t+s) x) := by
    apply Ray.eq_flow
    · rw [z, z, dist_run, dist_pack_left, (gold B X).dist_eq, r_speed]
      rw [show dist (t+s) t = s by simp [NNReal.dist_eq]]
      exact le_rfl
    · rw [r_z m hx, r_z m hx', NNReal.coe_add, add_mul, add_sub_cancel_right]
  rw [y, y, h, ← Ray.flow_add, add_comm s]

/-! ## Map -/

lemma exists_out (x : A X) :
    ∃ a, ∀ t : ℝ≥0, Caps 0 t x → y m t x = a ⊠ B.anc X 0 := by
  by_cases h : ∃ t : ℝ≥0, Caps 0 t x
  · obtain ⟨t, ht⟩ := h
    obtain ⟨a, e⟩ := splits m ht
    exact ⟨a, fun u hu => by rw [← persists m hu t, add_comm, persists m ht, e]⟩
  · exact ⟨gold B X 0, fun u hu => (h ⟨u, hu⟩).elim⟩

def post (x : A X) : B.Late (B.young X) := (exists_out m x).choose

lemma split (hx : Caps 0 t x) : y m t x = post m x ⊠ B.anc X 0 :=
  (exists_out m x).choose_spec t hx

lemma iso {x' : A X} (hx : Caps 0 t x) (hx' : Caps 0 t x') :
    dist (post m x) (post m x') = dist x x' := by
  rw [← dist_pack_right _ _ (B.anc X 0), ← split m hx, ← split m hx',
    show dist x x' = dist (z m t x) (z m t x') by simp [z]]
  apply le_antisymm
  · exact (r B X).dist_flow_le ..
  · rw [recover m hx, recover m hx']
    exact (c B X).dist_flow_le ..

end OAI.NumberTheory.Transcendence.Schanuel.Recenter.Proof
