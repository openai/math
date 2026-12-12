module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.CappedStates
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.ResidueProjection

/-!
# The abstract recentering calculation

Mixed system with young and old alphabets.
This is a port allowing different arithmetic environments and
replica stabilization, and extending to
`send`, a *global* equivariant nonexpanding monoidal map at
each choice of cap width. We follow the recentering argument for capped states.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open Arena OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped NNReal

variable [Digit]

structure RecenteringSystem where
  Reg : Type 1
  [world : GateSystem Reg]
  [coherent : Coherent Reg]

  Late : Reg → Type 1
  [metric : ∀ A, MetricSpace (Late A)]
  [complete : ∀ A, CompleteSpace (Late A)]
  [space : ∀ A, Space (Late A)]
  [wSpace : ∀ A, WSpace (Late A)]
  [wire : Wires Late]
  [rig : IsometricGates Late]
  [nice : Nice Late]
  [sat : Saturated Late]
  [wet : PreservesInterpolation Late]

  old (X : Type) [Alphabet X] : Reg
  young (X : Type) [Alphabet X] : Reg
  oldPerm {X Y : Type} [Alphabet X] [Alphabet Y] (f : X ≃ Y) : old X ⇝ old Y
  youngPerm {X Y : Type} [Alphabet X] [Alphabet Y] (f : X ≃ Y) : young X ⇝ young Y
  oldZip (X Y : Type) [Alphabet X] [Alphabet Y] : old X ◇ old Y ⇝ old (X × Y)
  youngZip (X Y : Type) [Alphabet X] [Alphabet Y] : young X ◇ young Y ⇝ young (X × Y)
  key (X : Type) [Alphabet X] [AddCommGroup X] : old X ◇ young X ⇝ old X ◇ young X

  ancLine (X : Type) [Alphabet X] : Line (Late (old X))
  gold (X : Type) [Alphabet X] : Ray (Late (young X))
  ancSpeed (X : Type) [Alphabet X] : (ancLine X).speed = √(width X)
  goldSpeed (X : Type) [Alphabet X] : (gold X).speed = √(width X)

namespace RecenteringSystem
attribute [instance] world coherent metric complete space wSpace wire rig nice sat wet

section
omit [Digit]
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

variable (B : RecenteringSystem)

section
variable {R S T V E F : B.Reg}

def weave (p : R ◇ T ⇝ E) (q : S ◇ V ⇝ F) :
    (R ◇ S) ◇ T ◇ V ⇝ E ◇ F :=
  weaveG ⨟ p ⨷ q

lemma weave_run (p : R ◇ T ⇝ E) (q : S ◇ V ⇝ F)
    (a : B.Late R) (b : B.Late S) (c : B.Late T) (d : B.Late V) :
    run (weave B p q) ((a ⊠ b) ⊠ c ⊠ d) = run p (a ⊠ c) ⊠ run q (b ⊠ d) := by
  simp [weave, weaveG, wakeG, run_seq]

end

variable (X : Type) [Alphabet X]

def anc (t : ℝ) := B.ancLine X t

lemma ancLine_apply (t : ℝ) : B.ancLine X t = B.anc X t := rfl

def r : Ray (B.Late (B.young X ◇ B.old X)) :=
  (idle (gold B X 0)).pack (B.ancLine X).neg

lemma r_speed : (r B X).speed = √(width X) := by
  apply (sq_eq_sq₀ (r B X).speed_nonneg (Real.sqrt_nonneg _)).mp
  simp [r, idle, ancSpeed]

lemma r_apply (s : ℝ≥0) :
    r B X s = gold B X 0 ⊠ B.anc X (-s : ℝ) := rfl

variable [AddCommGroup X]

/-- From X,P to Y,X coordinates: Y=X+P. -/
def g : B.old X ◇ B.young X ⇝ B.young X ◇ B.old X :=
  B.key X ⨟ swapG

def c : Ray (B.Late (B.young X ◇ B.old X)) :=
  ((idle (B.anc X 0)).pack (gold B X)).map (isometry_run (g B X))

lemma c_speed : (c B X).speed = √(width X) := by
  apply (sq_eq_sq₀ (c B X).speed_nonneg (Real.sqrt_nonneg _)).mp
  change ((idle _).pack (gold B X)).speed ^ 2 = _
  rw [Ray.pack_speed_sq]
  simp only [idle, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  rw [B.goldSpeed]

/-! ## Shear algebra -/

-- On Y,X + fresh X': S adds X into X', U subtracts X' from X.
-- L adds X' into Y, j adds X into Y.
local notation "D" => B.young X ◇ B.old X
local notation "D+" => (D) ◇ B.old X

def pairG (p : Equiv.Perm (X × X)) : (D+) ⇝ (D+) :=
  let old := B.oldZip X X ⨟ B.oldPerm p ⨟ invG (B.oldZip X X)
  assocG ⨟ idG ⨷ old ⨟ invG assocG

def S : (D+) ⇝ (D+) := pairG B X (shear (-id : X → X))

def U : (D+) ⇝ (D+) := pairG B X (swapG (A := X) (B := X) ⨟ shear (id : X → X) ⨟ swapG)

def L : (D+) ⇝ (D+) :=
  swapG ⨟ invG assocG ⨟ B.key X ⨷ idG ⨟ assocG ⨟ swapG

def j : (D) ⇝ (D) := swapG ⨟ g B X

def j₃ : (D+) ⇝ (D+) := j B X ⨷ idG

def changeG : (D+) ⇝ (D+) :=
  assocG ⨟ idG ⨷ swapG ⨟ invG assocG

def both {X Y : Type} [Alphabet X] [Alphabet Y] (f : X ≃ Y) :=
  B.youngPerm f ⨷ B.oldPerm f

def error {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (f : X ≃ Y) :=
  √(width ↥(Set.range fun p : X × X => f (p.1+p.2) - f p.1 - f p.2))

def flash (x : B.Late (B.old X)) (s : ℝ≥0) :=
  run (g B X) (x ⊠ B.gold X s)

def bend {Y : Type} [Alphabet Y] [AddCommGroup Y]
    (f : X ≃ Y) (x : B.Late (B.old X)) (y : B.Late (B.old Y)) (s : ℝ≥0) :=
  dist (run (B.both f) (B.flash X x s)) (B.flash Y y s)

/-! ## Inputs

`Mount` records all gate requirements, a mounting of an arena
on the old registers, and the three anchor inputs:

* control of young by old at matching temperature;
* `opposite`: top crossing;
* `slope`: additivity defect controls rate of change in
  discrepancy for old-young pairs.

Thus `RecenteringSystem` and `Mount` together specify the mixed system
requirements of the recentering calculation.
-/

structure Mount (A : Arena) where
  put {X : Type} [Alphabet X] (x : A X) : B.Late (B.old X)
  dist_put {X : Type} [Alphabet X] (x y : A X) : dist (put x) (put y) = dist x y
  wMap_put {X : Type} [Alphabet X] : WMap (put (X := X))
  put_anchor (X : Type) [Alphabet X] (t : ℝ) : put (A.anchor X t) = B.anc X t
  put_pack {X Y : Type} [Alphabet X] [Alphabet Y] (x : A X) (y : A Y) :
    put (x ⊠ y) = run (B.oldZip X Y) (put x ⊠ put y)
  put_run {X Y : Type} [Alphabet X] [Alphabet Y] (e : X ≃ Y) (x : A X) :
    put (run e x) = run (B.oldPerm e) (put x)

  js (X : Type) [Alphabet X] [AddCommGroup X] :
    j₃ B X ⨟ S B X = S B X ⨟ j₃ B X
  ju (X : Type) [Alphabet X] [AddCommGroup X] :
    j₃ B X ⨟ U B X = U B X ⨟ L B X ⨟ j₃ B X
  sl (X : Type) [Alphabet X] [AddCommGroup X] :
    S B X ⨟ L B X = L B X ⨟ S B X ⨟ j₃ B X
  usu (X : Type) [Alphabet X] [AddCommGroup X] :
    U B X ⨟ S B X ⨟ U B X =
      idG ⨷ B.oldPerm (Equiv.neg X) ⨟ changeG B X
  zip (X Y : Type) [Alphabet X] [Alphabet Y] [AddCommGroup X] [AddCommGroup Y] :
    B.weave (B.oldZip X Y) (B.youngZip X Y) ⨟ g B (X × Y) =
      g B X ⨷ g B Y ⨟ B.weave (B.youngZip X Y) (B.oldZip X Y)
  run_gold {X Y : Type} [Alphabet X] [Alphabet Y] (e : X ≃ Y) (t : ℝ≥0) :
    run (B.youngPerm e) (gold B X t) = gold B Y t
  gold_pack (X Y : Type) [Alphabet X] [Alphabet Y] (t : ℝ≥0) :
    B.gold (X × Y) t = run (B.youngZip X Y) (B.gold X t ⊠ B.gold Y t)
  key_add {X Y : Type} [Alphabet X] [Alphabet Y] [AddCommGroup X] [AddCommGroup Y]
      (e : X ≃+ Y) :
    g B X ⨟ B.both e.toEquiv =
      B.oldPerm e.toEquiv ⨷ B.youngPerm e.toEquiv ⨟ g B Y

  key_fix (X : Type) [Alphabet X] [AddCommGroup X] (t : ℝ≥0) :
    run (B.key X) (B.anc X t ⊠ gold B X t) = B.anc X t ⊠ gold B X t
  opposite (X : Type) [Alphabet X] [AddCommGroup X] (s : ℝ≥0) :
    dist (r B X s) (c B X s) = (s+s : ℝ) * √(width X)
  slope {X Y : Type} [Alphabet X] [Alphabet Y] [AddCommGroup X] [AddCommGroup Y]
      (e : X ≃ Y) (x : B.Late (B.old X)) (y : B.Late (B.old Y)) (s : ℝ≥0) :
    B.bend X e x y s ≤ B.bend X e x y 0 + 2*s*error e

attribute [simp] Mount.dist_put

namespace Mount

variable {B X} {A : Arena} (m : B.Mount A)

section
include m

lemma run_anc {X Y : Type} [Alphabet X] [Alphabet Y] (e : X ≃ Y) (t : ℝ) :
    run (B.oldPerm e) (B.anc X t) = B.anc Y t := by
  rw [← m.put_anchor, ← m.put_run, A.run_anchor, m.put_anchor]

lemma anc_prod (X Y : Type) [Alphabet X] [Alphabet Y] (t : ℝ) :
    B.anc (X × Y) t = run (B.oldZip X Y) (B.anc X t ⊠ B.anc Y t) := by
  rw [← m.put_anchor, A.anchor_prod, m.put_pack, m.put_anchor, m.put_anchor]

lemma bus_sum (x : B.Late (B.young X ◇ B.old X)) :
    0 ≤ (r B X).bus x + (c B X).bus x := by
  refine ge_of_tendsto' (((r B X).tendsto_bus x).add ((c B X).tendsto_bus x)) fun s => ?_
  rw [r_speed, c_speed, ← mul_add]
  refine mul_nonneg (Real.sqrt_nonneg _) ?_
  have h := dist_triangle (r B X s) x (c B X s)
  rw [m.opposite, dist_comm _ x] at h
  linarith

lemma L_fix (t : ℝ≥0) (x : B.Late (B.old X)) :
    run (L B X) ((gold B X t ⊠ x) ⊠ B.anc X t) =
      (gold B X t ⊠ x) ⊠ B.anc X t := by
  have h := m.key_fix X t
  rw [L, run_seq, run_swap, run_seq, run_inv_assoc, run_seq, run_par, run_id, h, run_seq,
    run_assoc, run_swap]

end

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
  rw [z_extra, ← run_seq, m.js, run_seq, S_fix m hx]

lemma U_z (hx : Upper t x) :
    run (U B X) (z m t x ⊠ B.anc X t) = z m t x ⊠ B.anc X t := by
  rw [z_extra, ← run_seq, m.ju, run_seq, U_fix m hx, run_seq, m.L_fix]

/-- At initial temperature the label change is free (for change-of-law estimate). -/
lemma z_initial (hx : Lower 0 x) :
    z m 0 x = gold B X 0 ⊠ m.put x := by
  have h := congrArg (fun p => run p ((gold B X 0 ⊠ m.put x) ⊠ B.anc X 0)) (m.sl X)
  have hl := m.L_fix 0 (m.put x)
  rw [NNReal.coe_zero] at hl
  rw [run_seq, S_fix m hx, hl, run_seq, hl, run_seq, S_fix m hx, ← z_extra] at h
  exact (isometry_pack_right _).injective h.symm

/-! ## Computation after flowing -/

lemma fresh_flow (B : RecenteringSystem) (X : Type) [Alphabet X] (t : ℝ≥0) :
    (B.ancLine X).neg.flow t (B.anc X t) = B.anc X 0 := by
  rw [← (B.ancLine X).shift_neg, ← ancLine_apply, Line.shift_line]
  simp [anc]

section
variable [Arena.Facts]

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
  have h := congrArg (fun p => run p (y m t x ⊠ B.anc X 0)) (m.usu X)
  rw [run_seq, U_y m hx, run_seq, run_seq, run_par, run_id, m.run_anc] at h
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
  rw [B.goldSpeed]

section
variable [Arena.Facts]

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
    exact m.bus_sum ..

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
  · have h := m.bus_sum (y m t x)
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
      rw [B.goldSpeed]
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

lemma warms (X : Type) [Alphabet X] [AddCommGroup X] (t : ℝ≥0) :
    post m (A.anchor X t) = gold B X t := by
  have h := split m (t := t) (x := A.anchor X t) (A.caps_anchor t.coe_nonneg le_rfl)
  rw [y, z, m.put_anchor, g, run_seq, m.key_fix, run_swap, r, Ray.flow_pack, idle_flow, fresh_flow] at h
  exact (isometry_pack_right _).injective h.symm

/-! ## W centers -/

omit [Arena.Facts] in
lemma pack_fixed {R S : B.Reg} (b : B.Late S) : WMap (fun a : B.Late R => a ⊠ b) where
  continuous := (isometry_pack_right b).continuous
  map f h e := by
    have m := PreservesInterpolation.wMap_pack.map f (ContinuousMap.const _ b) h e
    rw [wCenter_const] at m
    exact m

lemma centers (f : C(Circle, A X)) (hf : ∀ s, Caps 0 t (f s))
    (h : C(Circle, B.Late (B.young X))) (hh : ∀ s, post m (f s) = h s) :
    post m (wCenter f) = wCenter h := by
  have hz : WMap (z m t (X := X)) :=
    (PreservesInterpolation.wMap_run (g B X)).comp ((pack_fixed (gold B X t)).comp m.wMap_put)
  let zz : C(Circle, _) := ⟨_, hz.continuous.comp f.continuous⟩
  let yy : C(Circle, _) := ⟨_, (pack_fixed (B.anc X 0)).continuous.comp h.continuous⟩
  have e (s : Circle) : dist (zz s) (yy s) = t*(r B X).speed := by
    change dist (z m t (f s)) (h s ⊠ B.anc X 0) = _
    rw [← hh, ← split m (hf s), y, Ray.dist_flow]
  apply (isometry_pack_right (B.anc X 0)).injective
  dsimp only
  rw [← split m (caps_wCenter f hf)]
  refine ((r B X).eq_flow ?_ ?_).symm
  · rw [hz.map f zz (fun _ => rfl), (pack_fixed _).map h yy (fun _ => rfl)]
    simpa [e] using dist_wCenter_le zz yy
  · rw [r_z m (caps_wCenter f hf), sub_self, r, Ray.bus_pack, idle_bus,
      ← ancLine_apply, Line.neg_bus]
    simp

end

/-! ## Global contraction -/

def spore (t : ℝ≥0) (x : A X) : Particle B.Late (B.young X) :=
  ⟨_, B.anc X 0, y m t x⟩

def send (t : ℝ≥0) (x : A X) : B.Late (B.young X) :=
  skim (m.spore t x)

lemma send_dist_le (t : ℝ≥0) (x v : A X) :
    dist (m.send t x) (m.send t v) ≤ dist x v := by
  refine (skim_contr _ _ _).trans (((r B X).dist_flow_le ..).trans_eq ?_)
  rw [z, z, dist_run, dist_pack_right, m.dist_put]

lemma send_caps [Arena.Facts] (hx : Caps 0 t x) :
    m.send t x = post m x := by
  rw [send, spore, m.split hx, skim_pack]

variable {Y : Type} [Alphabet Y] [AddCommGroup Y]

include m in
omit [AddCommGroup X] [AddCommGroup Y] in
lemma run_r (f : X ≃ Y) :
    (r B X).map (isometry_run (B.both f)) = r B Y := by
  refine Ray.ext fun s => ?_
  change run _ (r B X s) = _
  rw [r_apply, both, run_par, m.run_gold, m.run_anc]
  rfl

lemma send_pair_le (f : X ≃ Y) (t : ℝ≥0) (x : A X) (v : A Y) :
    dist (run (B.youngPerm f) (m.send t x)) (m.send t v) ≤
      dist (run (B.both f) (z m t x)) (z m t v) := by
  refine ResidueMatch.dist_le ⟨B.oldPerm f, m.run_anc .., ?_⟩
  change dist (run (B.both f) (y m t x)) (y m t v) ≤ _
  rw [y, y, ← Ray.flow_map (r B X) (isometry_run (B.both f)), m.run_r]
  exact Ray.dist_flow_le ..

lemma send_estimate (f : X ≃ Y) {v : A Y} (hx : Lower 0 x) (hv : Lower 0 v) (t : ℝ≥0) :
    dist (run (B.youngPerm f) (m.send t x)) (m.send t v) ≤
      dist (run f x) v + 2*t*error f := by
  refine (m.send_pair_le f t x v).trans ((m.slope f (m.put x) (m.put v) t).trans_eq ?_)
  congr 1
  change dist (run (B.both f) (z m 0 x)) (z m 0 v) = _
  rw [m.z_initial hx, m.z_initial hv, both, run_par, m.run_gold, dist_pack_left,
    ← m.put_run, m.dist_put]

lemma send_run (f : X ≃+ Y) (t : ℝ≥0) (x : A X) :
    m.send t (run f.toEquiv x) = run (B.youngPerm f.toEquiv) (m.send t x) := by
  symm
  refine dist_le_zero.mp ((m.send_pair_le ..).trans_eq ?_)
  rw [z, z, ← run_seq, m.key_add, run_seq, run_par, ← m.put_run, m.run_gold, dist_self]

lemma send_pack (t : ℝ≥0) (x : A X) (v : A Y) :
    m.send t (x ⊠ v) = run (B.youngZip X Y) (m.send t x ⊠ m.send t v) := by
  let zo := B.oldZip X Y
  let zy := B.youngZip X Y
  have rz : ((r B X).pack (r B Y)).map (isometry_run (B.weave zy zo)) = r B (X × Y) := by
    refine Ray.ext fun s => ?_
    change run _ (r B X s ⊠ r B Y s) = _
    rw [r_apply, r_apply, r_apply, weave_run, m.gold_pack, m.anc_prod]
  have hz : z m t (x ⊠ v) = run (B.weave zy zo) (z m t x ⊠ z m t v) := by
    rw [z, m.put_pack, m.gold_pack, ← B.weave_run zo zy, ← run_seq, m.zip, run_seq, run_par]
    rfl
  have hy : y m t (x ⊠ v) = run (B.weave zy zo) (y m t x ⊠ y m t v) := by
    rw [y, hz, ← rz, Ray.flow_map, Ray.flow_pack]
    rfl
  unfold send
  rw [← skim_tens]
  symm
  refine dist_le_zero.mp (ResidueMatch.dist_le ⟨zo, (m.anc_prod X Y 0).symm, ?_⟩)
  change dist (run (zy ⨷ zo) (run weaveG (y m t x ⊠ y m t v))) (y m t (x ⊠ v)) ≤ 0
  rw [hy, weave, ← run_seq, dist_self]

end Mount
end RecenteringSystem
end OAI.NumberTheory.Transcendence.PeriodBounds
