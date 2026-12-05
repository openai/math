module

public import OAI.Yamabe.Cohomology.AlexanderSpanier
public import OAI.Yamabe.Fredholm.Orientation
public import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace OAI

noncomputable section

public section

namespace Yamabe.Cohomology.AlexanderSpanier

open Set Filter Topology Module Yamabe.Fredholm

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Congruence modulo a coboundary with primitive supported in a given set. -/
@[expose] def CohomologousOn (K : Set X) (a b : cochainComplex X) : Prop :=
  ∃ c : cochainComplex X, supp c ⊆ K ∧ (cochainComplex X).d c = a - b

namespace CohomologousOn

variable {K L : Set X} {a b c d : cochainComplex X}

theorem refl : CohomologousOn K a a := ⟨0, by simp⟩

theorem of_eq (h : a = b) : CohomologousOn K a b := h ▸ .refl

theorem mono (h : CohomologousOn K a b) (hK : K ⊆ L) : CohomologousOn L a b :=
  let ⟨p,hp,dp⟩ := h
  ⟨p,hp.trans hK,dp⟩

theorem symm (h : CohomologousOn K a b) : CohomologousOn K b a := by
  obtain ⟨p,hp,dp⟩ := h
  exact ⟨-p, by simpa, by rw [map_neg, dp, neg_sub]⟩

theorem trans (h : CohomologousOn K a b) (g : CohomologousOn K b c) : CohomologousOn K a c := by
  obtain ⟨p,hp,dp⟩ := h
  obtain ⟨q,hq,dq⟩ := g
  exact ⟨p + q, (supp_add ..).trans (union_subset hp hq), by
    rw [map_add, dp, dq, sub_add_sub_cancel]⟩

instance : Trans (CohomologousOn K) (CohomologousOn K) (CohomologousOn K) := ⟨trans⟩

theorem pull (h : CohomologousOn K a b) (f : C(Y,X)) :
    CohomologousOn (f ⁻¹' K) (cochainComplex.pull f a) (cochainComplex.pull f b) := by
  obtain ⟨p,hp,dp⟩ := h
  exact ⟨cochainComplex.pull f p, (supp_pull ..).trans (preimage_mono hp), by rw [cochainComplex.d_pull, dp, map_sub]⟩

theorem smul (h : CohomologousOn K a b) (q : ℚ) : CohomologousOn K (q • a) (q • b) := by
  obtain ⟨p,hp,dp⟩ := h
  exact ⟨q • p, (supp_smul ..).trans hp, by rw [map_smul, dp, smul_sub]⟩

theorem neg (h : CohomologousOn K a b) : CohomologousOn K (-a) (-b) := by
  simpa using h.smul (-1)

theorem add (h : CohomologousOn K a b) (g : CohomologousOn K c d) :
    CohomologousOn K (a + c) (b + d) := by
  obtain ⟨p,hp,dp⟩ := h
  obtain ⟨q,hq,dq⟩ := g
  exact ⟨p + q, (supp_add ..).trans (union_subset hp hq), by
    rw [map_add, dp, dq, add_sub_add_comm]⟩

theorem sub (h : CohomologousOn K a b) (g : CohomologousOn K c d) :
    CohomologousOn K (a - c) (b - d) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem mul_right (h : CohomologousOn K a b) (hc : (cochainComplex X).d c = 0) :
    CohomologousOn (K ∩ supp c) (a * c) (b * c) := by
  obtain ⟨p,hp,dp⟩ := h
  exact ⟨p * c, (supp_mul ..).trans (inter_subset_inter_left _ hp), by
    rw [cochainComplex.d_mul, dp, hc, mul_zero, add_zero, sub_mul]⟩

theorem mul_left (h : CohomologousOn K a b) (hc : (cochainComplex X).d c = 0) :
    CohomologousOn (supp c ∩ K) (c * a) (c * b) := by
  obtain ⟨p,hp,dp⟩ := h
  exact ⟨cochainComplex.σ c * p, (supp_mul ..).trans
    (inter_subset_inter (supp_σ _).subset hp), by
    rw [cochainComplex.d_mul, dp, cochainComplex.σ_σ, cochainComplex.d_σ, hc, map_zero, neg_zero, zero_mul, zero_add, mul_sub]⟩

end CohomologousOn

/-- Integer unit sign acting on an additive group commutes with any additive map. -/
theorem map_sign_smul {G H F : Type*} [FunLike F G H] [AddGroup G] [AddGroup H]
    [AddMonoidHomClass F G H] (f : F) (s : ℤˣ) (g : G) :
    f (s • g) = s • f g :=
  map_zsmul f s g

theorem sign_smul_eq_rat {G : Type*} [AddCommGroup G] [Module ℚ G] (s : ℤˣ) (g : G) :
    s • g = ((s : ℤ) : ℚ) • g :=
  (Int.cast_smul_eq_zsmul ℚ _ _).symm

theorem CohomologousOn.sign_smul {K : Set X} {a b : cochainComplex X} (h : CohomologousOn K a b)
    (s : ℤˣ) :
    CohomologousOn K (s • a) (s • b) := by
  rw [sign_smul_eq_rat, sign_smul_eq_rat]
  exact h.smul _

theorem supp_sign_smul (s : ℤˣ) (a : cochainComplex X) : supp (s • a) = supp a := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [Units.neg_smul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace ThomCocycle

/-! ### The one-dimensional cocycle -/

private def half (t : ℝ) : ℚ := if t < 0 then 0 else if 0 < t then 1 else 1/2

/-- Step function cochain; takes the average value 1/2 at the jump. -/
def step : cochainComplex ℝ := cochainComplex.embed half

/-- One-dimensional Thom cocycle: derivative of step. -/
def edge : cochainComplex ℝ := (cochainComplex ℝ).d step

theorem is_step : (cochainComplex ℝ).HasDegree 0 step := cochainComplex.is_embed _

theorem supp_step : supp step ⊆ Ici 0 := by
  rw [step, supp_embed]
  refine closure_minimal (fun t ht => ?_) isClosed_Ici
  exact le_of_not_gt fun h : t < 0 => ht (by simp [half,h])

theorem supp_one_sub_step : supp (1 - step) ⊆ Iic 0 := by
  rw [step, ← map_one cochainComplex.embed, ← map_sub, supp_embed]
  refine closure_minimal (fun t ht => ?_) isClosed_Iic
  exact le_of_not_gt fun h : 0 < t => ht (by simp [half,h,h.not_gt])

theorem d_step : (cochainComplex ℝ).d step = edge := by rw [edge]

theorem d_edge : (cochainComplex ℝ).d edge = 0 := by simp [edge]

theorem is_edge : (cochainComplex ℝ).HasDegree 1 edge := is_step.d

theorem supp_edge : supp edge ⊆ {0} := by
  have h : supp edge ⊆ Iic 0 := by
    simpa only [map_sub, cochainComplex.d_one, zero_sub, supp_neg, d_step] using
      (supp_d _).trans supp_one_sub_step
  exact fun _ ht => le_antisymm (h ht) (supp_step (supp_d _ ht))

theorem scale_edge (f g : C(X,ℝ)) {c : ℝ} (hc : c ≠ 0) (h : ∀ x, g x = c * f x) :
    cochainComplex.pull g edge = LinearOrientation.sign c • cochainComplex.pull f edge := by
  rw [edge, ← cochainComplex.d_pull, ← cochainComplex.d_pull, step, cochainComplex.pull_embed, cochainComplex.pull_embed, LinearOrientation.sign]
  split
  next hc =>
    have hh : half ∘ g = half ∘ f := by
      funext x
      simp [h,half,mul_neg_iff,hc,hc.not_gt]
    rw [hh, one_smul]
  next hc' =>
    have hc : c < 0 := lt_of_le_of_ne (not_lt.mp hc') hc
    have hh : half ∘ g = 1 - half ∘ f := by
      funext x
      simp [h,half,mul_neg_iff,mul_pos_iff,hc,hc.not_gt]
      rcases lt_trichotomy (f x) 0 with hx|hx|hx
      · simp [hx,hx.not_gt]
      · norm_num [hx]
      · simp [hx,hx.not_gt]
    rw [hh, map_sub, map_one, map_sub, cochainComplex.d_one, zero_sub, Units.neg_smul, one_smul]

/-! ### Cocycle in coordinates -/

variable {n m : ℕ}

/-- A product, ordered from index zero up, of coboundaries of
step functions evaluated at the coordinates. -/
def coord (f : C(X, Fin n → ℝ)) : cochainComplex X :=
  (List.ofFn fun i : Fin n =>
    cochainComplex.pull ((ContinuousMap.eval i).comp f) edge).prod

theorem coord_pull (f : C(X, Fin n → ℝ)) (g : C(Y,X)) :
    cochainComplex.pull g (coord f) = coord (f.comp g) := by
  simp only [coord, map_list_prod, List.map_ofFn, Function.comp_def, ← cochainComplex.pull_comp]
  rfl

theorem coord_zero (f : C(X, Fin 0 → ℝ)) : coord f = 1 := by simp [coord]

@[expose] def head (f : C(X, Fin (n+1) → ℝ)) : C(X,ℝ) :=
  (ContinuousMap.eval 0).comp f

@[expose] def tail (f : C(X, Fin (n+1) → ℝ)) : C(X, Fin n → ℝ) :=
  ContinuousMap.pi fun i => (ContinuousMap.eval i.succ).comp f

theorem coord_succ (f : C(X, Fin (n+1) → ℝ)) :
    coord f = cochainComplex.pull (head f) edge * coord (tail f) := by
  rw [coord, List.ofFn_succ, List.prod_cons, coord]
  rfl

theorem is_coord (f : C(X, Fin n → ℝ)) : (cochainComplex X).HasDegree n (coord f) := by
  induction n with
  | zero => rw [coord_zero, Nat.cast_zero]; exact cochainComplex.is_one
  | succ n ih =>
    rw [coord_succ, Nat.cast_succ, add_comm]
    exact (is_edge.A_pull _).mul (ih _)

theorem d_coord (f : C(X, Fin n → ℝ)) : (cochainComplex X).d (coord f) = 0 := by
  induction n with
  | zero => simp [coord_zero]
  | succ n ih => simp [coord_succ, cochainComplex.d_mul, cochainComplex.d_pull, d_edge, ih]

theorem supp_coord (f : C(X, Fin n → ℝ)) : supp (coord f) ⊆ f ⁻¹' {0} := by
  induction n with
  | zero =>
    intro x _
    change f x = 0
    exact Subsingleton.elim ..
  | succ n ih =>
    intro x hx
    change f x = 0
    rw [coord_succ] at hx
    obtain ⟨hx0,hx1⟩ := supp_mul _ _ hx
    funext i
    cases i using Fin.cases with
    | zero => exact supp_edge (supp_pull _ _ hx0)
    | succ i =>
      have h : tail f x = 0 := ih _ hx1
      exact congrFun h i

theorem coord_scale (f g : C(X, Fin n → ℝ))
    (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0)
    (h : ∀ x i, g x i = d i * f x i) :
    coord g = (∏ i, LinearOrientation.sign (d i)) • coord f := by
  induction n with
  | zero => simp [coord_zero]
  | succ n ih =>
    rw [coord_succ, coord_succ f, scale_edge (head f) (head g) (hd 0) (h := fun x => h x 0),
        ih (tail f) (tail g) (fun i => d i.succ) (fun i => hd _) (fun x i => h x i.succ),
        Fin.prod_univ_succ, smul_mul_smul_comm]

theorem coord_add (f : C(X, Fin n → ℝ)) (g : C(X, Fin m → ℝ))
    (p : C(X, Fin (n+m) → ℝ))
    (hf : ∀ x i, p x (Fin.castAdd m i) = f x i)
    (hg : ∀ x i, p x (Fin.natAdd n i) = g x i) :
    coord p = coord f * coord g := by
  rw [coord, List.ofFn_add, List.prod_append, coord, coord]
  have h1 (i : Fin n) :
      (ContinuousMap.eval (i.castLE (Nat.le_add_right n m))).comp p =
        (ContinuousMap.eval i).comp f :=
    ContinuousMap.ext fun x => hf x i
  have h2 (i : Fin m) :
      (ContinuousMap.eval (Fin.natAdd n i)).comp p = (ContinuousMap.eval i).comp g :=
    ContinuousMap.ext fun x => hg x i
  simp only [h1,h2]

/-! ### Signed coordinates and Thom cocycle -/

/-- Coordinates in a chosen basis. -/
@[expose] def vec (b : Basis (Fin n) ℝ E) (f : C(X,E)) : C(X, Fin n → ℝ) :=
  ⟨_, b.equivFun.toContinuousLinearEquiv.continuous.comp f.continuous⟩

theorem vec_apply (b : Basis (Fin n) ℝ E) (f : C(X,E)) (x : X) :
    vec b f x = b.equivFun (f x) := rfl

@[expose] def signedCoord (o : LinearOrientation E) (b : Basis (Fin n) ℝ E) (f : C(X,E)) : cochainComplex X :=
  (o /ₛ LinearOrientation.basis b) • coord (vec b f)

theorem signedCoord_pull (o : LinearOrientation E) (b : Basis (Fin n) ℝ E)
    (f : C(X,E)) (g : C(Y,X)) :
    cochainComplex.pull g (signedCoord o b f) = signedCoord o b (f.comp g) := by
  rw [signedCoord, signedCoord, map_sign_smul, coord_pull]
  rfl

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
@[expose] def center (f : C(X,E)) (x : E) : C(X,E) :=
  ⟨fun z => f z - x, f.continuous.sub continuous_const⟩

end ThomCocycle

open ThomCocycle

/-- A top-degree Alexander–Spanier Thom cocycle supported at `x`. -/
def thom (o : LinearOrientation E) (x : E) : cochainComplex E :=
  signedCoord o (finBasis ℝ E) (center (.id E) x)

theorem is_thom (o : LinearOrientation E) (x : E) : (cochainComplex E).HasDegree (finrank ℝ E)
    (thom o x) := by
  rw [thom, signedCoord, sign_smul_eq_rat]
  exact (is_coord _).smul _

theorem d_thom (o : LinearOrientation E) (x : E) : (cochainComplex E).d (thom o x) = 0 := by
  rw [thom, signedCoord, map_sign_smul, d_coord, smul_zero]

theorem supp_thom (o : LinearOrientation E) (x : E) : supp (thom o x) ⊆ {x} := by
  rw [thom, signedCoord, supp_sign_smul]
  refine (supp_coord _).trans ?_
  intro y hy
  change (finBasis ℝ E).equivFun (y - x) = 0 at hy
  exact sub_eq_zero.mp ((map_eq_zero_iff _ (finBasis ℝ E).equivFun.injective).mp hy)

theorem compact_thom (o : LinearOrientation E) (x : E) : IsCompact (supp (thom o x)) :=
  isCompact_singleton.of_isClosed_subset (isClosed_supp _) (supp_thom ..)

theorem thom_smul (s : ℤˣ) (o : LinearOrientation E) (x : E) : thom (s • o) x = s • thom o x := by
  rw [thom, thom, signedCoord, signedCoord, smul_sdiv_assoc, mul_smul]

namespace ThomCocycle

theorem thom_def (o : LinearOrientation E) (x : E) :
    thom o x = signedCoord o (finBasis ℝ E) (center (.id E) x) := by rw [thom]

theorem pull_thom (f : C(X,E)) (o : LinearOrientation E) (x : E) :
    cochainComplex.pull f (thom o x) = signedCoord o (finBasis ℝ E) (center f x) := by
  rw [thom, signedCoord_pull]
  rfl

end ThomCocycle

/-- Strict translation covariance. -/
theorem thom_translate (o : LinearOrientation E) (x y : E) (f g : C(X,E))
    (h : ∀ z, f z - x = g z - y) :
    cochainComplex.pull f (thom o x) = cochainComplex.pull g (thom o y) := by
  rw [pull_thom, pull_thom, show (center f x) = (center g y) from ContinuousMap.ext h]

end Yamabe.Cohomology.AlexanderSpanier

end

end

end OAI
