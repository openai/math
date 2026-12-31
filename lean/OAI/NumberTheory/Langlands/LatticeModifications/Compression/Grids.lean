module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Box
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.MLBasic

/-!
# Rectangular grids

Arithmetic of snaps (rounding down) and ticks; determinant and index.

Terminology:
* ticks g (spacing g on one axis)
* net g (axes)
* grid g B (with arbitrary tags)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

variable {ι B : Type} [AddCommGroup B]

/-- Positive scales. -/
abbrev Vpos (g : V ι) : Prop := ∀ i, 0 < g i

section Axis

variable {g x y : ℝ}

/-- Grid on one axis. -/
def ticks (g : ℝ) : AddSubgroup ℝ :=
  AddSubgroup.zmultiples g

lemma mem_ticks : x ∈ ticks g ↔ ∃ n : ℤ, x = n * g :=
  exists_congr fun _ => by simp [eq_comm]

lemma int_mul_tick (g : ℝ) (n : ℤ) : (n : ℝ) * g ∈ ticks g :=
  mem_ticks.mpr ⟨_,rfl⟩

lemma nat_mul_tick (g : ℝ) (n : ℕ) : (n : ℝ) * g ∈ ticks g := by
  simpa using int_mul_tick g n

lemma tick (g : ℝ) : g ∈ ticks g := by simpa using nat_mul_tick g 1

lemma ticks_le {g' : ℝ} (h : g ∈ ticks g') : ticks g ≤ ticks g' :=
  AddSubgroup.zmultiples_le.mpr h

lemma tick_mul (h : x ∈ ticks g) (a : ℝ) : x*a ∈ ticks (g*a) := by
  obtain ⟨n,rfl⟩ := mem_ticks.mp h
  exact mem_ticks.mpr ⟨n, mul_assoc ..⟩

lemma tick_div (h : x ∈ ticks g) (a : ℝ) : x/a ∈ ticks (g/a) := tick_mul h _

lemma tick_nonneg (hg : 0 < g) (h : x ∈ ticks g) (hx : -g < x) : 0 ≤ x := by
  obtain ⟨n,rfl⟩ := mem_ticks.mp h
  have : (-1:ℝ) < n := (mul_lt_mul_iff_left₀ hg).mp (by simpa)
  have : (-1:ℤ) < n := by exact_mod_cast this
  exact mul_nonneg (by exact_mod_cast show 0 ≤ n by omega) hg.le

lemma tick_zero (h : x ∈ ticks g) (hx : |x| < g) : x = 0 := by
  have hg := (abs_nonneg x).trans_lt hx
  obtain ⟨hx₀,hx₁⟩ := abs_lt.mp hx
  exact le_antisymm (neg_nonneg.mp (tick_nonneg hg ((ticks g).neg_mem h) (by linarith)))
    (tick_nonneg hg h hx₀)

lemma tick_unique (h : x-y ∈ ticks g) (hx : x ∈ Set.Ico 0 g) (hy : y ∈ Set.Ico 0 g) :
    x = y :=
  sub_eq_zero.mp (tick_zero h (abs_lt.mpr ⟨by linarith [hy.2,hx.1], by linarith [hx.2,hy.1]⟩))

/-- Round down to a tick. -/
def snap (g x : ℝ) : ℝ := (⌊x/g⌋ : ℝ) * g

lemma snap_mem (g x : ℝ) : snap g x ∈ ticks g := int_mul_tick ..

lemma sub_snap (hg : 0 < g) (x : ℝ) : x - snap g x ∈ Set.Ico 0 g := by
  unfold snap
  have h := (div_lt_iff₀ hg).mp (Int.lt_floor_add_one (x/g))
  exact ⟨sub_nonneg.mpr ((le_div_iff₀ hg).mp (Int.floor_le _)), by linarith⟩

lemma snap_eq (hy : y ∈ ticks g) (hx : x-y ∈ Set.Ico 0 g) : snap g x = y := by
  have := tick_unique ?_ (sub_snap (hx.1.trans_lt hx.2) x) hx
  · exact sub_right_injective this
  · simpa using (ticks g).sub_mem hy (snap_mem g x)

end Axis

section Net

variable {g g' x y : V ι}

/-- Coordinate grid. -/
def net (g : V ι) : AddSubgroup (V ι) where
  carrier := {x | ∀ i, x i ∈ ticks (g i)}
  zero_mem' _ := AddSubgroup.zero_mem _
  add_mem' hx hy i := AddSubgroup.add_mem _ (hx i) (hy i)
  neg_mem' hx i := AddSubgroup.neg_mem _ (hx i)

lemma mem_net : x ∈ net g ↔ ∀ i, x i ∈ ticks (g i) := Iff.rfl

lemma net_le (h : g ∈ net g') : net g ≤ net g' :=
  fun _ hx i => ticks_le (h i) (hx i)

lemma mem_grid_iff {x : G ι B} : x ∈ grid g B ↔ x.1 ∈ net g :=
  forall_congr' fun _ => mem_ticks.symm

lemma grid_le (h : g ∈ net g') : grid g B ≤ grid g' B :=
  fun _ hx => mem_grid_iff.mpr (net_le h (mem_grid_iff.mp hx))

lemma ml_le_grid {J : ML ι B} :
    J ≤ grid g B ↔ J.proj.toAddSubgroup ≤ net g := by
  constructor
  · rintro h _ ⟨_,hx,rfl⟩
    exact mem_grid_iff.mp (h hx)
  · exact fun h _ hx => mem_grid_iff.mpr (h (ML.fst_mem_proj hx))

lemma net_nsmul (h : x ∈ net g) (n : ℕ) : n • x ∈ net (n • g) := by
  intro i
  simpa [nsmul_eq_mul, mul_comm] using tick_mul (h i) n

lemma net_nsmul_image (g : V ι) (n : ℕ) {y} (h : y ∈ net (n • g)) :
    ∃ x ∈ net g, n • x = y := by
  choose a ha using fun i => mem_ticks.mp (h i)
  refine ⟨fun i => a i * g i, fun i => int_mul_tick .., ?_⟩
  ext i
  simp [ha, nsmul_eq_mul, mul_left_comm]

def snapV (g x : V ι) : V ι := fun i => snap (g i) (x i)
def inside (g x : V ι) : Prop := ∀ i, x i ∈ Set.Ico 0 (g i)

lemma snapV_mem (g x : V ι) : snapV g x ∈ net g := fun _ => snap_mem ..

lemma sub_snapV (hg : Vpos g) (x : V ι) : inside g (x - snapV g x) :=
  fun i => sub_snap (hg i) _

lemma net_unique (h : x-y ∈ net g) (hx : inside g x) (hy : inside g y) : x = y :=
  funext fun i => tick_unique (h i) (hx i) (hy i)

/-- Diagonal change of coordinates. -/
def stretch (hg : Vpos g) : V ι ≃ₗ[ℝ] V ι where
  toFun x i := x i * g i
  invFun y i := y i / g i
  left_inv _ := funext fun i => mul_div_cancel_right₀ _ (hg i).ne'
  right_inv _ := funext fun i => div_mul_cancel₀ _ (hg i).ne'
  map_add' _ _ := funext fun _ => add_mul ..
  map_smul' _ _ := funext fun _ => mul_assoc ..

lemma stretch_apply (hg : Vpos g) (x : V ι) (i : ι) :
    stretch hg x i = x i * g i := rfl

lemma stretch_symm_apply (hg : Vpos g) (x : V ι) (i : ι) :
    (stretch hg).symm x i = x i / g i := rfl

lemma stretch_det [Fintype ι] (hg : Vpos g) :
    ((stretch hg).det : ℝ) = ∏ i, g i := by
  classical
  rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix' _, ← Matrix.det_diagonal]
  congr 1
  ext i j
  simp [LinearMap.toMatrix'_apply, stretch_apply, Pi.single_apply, Matrix.diagonal_apply]

lemma grid_mem_proj : x ∈ (grid g B).proj ↔ x ∈ net g := by
  simp [ML.mem_proj, mem_grid_iff]

lemma grid_isBasis (hg : Vpos g) : (grid g B).IsBasis (stretch hg) := by
  intro x
  rw [grid_mem_proj, mem_net]
  exact forall_congr' fun i => mem_ticks.trans (exists_congr fun n =>
    (mul_left_inj' (hg i).ne').trans eq_comm)

lemma grid_isML [Fintype ι] [Subsingleton B] (hg : Vpos g) : IsML (grid g B) :=
  (grid_isBasis hg).isML'

lemma grid_vol [Fintype ι] [Subsingleton B] (hg : Vpos g) :
    (grid g B).vol = ∏ i, g i := by
  rw [(grid_isBasis hg).vol, stretch_det,
    abs_of_pos (Finset.prod_pos fun i _ => hg i)]
  simp

end Net

section Index

variable {J : ML ι B} [IsML J] {g : V ι}

lemma relIndex_grid (h : J ≤ grid g B) :
    J.relIndex (grid g B) = Nat.card B * J.proj.toAddSubgroup.relIndex (net g) := by
  let f := AddMonoidHom.fst (V ι) B
  have hk : f.ker ≤ grid g B :=
    fun x hx => mem_grid_iff.mpr (by rw [show x.1 = 0 from hx]; exact AddSubgroup.zero_mem _)
  have hnet : net g = (grid g B).map f := AddSubgroup.ext fun _ => grid_mem_proj.symm
  have hj : J.addSubgroupOf f.ker = ⊥ := eq_bot_iff.mpr fun x hx => by
    show x = 0
    exact Subtype.ext (IsML.fst_inj hx J.zero_mem x.property)
  rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ le_sup_left (sup_le h hk),
    AddSubgroup.relIndex_sup_left, ← AddSubgroup.comap_map_eq, AddSubgroup.relIndex_comap,
    hnet]
  congr 1
  rw [AddSubgroup.relIndex, hj, AddSubgroup.index_bot]
  exact Nat.card_congr {
    toFun x := x.val.2
    invFun b := ⟨(0,b),rfl⟩
    left_inv x := Subtype.ext (Prod.ext (Eq.symm x.property) rfl)
    right_inv _ := rfl }

variable [Fintype ι]

lemma vol_relIndex_grid (hg : Vpos g) (h : J ≤ grid g B) :
    J.vol = J.relIndex (grid g B) * ∏ i, g i := by
  have : IsML (grid g Unit) := grid_isML hg
  have hnet : net g = (grid g Unit).proj.toAddSubgroup :=
    AddSubgroup.ext fun _ => grid_mem_proj.symm
  rw [relIndex_grid h, Nat.cast_mul, mul_assoc, hnet]
  refine congrArg _ ((div_eq_iff (Finset.prod_pos fun i _ => hg i).ne').mp ?_)
  rw [← grid_vol (B := Unit) hg, ML.vol]
  simp only [Nat.card_unique, Nat.cast_one, one_mul]
  exact ZLattice.covolume_div_covolume_eq_relIndex _ _ fun _ hx =>
    grid_mem_proj.mpr (ml_le_grid.mp h hx)

lemma relIndex_grid_pos [Finite B] (hg : Vpos g) (h : J ≤ grid g B) :
    0 < J.relIndex (grid g B) :=
  Nat.pos_of_ne_zero fun e => (IsML.vol_pos J).ne'
    (by rw [vol_relIndex_grid hg h, e, Nat.cast_zero, zero_mul])

end Index

section Warp

/-- Image of grid under linear change of coordinates. -/
def warp (L : V ι ≃ₗ[ℝ] V ι) (g : V ι) : AddSubgroup (V ι) :=
  (net g).comap L.symm.toAddMonoidHom

variable {L : V ι ≃ₗ[ℝ] V ι} {g g' x : V ι}

lemma mem_warp : x ∈ warp L g ↔ L.symm x ∈ net g := Iff.rfl

@[simp] lemma apply_mem_warp : L x ∈ warp L g ↔ x ∈ net g := by
  rw [mem_warp, LinearEquiv.symm_apply_apply]

lemma warp_mono (h : net g ≤ net g') : warp L g ≤ warp L g' :=
  AddSubgroup.comap_mono h

@[simp] lemma warp_refl : warp (LinearEquiv.refl ℝ _) g = net g := rfl

lemma grid_push_le {B' : Type} [AddCommGroup B'] (e : B ≃+ B')
    (h : warp L g ≤ net g') : (grid g B).push L e ≤ grid g' B' := by
  rintro _ ⟨x,hx,rfl⟩
  exact mem_grid_iff.mpr (h (apply_mem_warp.mpr (mem_grid_iff.mp hx)))

variable [Fintype ι]

def HasVol (A : AddSubgroup (V ι)) (r : ℝ) : Prop :=
  ∃ J : ML ι Unit, IsML J ∧ A = J.proj.toAddSubgroup ∧ r = J.vol

lemma hasVol_net (hg : Vpos g) : HasVol (net g) (∏ i, g i) :=
  ⟨_, grid_isML hg, AddSubgroup.ext fun _ => grid_mem_proj.symm, (grid_vol hg).symm⟩

lemma hasVol_warp (L : V ι ≃ₗ[ℝ] V ι) (hg : Vpos g) :
    HasVol (warp L g) (|(L.det : ℝ)| * ∏ i, g i) := by
  have : IsML (grid g Unit) := grid_isML hg
  refine ⟨(grid g Unit).push L (.refl _), inferInstance, ?_, ?_⟩
  · ext x
    obtain ⟨x,rfl⟩ := L.surjective x
    change _ ↔ _ ∈ ML.proj _
    rw [apply_mem_warp, ML.mem_push_proj, grid_mem_proj]
  · rw [IsML.vol_push, grid_vol hg]

variable {A A' : AddSubgroup (V ι)} {r r' : ℝ}

lemma HasVol.pos (h : HasVol A r) : 0 < r := by
  obtain ⟨_,_,_,rfl⟩ := h
  exact IsML.vol_pos _

lemma HasVol.of_le (h : HasVol A r) (h' : HasVol A' r') (hle : A ≤ A') :
    r = A.relIndex A' * r' := by
  obtain ⟨J, _, rfl,rfl⟩ := h
  obtain ⟨J', _, rfl,rfl⟩ := h'
  have : J ≤ J' := by
    intro x hx
    obtain ⟨_,hmem⟩ := ML.mem_proj.mp (hle (ML.fst_mem_proj hx))
    exact hmem
  rw [IsML.relIndex_proj this, IsML.vol_of_le this]

lemma HasVol.relIndex_pos (h : HasVol A r) (h' : HasVol A' r') (hle : A ≤ A') :
    0 < A.relIndex A' :=
  Nat.pos_of_ne_zero fun he => h.pos.ne' (by rw [h.of_le h' hle, he, Nat.cast_zero, zero_mul])

end Warp
end OAI.NumberTheory.Langlands.LatticeModifications.Compression
