module

public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.StateLimit

/-!
# The ancient limit

The origin of each "old" register has the bottom of its GHZ pair tending
to minus infinity. For "young" registers the origin stays at the neutral
point GHZ(0,0). Both flavors and mixtures of them can be handled uniformly
by using a register equipped with the sequence of origins (`Reg`).

`Late r` is the pointed ultralimit over these origins.

`LimitEmbedding` is the inclusion of classical states into old registers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Broadcast

open Circuit CAT Filter Topology

variable (B : Broadcast)

def Late (r : B.Reg) := UL (hyperfilter ℕ) r.base

variable {B} {r s : B.Reg}

instance : MetricSpace (B.Late r) := inferInstanceAs (MetricSpace (UL _ _))
instance : CompleteSpace (B.Late r) := inferInstanceAs (CompleteSpace (UL _ _))
instance : Space (B.Late r) := inferInstanceAs (Space (UL _ _))
instance : WSpace (B.Late r) := inferInstanceAs (WSpace (UL _ _))
instance : DiskSpace (B.Late r) := inferInstanceAs (DiskSpace (UL _ _))
instance : Nonempty (B.Late r) := inferInstanceAs (Nonempty (UL _ _))

namespace Late

def Lim (x : ℕ → B r.X) (a : B.Late r) : Prop := UL.Lim x a

local notation "F" => (hyperfilter ℕ : Filter ℕ)

variable {x y : ℕ → B r.X} {a b : B.Late r}

theorem exists_lim (a : B.Late r) : ∃ x, Lim x a := UL.exists_lim a

def rep (a : B.Late r) : ℕ → B r.X := UL.rep a

theorem lim_rep (a : B.Late r) : Lim a.rep a := UL.lim_rep a

theorem exists_of_near (r : B.Reg) {x : ℕ → B r.X} (h : UL.Near (hyperfilter ℕ) x r.base) :
    ∃ a : B.Late r, Lim x a := h.lim

theorem Lim.bounded (hx : Lim x a) : UL.Near (hyperfilter ℕ) x r.base := UL.Lim.bounded hx

theorem Lim.unique (hx : Lim x a) (hy : Lim x b) : a = b := UL.Lim.unique hx hy

theorem Lim.dist (hx : Lim x a) (hy : Lim y b) :
    Tendsto (fun n => dist (x n) (y n)) F (𝓝 (dist a b)) :=
  UL.Lim.dist hx hy

theorem Lim.eq_iff (hx : Lim x a) (hy : Lim y b) :
    a = b ↔ Tendsto (fun n => Dist.dist (x n) (y n)) F (𝓝 0) :=
  UL.Lim.eq_iff hx hy

theorem Lim.congr_dist (hx : Lim x a) (h : Tendsto (fun n => Dist.dist (x n) (y n)) F (𝓝 0)) :
    Lim y a := UL.Lim.congr_dist hx h

theorem Lim.congr (hx : Lim x a) (h : ∀ᶠ n in F, x n = y n) : Lim y a :=
  UL.Lim.congr hx h

/-- Lifting a sequence of W isometries. -/
theorem lift (r s : B.Reg) (f : ℕ → B r.X → B s.X)
    (hi : ∀ n, Isometry (f n)) (hw : ∀ n, WMap (f n))
    (h : UL.Near (hyperfilter ℕ) (fun n => f n (r.base n)) s.base) :
    ∃ g : B.Late r → B.Late s, Isometry g ∧ WMap g ∧
      ∀ ⦃x a⦄, Lim x a → Lim (fun n => f n (x n)) (g a) := by
  have hex (a : B.Late r) : ∃ b : B.Late s, Lim (fun n => f n (a.rep n)) b := by
    apply exists_of_near
    apply UL.Near.trans _ h
    obtain ⟨C, hC⟩ := a.lim_rep.bounded
    exact ⟨C, hC.mono fun n hn => ((hi n).dist_eq _ _).le.trans hn⟩
  choose g hg using hex
  have hg' : ∀ ⦃x a⦄, Lim x a → Lim (fun n => f n (x n)) (g a) :=
    fun x a hxa => (hg a).congr_dist <|
      ((a.lim_rep.eq_iff hxa).mp rfl).congr fun n => ((hi n).dist_eq _ _).symm
  have hi' : Isometry g :=
    Isometry.of_dist_eq fun a b =>
      tendsto_nhds_unique ((hg a).dist (hg b))
        ((a.lim_rep.dist b.lim_rep).congr fun n => ((hi n).dist_eq _ _).symm)
  exact ⟨g, hi', UL.wMap hw hi'.continuous hg', hg'⟩

def origins (r : B.Reg) : ℕ → B.Early r := r.base

instance : Pointed (hyperfilter ℕ) (fun _ => B.Early) origins where
  run_near p := by
    refine ⟨0, Eventually.of_forall fun n => ?_⟩
    exact (dist_eq_zero.mpr (p.base n)).le
  pack_near _ _ := UL.Near.refl _
  vac_near := UL.Near.refl _

local notation "T" B:max => Tangent (hyperfilter ℕ) (fun _ => Early B) origins

instance : Wires B.Late := inferInstanceAs (Wires (T B))
instance : IsometricGates B.Late := inferInstanceAs (IsometricGates (T B))
instance : Nice B.Late := inferInstanceAs (Nice (T B))
instance : Saturated B.Late := inferInstanceAs (Saturated (T B))
instance : PreservesInterpolation B.Late := inferInstanceAs (PreservesInterpolation (T B))

theorem Lim.run (hx : Lim x a) (p : r ⇝ s) :
    Lim (fun n => run p.e (x n)) (run p a) := by
  let a' : (T B) r := a
  exact UL.Lim.run (U := hyperfilter ℕ) (X := fun _ => B.Early) (o := origins)
    (A := r) (B := s) (x := x) (a := a') hx p

theorem Lim.pack (hx : Lim x a) {y : ℕ → B s.X} {b : B.Late s} (hy : Lim y b) :
    Lim (fun n => x n ⊠ y n) (a ⊠ b) := by
  let a' : (T B) r := a
  let b' : (T B) s := b
  exact UL.Lim.pack (U := hyperfilter ℕ) (X := fun _ => B.Early) (o := origins)
    (A := r) (B := s) (x := x) (a := a') (y := y) (b := b') hx hy

end Late

open Late

variable (B)

instance [Subsingleton r.X] : Subsingleton (B.Late r) := by
  constructor
  intro a b
  exact a.lim_rep.unique (b.lim_rep.congr <| Eventually.of_forall fun _ => Subsingleton.elim ..)

/-! ## Young states, the diagonal inclusion -/

section
variable {X Y : Type} [Alphabet X] [Alphabet Y]

def still (x : B X) : B.Late (B.young X) := UL.diag _ _ x

theorem lim_still (x : B X) : Lim (fun _ => x) (B.still x) := UL.lim_diag ..

theorem isometry_still : Isometry (B.still (X := X)) := UL.isometry_diag _ _

@[simp] theorem dist_still (x y : B X) : dist (B.still x) (B.still y) = dist x y :=
  B.isometry_still.dist_eq x y

theorem wMap_still : WMap (B.still (X := X)) := UL.wMap_diag ..

theorem still_pack (x : B X) (y : B Y) :
    B.still (x ⊠ y) = run (B.youngZip X Y) (B.still x ⊠ B.still y) := by
  refine (B.lim_still _).unique ((((B.lim_still x).pack (B.lim_still y)).run _).congr ?_)
  exact Eventually.of_forall fun _ => run_id _

theorem still_run (e : X ≃ Y) (x : B X) :
    B.still (run e x) = run (B.youngPerm e) (B.still x) :=
  (B.lim_still _).unique ((B.lim_still x).run (B.youngPerm e))

end

/-! ## Anchor of old registers -/

lemma eventually_bottom (t : ℝ) :
    ∀ᶠ (n : ℕ) in (hyperfilter ℕ : Filter ℕ), -(n : ℝ) ≤ t :=
  Nat.hyperfilter_le_atTop ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-t))).mono
    fun _ h => neg_le.mpr h)

section

variable (X Y : Type) [Alphabet X] [Alphabet Y]

lemma eventually_dist_before (s t : ℝ) :
    ∀ᶠ (n : ℕ) in (hyperfilter ℕ : Filter ℕ),
      dist (B.ghz X (-n) s) (B.ghz X (-n) t) = dist s t * √(width X) := by
  filter_upwards [eventually_bottom s, eventually_bottom t] with n hs ht
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg dist_nonneg (Real.sqrt_nonneg _))).mp
  rw [B.dist_ghz_sq X hs ht, mul_pow, Real.sq_sqrt (width_nonneg _), Real.dist_eq, sq_abs]
  ring

lemma exists_anc (t : ℝ) :
    ∃ a : B.Late (B.old X), Lim (fun n => B.ghz X (-n) t) a :=
  Late.exists_of_near _ ⟨_, (B.eventually_dist_before X t 0).mono fun _ h => h.le⟩

def anc (t : ℝ) : B.Late (B.old X) := (B.exists_anc X t).choose

lemma lim_anc (t : ℝ) : Lim (fun n => B.ghz X (-n) t) (B.anc X t) :=
  (B.exists_anc X t).choose_spec

lemma dist_anc (s t : ℝ) :
    dist (B.anc X s) (B.anc X t) = dist s t * √(width X) :=
  tendsto_nhds_unique ((B.lim_anc X s).dist (B.lim_anc X t))
    (tendsto_const_nhds.congr' ((B.eventually_dist_before X s t).mono fun _ h => h.symm))

def ancLine : Line (B.Late (B.old X)) where
  path := B.anc X
  speed := √(width X)
  dist_eq := B.dist_anc X

@[simp] lemma ancLine_apply (t : ℝ) : B.ancLine X t = B.anc X t := rfl
@[simp] lemma ancLine_speed : (B.ancLine X).speed = √(width X) := rfl

lemma anc_prod (t : ℝ) :
    B.anc (X × Y) t = run (B.oldZip X Y) (B.anc X t ⊠ B.anc Y t) := by
  refine (B.lim_anc _ t).unique ((((B.lim_anc X t).pack (B.lim_anc Y t)).run _).congr ?_)
  exact (eventually_bottom t).mono fun _ h => (run_id _).trans (B.ghz_prod X Y h).symm

variable {X Y}

lemma run_anc (e : X ≃ Y) (t : ℝ) :
    run (B.oldPerm e) (B.anc X t) = B.anc Y t :=
  (((B.lim_anc X t).run (B.oldPerm e)).congr
    ((eventually_bottom t).mono fun _ => B.run_ghz e)).unique (B.lim_anc Y t)

lemma run_keyG (f : X → Equiv.Perm Y) {c d t : ℝ} (hcd : c ≤ d) (hdt : d ≤ t) :
    run (B.keyG f) (B.anc X t ⊠ B.still (B.ghz Y c d)) = B.anc X t ⊠ B.still (B.ghz Y c d) := by
  have h := (B.lim_anc X t).pack (B.lim_still (B.ghz Y c d))
  exact ((h.run (B.keyG f)).congr
    ((eventually_bottom c).mono fun _ hh => B.run_byKey_ghz f hh hcd hdt)).unique h

end

structure LimitEmbedding (A : StateSpace) where
  put {X : Type} [Alphabet X] : A X → B.Late (B.old X)
  isometry_put {X : Type} [Alphabet X] : Isometry (put (X := X))
  wMap_put {X : Type} [Alphabet X] : WMap (put (X := X))
  put_pack {X Y : Type} [Alphabet X] [Alphabet Y] (x : A X) (y : A Y) :
    put (x ⊠ y) = run (B.oldZip X Y) (put x ⊠ put y)
  put_run {X Y : Type} [Alphabet X] [Alphabet Y] (e : X ≃ Y) (x : A X) :
    put (run e x) = run (B.oldPerm e) (put x)
  put_anchor (X : Type) [Alphabet X] (t : ℝ) : put (A.anchor X t) = B.anc X t

namespace LimitEmbedding

variable {B} {A : StateSpace} (m : B.LimitEmbedding A) {X : Type} [Alphabet X]

@[simp] lemma dist_put (x y : A X) : dist (m.put x) (m.put y) = dist x y :=
  m.isometry_put.dist_eq x y

lemma ancLine_eq :
    B.ancLine X = (A.anchorLine X).map m.isometry_put :=
  Line.ext fun t => (m.put_anchor X t).symm

lemma put_parallel (x : A X) : m.put x ∈ (B.ancLine X).parallel := by
  rw [m.ancLine_eq, Line.map_mem_parallel]
  exact A.parallel x

lemma put_shift (x : A X) (t : ℝ) :
    m.put (A.shift x t) = (B.ancLine X).shift t (m.put x) := by
  rw [m.ancLine_eq, Line.shift_map, A.shift_def]

lemma bus_put (x : A X) :
    (B.ancLine X).neg.bus (m.put x) = A.length x := by
  rw [m.ancLine_eq, A.length_neg]
  exact Ray.bus_map (A.anchorLine X).neg m.isometry_put x

end LimitEmbedding
end OAI.NumberTheory.Transcendence.Schanuel.Broadcast
