module

public import OAI.NumberTheory.Transcendence.Exponential.Peak.Basic
public import OAI.NumberTheory.Transcendence.Exponential.Heights.Height
public import OAI.NumberTheory.Transcendence.Exponential.Transport.PeakReady
import OAI.NumberTheory.Transcendence.Exponential.Peak.Low
import OAI.NumberTheory.Transcendence.MixedTate.AV.Product
import OAI.NumberTheory.Transcendence.Exponential.Heights.Canonical
import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine
import OAI.NumberTheory.Transcendence.Exponential.Peak.Pull

/-!
# Grid heights: recurrence for the vector-torus extension

Consider all x with (ℓ^m) x = u z, 0 ≤ u < ℓ^m. These form a tree
with parent x' such that ℓ x - x' belongs to a fixed finite subset.
Assuming the family projects to bounded height in the quotient, we
deduce height O(m+1) on this tree. Indeed choose another lift at
bounded height, leaving a residual family in the kernel such that
the edge errors have bounded height. Coordinate height in this family
then grows at most by O(1) per edge away from the root.

For the abelian quotient we make an embedding height dominated by
a canonical height plus a constant. Canonical height along the
projected tree is bounded, by quadraticity.

The grid points are bounded sums of points on such trees (one
for each basis element). As all height bounds are coarse up to a
constant factor, we can handle bounded addition by the ring-valued
points machinery. See `low`.

Assemble with the dagger analysis for `AdapterExists`.

Cf. the height argument in EP Se.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Peak.Sizes

open AlgebraicGeometry CategoryTheory Arith

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
variable {G V T A : AGp (Sp k)}
variable {I : Type} {ℓ : ℕ}

private lemma prod_mem {d : I → ℕ} (x : I → (V.prod T).ratPt)
    (h : (fun i => (V.fst T).pt _ (x i)) ∈ group d V)
    (h' : (fun i => (V.snd T).pt _ (x i)) ∈ group d T) :
    x ∈ group d (V.prod T) := by
  obtain ⟨a, ha⟩ := (mem_iff _).mp h
  obtain ⟨b, hb⟩ := (mem_iff _).mp h'
  refine (mem_iff _).mpr ⟨AGp.pairPt a b, fun i => ?_⟩
  rw [each, AGp.map_pairPt, ← each, ← each, ha, hb, AGp.pairPt_fst_snd]

section Tree

variable {d : I → ℕ} {prev : I → I} {root : I}

private def Tree (d : I → ℕ) (prev : I → I) (root : I) : Prop :=
  ∀ i, i = root ∨ d (prev i) + 1 = d i

private lemma Tree.bounded (t : Tree d prev root)
    (f : I → k) (C : ℝ) (h : ∀ i, height (f i) ≤ height (f (prev i)) + C) :
    f ∈ R k d := by
  let D := max (height (f root)) C
  have hD : height (f root) ≤ D := le_max_left ..
  refine ⟨D, fun i => ?_⟩
  induction he : d i using Nat.strong_induction_on generalizing i with
  | h n ih =>
    cases t i with
    | inl e =>
      subst i
      exact hD.trans (le_mul_of_one_le_right ((height_nonneg _).trans hD) (one_le_weight _))
    | inr e =>
      subst n
      apply (h i).trans
      rw [← e, weight, Nat.cast_add, Nat.cast_one, mul_add _ _ 1, mul_one]
      exact add_le_add (ih _ (Nat.lt_of_succ_le e.le) (prev i) rfl) (le_max_right ..)

private lemma Tree.vector (t : Tree d prev root) (hℓ : 0 < ℓ)
    (v : V.IsVector) (x : I → V.ratPt)
    (h : (fun i => ℓ • x i - x (prev i)) ∈ group 0 V) :
    x ∈ group d V := by
  obtain ⟨α, _, ⟨c⟩⟩ := v
  rw [vec_mem c] at h ⊢
  intro a
  obtain ⟨C, hC⟩ := h a
  let f i := c.pt _ (x i) a
  refine t.bounded f (C + Real.log 2 + height (ℓ:k)) (fun i => ?_)
  let z := c.pt _ (ℓ • x i - x (prev i)) a
  have hz : height z ≤ C := by simpa only [weight, Pi.zero_apply, Nat.cast_zero, zero_add, mul_one] using hC i
  have e : z + f (prev i) = ℓ • f i := by simp [z, f]
  have e' : (z + f (prev i)) / ℓ = f i := by
    rw [e, nsmul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hℓ.ne')]
  rw [← e']
  apply (height_div_le ..).trans
  apply (add_le_add_left (height_add_le ..) _).trans
  linarith only [hz]

private lemma Tree.torus (t : Tree d prev root) (hℓ : 0 < ℓ)
    (v : T.IsTorus) (x : I → T.ratPt)
    (h : (fun i => ℓ • x i - x (prev i)) ∈ group 0 T) :
    x ∈ group d T := by
  obtain ⟨α, _, ⟨c⟩⟩ := v
  rw [tor_mem c] at h ⊢
  intro a
  obtain ⟨C, hC⟩ := h a
  let f i := (c.pt _ (x i) a).toMul.val
  refine t.bounded f C (fun i => ?_)
  let z := (c.pt _ (ℓ • x i - x (prev i)) a).toMul.val
  have hz : height z ≤ C := by simpa only [weight, Pi.zero_apply, Nat.cast_zero, zero_add, mul_one] using hC i
  have e : z * f (prev i) = f i ^ ℓ := by simp [z, f]
  apply le_trans (le_mul_of_one_le_left (height_nonneg _) (Nat.one_le_cast.mpr hℓ))
  rw [← height_pow, ← e, add_comm]
  exact (height_mul_le ..).trans (add_le_add_left hz _)

private lemma Tree.extension (t : Tree d prev root) (hℓ : 0 < ℓ)
    (v : V.IsVector) (tor : T.IsTorus) {a : V.prod T ⟶ G} {p : G ⟶ A}
    (e : AGp.Extension a p) (x : I → G.ratPt)
    (proj : (fun i => p.pt _ (x i)) ∈ group 0 A)
    (step : (fun i => ℓ • x i - x (prev i)) ∈ group 0 G) :
    x ∈ group d G := by
  obtain ⟨y, hy, p_eq⟩ := lift_mem e proj
  choose z ez using fun i =>
    (e.exact _ (x i - y i)).mp (by rw [map_sub, p_eq, sub_self])
  have step' : (fun i => ℓ • z i - z (prev i)) ∈ group 0 (V.prod T) := by
    apply mem_of_ker e
    simp_rw [map_sub, map_nsmul, ez, smul_sub,
      sub_sub_sub_comm (ℓ • _) (ℓ • _) _ _]
    exact (group 0 G).sub_mem step ((group 0 G).sub_mem
      ((group 0 G).nsmul_mem hy ℓ)
      (reindex hy prev (fun _ => le_rfl)))
  have hz : z ∈ group d (V.prod T) := by
    apply prod_mem
    · apply t.vector hℓ v
      simpa only [map_sub, map_nsmul] using map_mem (V.fst T) step'
    · apply t.torus hℓ tor
      simpa only [map_sub, map_nsmul] using map_mem (V.snd T) step'
  have hxy := map_mem a hz
  simp_rw [ez] at hxy
  rw [← sub_add_cancel x y]
  exact (group d G).add_mem hxy (reindex hy id (fun i => Nat.zero_le (d i)))

end Tree

section Orbit

variable {M : Type} [AddCommGroup M]

structure Orbit (ℓ : ℕ) (z : M) where
  m : ℕ
  u : ℕ
  x : M
  small : u < ℓ^m
  rel : ℓ^m • x = u • z

variable {z : M}

private def root : Orbit ℓ z := ⟨0, 0, 0, by simp, by simp⟩

private lemma exists_prev (hℓ : 0 < ℓ) (i : Orbit ℓ z) :
    ∃ (j : Orbit ℓ z) (b : Fin ℓ),
      (i = root ∨ j.m + 1 = i.m) ∧ ℓ • i.x - j.x = b.val • z := by
  rcases i with ⟨_ | m, u, x, small, rel⟩
  · have : u = 0 := by simpa using small
    subst u
    have : x = 0 := by simpa using rel
    subst x
    exact ⟨root, ⟨0, hℓ⟩, .inl rfl, by simp [root]⟩
  · let b : Fin ℓ := ⟨u / ℓ^m, (Nat.div_lt_iff_lt_mul (pow_pos hℓ m)).mpr (by rwa [← pow_succ'])⟩
    have h : ℓ^m • (ℓ • x - b.val • z) = (u % ℓ^m) • z := by
      rw [smul_sub, smul_smul, smul_smul, ← pow_succ, rel, sub_eq_iff_eq_add, ← add_smul,
        Nat.mod_add_div u (ℓ^m)]
    exact ⟨⟨_, _, _, Nat.mod_lt _ (pow_pos hℓ m), h⟩, b, .inr rfl, sub_sub_cancel ..⟩

end Orbit

lemma orbit_mem (hℓ : 0 < ℓ) (z : G.ratPt)
    (v : V.IsVector) (tor : T.IsTorus) {a : V.prod T ⟶ G} {p : G ⟶ A}
    (e : AGp.Extension a p)
    (proj : (fun i : Orbit ℓ z => p.pt _ i.x) ∈ group 0 A) :
    (fun i : Orbit ℓ z => i.x) ∈ group Orbit.m G := by
  choose prev b tree h using fun i : Orbit ℓ z => exists_prev hℓ i
  apply Tree.extension (prev := prev) tree hℓ v tor e _ proj
  simp_rw [h]
  exact mem_finite _ (fun c : Fin ℓ => c.val • z) _

end OAI.NumberTheory.Transcendence.Exponential.Peak.Sizes

namespace OAI.NumberTheory.Transcendence.Exponential.Peak.Sizes

open AlgebraicGeometry CategoryTheory Heights Arith

/-! ## The abelian part -/

variable {A : AGp (Sp qbar)}

private lemma symmetric (M : A.Line) :
    A.IsEven (M * A.negHom.hom.lineMap M) := by
  have e : A.negHom ≫ A.negHom = 𝟙 _ := by apply A.run_ext; intros; simp
  rw [AGp.IsEven, map_mul, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap,
    ← SFT.comp_hom, e, mul_comm]
  simp
  rfl

private lemma dominated [Square] (av : A.AbVar) (p : Web A.alg.X) :
    ∃ L : A.Line, A.IsEven L ∧ ∃ C, ∀ x : A.ratPt, p.height x.val ≤ C + A.nt L x := by
  let s : PrintPair A.alg.X :=
    ⟨p.tensor (p.pull A.negHom.hom), Web.single 1⟩
  have even : A.IsEven s.line := by
    simpa [s, PrintPair.line] using symmetric p.line
  obtain ⟨C, hC⟩ := Canonical.error av (p := s) even (by rfl)
  refine ⟨_, even, C, fun x => ?_⟩
  apply le_trans _ (sub_le_iff_le_add.mp (abs_le.mp (hC x)).2)
  simp only [s, PrintPair.height, Web.height_tensor, Web.height_single, sub_zero, le_add_iff_nonneg_right]
  exact projectiveHeight_nonneg _

variable {G : AGp (Sp qbar)} {ℓ : ℕ}

private lemma projected [Square] (av : A.AbVar) (p : G ⟶ A) (hℓ : 0 < ℓ) (z : G.ratPt) :
    (fun i : Orbit ℓ z => p.pt _ i.x) ∈ group 0 A := by
  have := av.projective
  obtain ⟨w, hw⟩ := Web.exists_embeds A.alg.π
  obtain ⟨L, e, C, b⟩ := dominated av w
  let f := p.pt (q qbar)
  refine mem_of_proj w.generates.hom hw _ (fun i => w.coords (f i.x).val)
    (fun i => w.generates.hasCoords.rep _) (C := C + |A.nt L (f z)|) (fun i => ?_)
  simp only [Pi.zero_apply, weight, Nat.cast_zero, zero_add, mul_one]
  apply (b (f i.x)).trans
  gcongr
  have h : ℓ^i.m • f i.x = i.u • f z := by rw [← map_nsmul, i.rel, map_nsmul]
  have pos : 0 < ((ℓ^i.m : ℕ):ℝ) := by positivity
  apply le_of_mul_le_mul_left _ (pow_pos pos 2)
  rw [← Canonical.nsmul av e, h, Canonical.nsmul av e]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr i.small.le) 2) (abs_nonneg _))

/-! ## Peak grids -/

variable {K : IntermediateField ℚ ℂ} [NumberField K] {ι : Type} [Fintype ι]
variable {P : Peak K ι}

omit [Fintype ι] in
private lemma geom_orbit [Square] (type : P.ExtensionType) (hℓ : 0 < ℓ) (z : P.geom.ratPt) :
    (fun i : Orbit ℓ z => i.x) ∈ group Orbit.m P.geom := by
  obtain ⟨V, T, A, v, t, av, a, p, e⟩ := type
  exact orbit_mem hℓ z v t e (projected av p hℓ z)

variable [PeakGeometry]

private lemma decompose {n : ℕ} [NeZero n] (ad : P.Adapted) (x : ι → ZMod n) :
    ∃ y : ι → P.geom.ratPt, P.gridGeom x = ∑ j, y j ∧
      ∀ j, n • y j = (x j).val • P.jGeom (P.b j).u := by
  choose a ha using fun j => exists_division (P.b j) n
  refine ⟨fun j => (x j).val • P.geomPt.symm (a j), ?_, fun j => ?_⟩
  · apply P.geomPt.injective
    apply P.G.includeBar_injective
    rw [geomPt_gridGeom, ad.grid_box, ← P.b.sum_repr (P.box x)]
    simp only [map_sum, repr_box, natCast_zsmul, map_nsmul, AddEquiv.apply_symm_apply, ha]
  · rw [smul_comm]
    congr 1
    apply P.geomPt.injective
    apply P.G.includeBar_injective
    rw [geomPt_jGeom, includeBar_jBar, map_nsmul, AddEquiv.apply_symm_apply, map_nsmul, ha,
      nsmul_divisionC]

open Transport.Adapter

/-- The height bound needed for paired peak drive, for any prime ℓ. -/
public lemma low [Square] (type : P.ExtensionType) (ad : P.Adapted) (U : Chart P) (ℓ : Nat.Primes) :
    Low P U ℓ := by
  let I := (m : ℕ) × {x : ι → ZMod (ℓ.val ^ m) // Here P U x}
  let d : I → ℕ := Sigma.fst
  let grid (i : I) := P.gridGeom i.2.val
  suffices grid ∈ group d P.geom by
    obtain ⟨C, h⟩ := chart_bound U this fun i => i.2.property
    exact ⟨C, fun m x hx => h ⟨m, x, hx⟩⟩
  choose y sum h using fun i : I => decompose ad i.2.val
  have e : grid = ∑ j, fun i => y i j := funext fun i => by rw [Finset.sum_apply]; exact sum i
  rw [e]
  apply AddSubgroup.sum_mem
  intro j _
  let z := P.jGeom (P.b j).u
  let f (i : I) : Orbit ℓ.val z := ⟨d i, _, _, ZMod.val_lt _, h i j⟩
  exact reindex (geom_orbit type ℓ.property.pos z) f (fun _ => le_rfl)

end OAI.NumberTheory.Transcendence.Exponential.Peak.Sizes

namespace OAI.NumberTheory.Transcendence.Exponential.Transport

public theorem AdapterExists.assemblyStep [Heights.Square] [PeakGeometry] : AdapterExists := by
  intro K _ p _ ι _ _ X ρ peaked
  obtain ⟨P, Q, L, t, s, a, b, left, right, dr, ét⟩ := peaked
  refine ⟨P, Q, L.lat, a, b, left, right, ?_⟩
  filter_upwards [ét, L.grids] with ℓ e g
  exact Peak.Link.uniform dr e g
    (fun U => Peak.Sizes.low t a U ℓ) (fun U => Peak.Sizes.low s b U ℓ)

end OAI.NumberTheory.Transcendence.Exponential.Transport
