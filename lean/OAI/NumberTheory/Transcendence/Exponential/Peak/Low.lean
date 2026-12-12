module

public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
public import OAI.NumberTheory.Transcendence.Geo.Point.AChart
public import OAI.NumberTheory.Transcendence.Geo.Proj.Vector
import OAI.NumberTheory.Transcendence.MixedTate.AV.Sections
import OAI.NumberTheory.Transcendence.Geo.Proj.Sample
import Mathlib.AlgebraicGeometry.PointsPi
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Separation.DisjointCover

/-!
# Low-height families by points in a sequence ring

Fix an index set I and a weight m ≥ 1 (we use 1 + depth). The sequences
in Qbar of heights O(m) form a ring R closed under pointwise inversion,
with profinite spectrum. On a group G we say a sequence is low if it's
the image of an R-point.

Low passes through group operations, lifts through extensions (by local
sections), and implies low coordinate heights.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Peak.Sizes

open AlgebraicGeometry CategoryTheory Arith

variable {I J : Type}
variable (k : Type) [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]

/-! ## Ring of sequences -/

def weight (m : ℕ) : ℝ := m + 1

lemma one_le_weight (m) : 1 ≤ weight m := by simp [weight]

variable (d : I → ℕ)

lemma fixed_le (c : ℝ) (n) : c ≤ |c| * weight n :=
  (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_weight n))

def R : Subalgebra k (I → k) where
  carrier := {a | ∃ C, ∀ i, height (a i) ≤ C * weight (d i)}
  algebraMap_mem' c := ⟨_, fun _ => fixed_le (height c) _⟩
  mul_mem' := by
    rintro a b ⟨c, h⟩ ⟨e, k⟩
    exact ⟨c + e, fun i => (height_mul_le ..).trans (by rw [add_mul]; exact add_le_add (h i) (k i))⟩
  add_mem' := by
    rintro a b ⟨c, h⟩ ⟨e, k⟩
    refine ⟨|Real.log 2| + (c + e), fun i => (height_add_le ..).trans ?_⟩
    rw [add_mul, add_mul]
    exact add_le_add (fixed_le ..) (add_le_add (h i) (k i))

lemma inv_mem {a : I → k} (ha : a ∈ R k d) : a⁻¹ ∈ R k d := by
  obtain ⟨C, h⟩ := ha
  exact ⟨C, fun i => by rw [Pi.inv_apply, height_inv]; exact h i⟩

open PrimeSpectrum in
private lemma af_totally {A : Type} [CommRing A] (ha : ∀ a : A, ∃ b, a*b*a = a) :
    TotallySeparatedSpace (PrimeSpectrum A) := by
  apply totallySeparatedSpace_of_t0_of_basis_clopen
  refine .of_isOpen_of_subset (fun _ h => IsClopen.isOpen h) isTopologicalBasis_basic_opens ?_
  rintro _ ⟨a, rfl⟩
  obtain ⟨b, h⟩ := ha a
  have e : basicOpen (a*b) = basicOpen a := by
    simpa [basicOpen_mul, inf_right_comm] using congrArg basicOpen h
  change IsClopen (basicOpen a).1
  rw [← e]
  exact isClopen_basicOpen_of_mul_add _ (1 - a*b)
    (by rw [mul_sub, mul_one, ← mul_assoc, h, sub_self]) (by simp)

private lemma sp_totally : TotallySeparatedSpace (Sp (R k d)) :=
  af_totally (A := R k d) fun a =>
    ⟨⟨_, inv_mem k d a.2⟩, Subtype.ext (funext fun i => mul_inv_mul_cancel (a.val i))⟩

def read (i : I) : R k d →+* k :=
  (Pi.evalRingHom _ i).comp (R k d).val.toRingHom

lemma detect (a b) (h : ∀ i, read k d i a = read k d i b) : a = b :=
  Subtype.ext (funext h)

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
open Limits in
private lemma detects_range {B : Type} [CommRing B] [T2Space (Sp B)]
    (ev : I → B →+* k)
    (inj : ∀ a b, (∀ i, ev i a = ev i b) → a = b)
    {X Y : Scheme.{0}} (f : X ⟶ Y)
    [IsImmersion f] [QuasiCompact f] (y : Y.pt B)
    (h : ∀ i, ∃ x, f.pt x = y.map (ev i)) :
    ∃ x, f.pt x = y := by
  let u := pullback.fst y.hom f
  have := QuasiCompact.compactSpace_of_compactSpace u
  have : IsClosedImmersion u :=
    ⟨⟨u.isEmbedding, (isCompact_range u.continuous).isClosed⟩⟩
  obtain ⟨x, hx⟩ := u.exists_pt_of_jointly (ev) inj ⟨𝟙 _⟩ (by
    intro i
    obtain ⟨t, ht⟩ := h i
    refine ⟨⟨pullback.lift (Sp.map (ev i)) t.hom (congrArg Scheme.pt.hom ht.symm)⟩, Scheme.pt.ext ?_⟩
    exact (pullback.lift_fst ..).trans (Category.comp_id _).symm)
  have hx' : x.hom ≫ pullback.fst _ _ = 𝟙 _ := congrArg Scheme.pt.hom hx
  refine ⟨(pullback.snd y.hom f).pt x, Scheme.pt.ext ?_⟩
  change (x.hom ≫ pullback.snd _ _) ≫ f = _
  rw [Category.assoc, ← pullback.condition, ← Category.assoc, hx', Category.id_comp]

/-! ## Low points -/

abbrev base : (Sp k).pt (R k d) := Sp.pt (algebraMap k _)

abbrev q : (Sp k).pt k := Sp.pt (.id _)

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
lemma change_base {B C : Type} [CommRing B] [CommRing C]
    [Algebra k B] [Algebra k C] (f : B →ₐ[k] C) :
    (Sp.pt (algebraMap k _)).map f.toRingHom = Sp.pt (algebraMap k _) := by
  simp

lemma base_read (i) : (base k d).map (read k d i) = q k := by
  simp [base, read, q]
  rfl

variable {k}
variable {G H K : AGp (Sp k)}

def each (i : I) : G.pt (base k d) →+ G.ratPt := G.map _ (base_read k d i)

/-- Subgroup of low families. -/
def group (G : AGp (Sp k)) : AddSubgroup (I → G.ratPt) :=
  (AddMonoidHom.pi (each d)).range

variable {d}

lemma mem_iff (x : I → G.ratPt) :
    x ∈ group d G ↔ ∃ y, ∀ i, each d i y = x i :=
  exists_congr (fun _ => funext_iff)

lemma map_mem (f : G ⟶ H) {x : I → G.ratPt} (hx : x ∈ group d G) :
    (fun i => f.pt (q k) (x i)) ∈ group d H := by
  obtain ⟨y, hy⟩ := (mem_iff _).mp hx
  refine (mem_iff _).mpr ⟨f.pt _ y, fun i => ?_⟩
  rw [← hy i]
  exact (f.naturality _ _ _).symm

lemma reindex {x : I → G.ratPt} (hx : x ∈ group d G) {e : J → ℕ} (f : J → I)
    (h : ∀ j, d (f j) ≤ e j) :
    (fun j => x (f j)) ∈ group e G := by
  obtain ⟨y, hy⟩ := (mem_iff _).mp hx
  let g : R k d →ₐ[k] J → k :=
    AlgHom.pi fun j => (Pi.evalAlgHom _ _ (f j)).comp (R k d).val
  let g' := g.codRestrict (R k e) fun a => by
    obtain ⟨C, hC⟩ := a.2
    refine ⟨|C|, fun j => (hC (f j)).trans ?_⟩
    unfold weight
    exact mul_le_mul (le_abs_self _) (add_le_add_left (Nat.cast_le.mpr (h j)) 1)
      (add_nonneg (Nat.cast_nonneg _) zero_le_one) (abs_nonneg _)
  refine (mem_iff _).mpr ⟨G.map _ (change_base k g') y, fun j => ?_⟩
  rw [each, AGp.map_map]
  exact hy _

lemma mem_of_lift {x : I → G.ratPt} (y : G.alg.X.pt (R k d))
    (h : ∀ i, y.map (read k d i) = (x i).val) : x ∈ group d G := by
  have t : G.alg.π.pt y = base k d := by
    apply (Function.LeftInverse.injective Sp.pt_toRingHom)
    refine RingHom.ext fun a => detect k d _ _ fun i => ?_
    have e : (G.alg.π.pt y).map (read k d i) = (base k d).map (read k d i) := by
      rw [← Scheme.pt.pt_map, h, (x i).property, base_read]
    have e' := congrArg Scheme.pt.toRingHom e
    rw [Sp.toRingHom_map, Sp.toRingHom_map] at e'
    exact DFunLike.congr_fun e' a
  exact (mem_iff _).mpr ⟨⟨y, t⟩, fun i => AGp.pt.ext (h i)⟩

lemma mem_finite (d : I → ℕ) [Finite J] (x : J → G.ratPt) (f : I → J) :
    (fun i => x (f i)) ∈ group d G := by
  obtain ⟨y, hy⟩ := pointsPi_surjective (fun _ : J => .of k) G.alg.X (fun j => (x j).val.hom)
  let z : G.alg.X.pt (J → k) := ⟨y⟩
  let g := (AlgHom.pi (fun i => Pi.evalAlgHom k (fun _ => k) (f i))).codRestrict (R k d) (by
    intro a
    obtain ⟨C, hC⟩ := Finite.bddAbove_range fun j => height (a j)
    exact ⟨|C|, fun i => (hC (Set.mem_range_self _)).trans (fixed_le ..)⟩)
  refine mem_of_lift (z.map g.toRingHom) ?_
  intro i
  rw [Scheme.pt.map_map]
  exact Scheme.pt.ext (congrFun hy (f i))

lemma zero_of_each (x : G.pt (base k d)) (h : ∀ i, each d i x = 0) : x = 0 := by
  let f : Sp k ⟶ G.alg.X := G.zeroHom.hom
  have e : f ≫ G.alg.π = 𝟙 _ := G.zeroHom.over
  have : IsClosedImmersion (f ≫ G.alg.π) := e ▸ inferInstanceAs (IsClosedImmersion (𝟙 (Sp k)))
  have : IsClosedImmersion f := .of_comp f G.alg.π
  obtain ⟨s, hs⟩ := f.exists_pt_of_jointly (read k d) (detect k d) x.val
    (fun i => ⟨q k, (AGp.zeroHom_val ..).trans (congrArg AGp.pt.val (h i).symm)⟩)
  have es : s = base k d := by
    rw [← x.property, ← hs, ← Scheme.pt.pt_comp, e]
    simp
  subst s
  exact AGp.pt.ext (hs.symm.trans (AGp.zeroHom_val ..))

lemma mem_of_ker {g : G ⟶ H} {p : H ⟶ K} (ext : AGp.Extension g p)
    {x : I → G.ratPt} (h : (fun i => g.pt _ (x i)) ∈ group d H) :
    x ∈ group d G := by
  obtain ⟨y, hy⟩ := (mem_iff _).mp h
  have e : p.pt _ y = 0 := zero_of_each _ fun i => by
    rw [each, ← p.naturality, ← each, hy, ext.zero_pt]
  obtain ⟨z, rfl⟩ := (ext.exact _ _).mp e
  refine (mem_iff _).mpr ⟨z, fun i => ext.inj _ ?_⟩
  rw [each, g.naturality]
  exact hy i

section Lift
open Limits TopologicalSpace

set_option backward.isDefEq.respectTransparency false in
private lemma lift_profinite {X Y Z : Scheme.{0}} [CompactSpace Z]
    [TotallySeparatedSpace Z] (p : X ⟶ Y)
    (localSections : ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧ ∃ s, s ≫ p = U.ι)
    (f : Z ⟶ Y) :
    ∃ g, g ≫ p = f := by
  choose U mem s sec using localSections
  have cover : IsOpenCover (fun y => f ⁻¹ᵁ U y) := by
    refine top_le_iff.mp fun z _ => Opens.mem_iSup.mpr ⟨f z, mem (f z)⟩
  obtain ⟨n, W, sub, cov, pair⟩ := cover.exists_finite_nonempty_disjoint_clopen_cover
  let V (j : Fin n) : Z.Opens := (W j).toOpens
  obtain ⟨h⟩ := nonempty_isColimit_cofanMk_of (fun i => (V i).ι) (by
    simp only [Scheme.Opens.opensRange_ι]
    exact top_le_iff.mp fun z hz => Opens.mem_iSup.mpr (Set.mem_iUnion.mp (cov hz))) (by
    simp only [Scheme.Opens.opensRange_ι]
    exact fun _ _ ne => disjoint_iff.mpr (congrArg Clopens.toOpens (disjoint_iff.mp (pair ne))))
  choose y le using fun j => (sub j).2
  let t j := f.resLE (U (y j)) (V j) (le j) ≫ s (y j)
  refine ⟨h.desc (Cofan.mk _ t), Cofan.IsColimit.hom_ext h _ _ (fun j => ?_)⟩
  refine (h.fac_assoc (Cofan.mk X t) ⟨j⟩ p).trans ?_
  change t j ≫ p = (V j).ι ≫ f
  unfold t
  rw [Category.assoc, sec]
  simp

end Lift

lemma lift_mem {g : G ⟶ H} {p : H ⟶ K} (e : AGp.Extension g p)
    {x : I → K.ratPt} (hx : x ∈ group d K) :
    ∃ y ∈ group d H, ∀ i, p.pt _ (y i) = x i := by
  have := sp_totally k d
  obtain ⟨z, hz⟩ := (mem_iff _).mp hx
  have : CompactSpace (Sp (R k d)) := PrimeSpectrum.compactSpace
  obtain ⟨t, ht⟩ := lift_profinite p.alg.hom (fun y => by
    obtain ⟨U, mem, s, h⟩ := e.exists_section y
    exact ⟨U, mem, s.hom, congrArg SFT.Hom.hom h⟩) z.val.hom
  have tbase : H.alg.π.pt ⟨t⟩ = base k d := by
    rw [← z.property]
    apply Scheme.pt.ext
    exact (show t ≫ _ = z.val.hom ≫ _ by rw [← ht, Category.assoc, p.alg.over])
  let w : H.pt (base k d) := ⟨⟨t⟩, tbase⟩
  have he : p.pt _ w = z := AGp.pt.ext (by rw [← AGp.alg_val]; exact Scheme.pt.ext ht)
  refine ⟨_, (mem_iff _).mpr ⟨w, fun _ => rfl⟩, fun i => ?_⟩
  rw [each, p.naturality, he]
  exact hz i

lemma chart_bound (c : AChart G.alg.π) {x : I → G.ratPt} (hx : x ∈ group d G)
    (here : ∀ i, (x i).val.support ∈ c.U) :
    ∃ C, ∀ i, affineHeight (c.ev (x i).val) ≤ C * weight (d i) := by
  have := sp_totally k d
  obtain ⟨y, hy⟩ := (mem_iff _).mp hx
  have h (i) : y.val.map (read k d i) = (x i).val := congrArg AGp.pt.val (hy i)
  obtain ⟨z, hz⟩ := detects_range k _ (detect k d) c.U.ι y.val (by
    intro i
    apply (Scheme.pt.mem_range_pt_iff ..).mpr
    rw [h, c.U.range_ι]
    exact here i)
  have inU (s) : y.val.hom s ∈ c.U := by
    rw [← hz]
    exact (z.hom s).property
  have step (j) : ∃ C, ∀ i, height (c.ev (x i).val j) ≤ C * weight (d i) := by
    obtain ⟨a, ha⟩ := y.val.exists_reads_of_reg (fun s => c.reg j _ (inU s))
    obtain ⟨C, hC⟩ := a.2
    refine ⟨C, fun i => ?_⟩
    rw [AChart.ev, ← h, (ha.map _).eval]
    exact hC i
  choose C hC using step
  exact ⟨∑ j, C j, fun i => (affineHeight_le_sum _).trans (by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => hC j i)⟩

section Projective
open Limits PSpace

variable {α : Type} [Finite α]

private lemma low_proj_lift (x : I → (PSpace α).pt k) (v : I → α → k)
    (h : ∀ i, Rep (x i) (v i)) {C : ℝ} (hc : ∀ i, projectiveHeight (v i) ≤ C * weight (d i)) :
    ∃ y, ∀ i, Scheme.pt.map y (read k d i) = x i := by
  choose j hj using fun i => exists_inChart (x i)
  let w i := normVec (j i) (x i)
  have one i : w i (j i) = 1 := (hj i).normVec_self
  have low i : affineHeight (w i) ≤ C * weight (d i) := by
    obtain ⟨u, hu⟩ := (h i).exists_unit_smul (hj i).rep
    rw [affineHeight_of_one ⟨_, one i⟩, ← show _ = w i from hu]
    exact (projectiveHeight_mul_le (Set.finite_range _) (u:k)).trans (hc i)
  let W (a : α) : R k d :=
    ⟨fun i => w i a, C, fun i => (height_le_affineHeight (Set.finite_range _) a).trans (low i)⟩
  have hw : Unimod W := by
    classical
    let p (a : α) : R k d := ⟨fun i => if a = j i then 1 else 0, 0, fun i => by
      by_cases e : a = j i <;> simp [e]⟩
    let := Fintype.ofFinite α
    have e : ∑ a, p a * W a = 1 := by
      refine detect k d _ _ fun i => ?_
      rw [map_sum, map_one]
      simp_rw [map_mul]
      change ∑ a, (if a = j i then 1 else 0 : k) * w i a = 1
      simp [one]
    rw [Unimod, Ideal.eq_top_iff_one, ← e]
    exact Ideal.sum_mem _ fun a _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a, rfl⟩)
  obtain ⟨y, hy⟩ := hw.exists_pt
  exact ⟨y, fun i => (hy.map _).unique (hj i).rep⟩

lemma mem_of_proj (f : G.alg.X ⟶ PSpace α)
    (closed : IsClosedImmersion (prod.lift G.alg.π f))
    (x : I → G.ratPt) (v : I → α → k)
    (h : ∀ i, Rep (f.pt (x i).val) (v i)) {C : ℝ}
    (hc : ∀ i, projectiveHeight (v i) ≤ C * weight (d i)) :
    x ∈ group d G := by
  let g := prod.lift G.alg.π f
  obtain ⟨y, hy⟩ := low_proj_lift _ v h hc
  let z : Scheme.pt (Sp k ⨯ PSpace α) (R k d) := ⟨prod.lift (base k d).hom y.hom⟩
  have e (i) : g.pt (x i).val = z.map (read k d i) := by
    apply Scheme.pt.ext
    change (x i).val.hom ≫ prod.lift _ _ = Sp.map _ ≫ prod.lift _ _
    rw [prod.comp_lift, prod.comp_lift]
    exact congrArg₂ prod.lift (congrArg Scheme.pt.hom ((x i).property.trans (base_read k d i).symm))
      (congrArg Scheme.pt.hom (hy i).symm)
  obtain ⟨a, ha⟩ := g.exists_pt_of_jointly _ (detect k d) z (fun i => ⟨_, e i⟩)
  refine mem_of_lift a (fun i => g.pt_injective ?_)
  rw [e, Scheme.pt.pt_map, ha]

end Projective

section Coords

variable {α : Type}

lemma vec_mem (c : G.VectorCoords α) (x : I → G.ratPt) :
    x ∈ group d G ↔ ∀ a, (fun i => c.pt _ (x i) a) ∈ R k d := by
  rw [mem_iff]
  constructor
  · rintro ⟨y, hy⟩ a
    simp_rw [← hy, each, c.naturality]
    exact (c.pt _ y a).2
  · intro h
    refine ⟨(c.pt _).symm fun a => ⟨_, h a⟩, fun i => (c.pt _).injective ?_⟩
    funext a
    rw [each, c.naturality, AddEquiv.apply_symm_apply]
    rfl

lemma tor_mem (c : G.TorusCoords α) (x : I → G.ratPt) :
    x ∈ group d G ↔ ∀ a, (fun i => (c.pt _ (x i) a).toMul.val) ∈ R k d := by
  rw [mem_iff]
  constructor
  · rintro ⟨y, hy⟩ a
    simp_rw [← hy, each, c.naturality]
    exact (c.pt _ y a).toMul.val.property
  · intro h
    let w a : (R k d)ˣ :=
      .mkOfMulEqOne ⟨_, h a⟩ ⟨_, inv_mem _ _ (h a)⟩
        (Subtype.ext (funext fun i => mul_inv_cancel₀ (c.pt _ (x i) a).toMul.ne_zero))
    refine ⟨(c.pt _).symm fun a => .ofMul (w a), fun i => (c.pt _).injective ?_⟩
    funext a
    apply Additive.toMul.injective
    rw [each, c.naturality, AddEquiv.apply_symm_apply]
    exact Units.ext rfl

end Coords

end OAI.NumberTheory.Transcendence.Exponential.Peak.Sizes
