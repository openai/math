module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.Affine
public import OAI.NumberTheory.Transcendence.Geo.Smooth.NilLift
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Tangent

/-! # Finite differences and partial derivatives in étale coordinates; critical points

Given a regular function `g` on `X`, on `X ×_S X`, locally along the diagonal,

  `g(x₁) - g(x₂) = ∑ i, (zᵢ(x₁) - zᵢ(x₂)) uᵢ(x₁,x₂)`

for any given étale coordinates `z` over `S` (see `Chart.exists_difference`).
Restricting `uᵢ` to the diagonal yields the i-th partial derivative.
This gives an algebraic proof of regularity of the stalkwise-defined raw
partial derivatives (`Chart.regAt_derivRaw`).

We also introduce predicates `Critical` at local-ring-valued points, and
`Morse` meaning nondegenerate critical point at field-valued points (though
we state the definitions and some lemmas generally). These are phrased via
tangent vectors for ease of functoriality under base change and étale maps.
See `Chart.critical_iff`, `Chart.morse_iff` for coordinate descriptions.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits Filter Topology

universe u

namespace RingHom

variable {R A k : Type*} [CommRing R] [CommRing A] [CommRing k]
  {ι : Type*} {f : R →+* A} {z : ι → A}

open Classical in
/-- Partial derivative in the chart `z`, or 0 outside the formal chart case. -/
def partDeriv (f : R →+* A) (z : ι → A) (i : ι) : f.Tangent (RingHom.id A) :=
  if h : f.FormalChart z then
    ((h.bijective_evalPi (RingHom.id A)).2 (fun j ↦ if i = j then 1 else 0)).choose
  else 0

lemma FormalChart.partDeriv_coord [inst : DecidableEq ι] (h : f.FormalChart z) (i j : ι) :
    f.partDeriv z i (z j) = if i = j then 1 else 0 := by
  rw [partDeriv, dite_eq_left h]
  obtain rfl : inst = fun _ _ ↦ Classical.propDecidable _ := Subsingleton.elim ..
  exact congrFun ((h.bijective_evalPi (RingHom.id A)).2
    (fun j ↦ @ite _ (i = j) (Classical.propDecidable _) 1 0)).choose_spec j

def partDir (f : R →+* A) (x : A →+* k) (z : ι → A) (i : ι) : f.Tangent x :=
  Tangent.map x (f.partDeriv z i)

lemma partDir_apply (x : A →+* k) (i : ι) (a : A) :
    f.partDir x z i a = x (f.partDeriv z i a) := rfl

lemma FormalChart.partDir_coord [DecidableEq ι] (h : f.FormalChart z) (x : A →+* k) (i j : ι) :
    f.partDir x z i (z j) = if i = j then 1 else 0 := by
  rw [partDir_apply, h.partDeriv_coord]
  split <;> simp

lemma FormalChart.sum_smul_partDir [Fintype ι] (h : f.FormalChart z) {x : A →+* k}
    (v : f.Tangent x) : ∑ i, v (z i) • f.partDir x z i = v := by
  classical
  exact h.unramCoord.ext_tangent fun i ↦ by simp [h.partDir_coord]

lemma FormalChart.tangent_eq_sum [Fintype ι] (h : f.FormalChart z) {x : A →+* k}
    (v : f.Tangent x) (a : A) :
    v a = ∑ i, v (z i) * x (f.partDeriv z i a) := by
  simpa only [Tangent.sum_apply, Tangent.smul_apply, partDir_apply] using
    DFunLike.congr_fun (h.sum_smul_partDir v).symm a

lemma FormalChart.partDeriv_map {S B : Type*} [CommRing S] [CommRing B] {g : S →+* B}
    (h : f.FormalChart z) (a : R →+* S) (b : A →+* B) (sq : b.comp f = g.comp a)
    (hg : g.FormalChart (b ∘ z)) (i : ι) (c : A) :
    g.partDeriv (b ∘ z) i (b c) = b (f.partDeriv z i c) := by
  classical
  have : Tangent.push a b sq (RingHom.id_comp b) (g.partDeriv (b ∘ z) i) =
      f.partDir b z i :=
    h.unramCoord.ext_tangent fun j ↦ (hg.partDeriv_coord i j).trans (h.partDir_coord b i j).symm
  exact DFunLike.congr_fun this c

private def bracket (v w : f.Tangent (RingHom.id A)) : f.Tangent (RingHom.id A) :=
  Tangent.mk (fun a ↦ v (w a) - w (v a)) (by intros; simp; ring)
    (by intros; simp [Tangent.leibniz]; ring) (by simp)

lemma partDeriv_comm (f : R →+* A) (z : ι → A) (i j : ι) (a : A) :
    f.partDeriv z i (f.partDeriv z j a) = f.partDeriv z j (f.partDeriv z i a) := by
  classical
  by_cases h : f.FormalChart z
  · have eq : bracket (f.partDeriv z i) (f.partDeriv z j) = 0 :=
      h.unramCoord.ext_tangent fun l ↦ by
        simp only [bracket, Tangent.mk_apply, h.partDeriv_coord]
        split_ifs <;> simp
    exact sub_eq_zero.mp (DFunLike.congr_fun eq a)
  · simp [partDeriv, h]

lemma Tangent.apply_eq_zero_of_mem_sq {x : A →+* k} (v : f.Tangent x)
    {a : A} (h : a ∈ RingHom.ker x ^ 2) : v a = 0 := by
  rw [sq] at h
  refine Submodule.smul_induction_on h (fun b hb c hc ↦ ?_)
    (fun _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero])
  rw [smul_eq_mul, Tangent.leibniz, RingHom.mem_ker.mp hb, RingHom.mem_ker.mp hc]
  simp

lemma Tangent.apply_mem_pow (v : f.Tangent (RingHom.id A))
    {I : Ideal A} {a : A} {n : ℕ} (h : a ∈ I ^ (n + 1)) :
    v a ∈ I ^ n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ'] at h
    refine Submodule.smul_induction_on h (fun b hb c hc ↦ ?_)
      (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
    rw [smul_eq_mul, Tangent.leibniz]
    refine add_mem ?_ (Ideal.mul_mem_right _ _ hc)
    rw [pow_succ']
    exact Ideal.mul_mem_mul hb (ih hc)

lemma Tangent.apply_pow {x : A →+* k} (v : f.Tangent x) (a : A) (n : ℕ) :
    v (a ^ n) = n * x a ^ (n - 1) * v a := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [pow_succ', Tangent.leibniz, ih, map_pow]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring

end RingHom

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {f : X ⟶ S} {ι : Type*} {x : X}
  {A : Type u} [CommRing A] [IsLocalRing A] {p : X.pt A}

namespace Tangent

variable (v : f.Tangent p)

lemma raw_congr {s t : X.Raw} (h : s p.support = t p.support) :
    v.raw s = v.raw t := congrArg v h

@[simp] lemma raw_neg (s : X.Raw) : v.raw (-s) = -v.raw s := map_neg v (s _)

@[simp] lemma raw_sum (s : Finset ι) (t : ι → X.Raw) :
    v.raw (∑ i ∈ s, t i) = ∑ i ∈ s, v.raw (t i) := by simp [raw]

lemma raw_pow (s : X.Raw) (n : ℕ) :
    v.raw (s ^ n) = n * p.eval s ^ (n - 1) * v.raw s :=
  RingHom.Tangent.apply_pow v (s _) n

end Tangent

/-- Raw partial derivative as a derivation of raw rings. Useful on
the locus where `z` gives a chart. -/
def derivRaw (f : X ⟶ S) (z : ι → X.Raw) (i : ι) :
    f.rawMap.Tangent (RingHom.id X.Raw) :=
  .mk (fun g x ↦ (f.mapOs x).partDeriv (fun j ↦ z j x) i (g x))
    (fun g h ↦ funext fun x ↦ map_add _ (g x) (h x))
    (fun g h ↦ funext fun x ↦ RingHom.Tangent.leibniz _ (g x) (h x))
    (fun r ↦ funext fun x ↦ RingHom.Tangent.base _ (r (f x)))

variable (f) (z : ι → X.Raw)

lemma derivRaw_apply (i : ι) (g : X.Raw) (x : X) :
    f.derivRaw z i g x = (f.mapOs x).partDeriv (fun j ↦ z j x) i (g x) := rfl

lemma derivRaw_congr (i : ι) {g h : X.Raw} (e : g x = h x) :
    f.derivRaw z i g x = f.derivRaw z i h x :=
  congrArg ((f.mapOs x).partDeriv _ _) e

lemma derivRaw_mul (i : ι) (g h : X.Raw) :
    f.derivRaw z i (g * h) = g * f.derivRaw z i h + h * f.derivRaw z i g :=
  RingHom.Tangent.leibniz _ g h

lemma derivRaw_comm (i j : ι) (g : X.Raw) :
    f.derivRaw z i (f.derivRaw z j g) = f.derivRaw z j (f.derivRaw z i g) :=
  funext fun _ ↦ RingHom.partDeriv_comm ..

/-- Tangent along a coordinate direction (if `z` gives a chart). -/
def coordDir (p : X.pt A) (i : ι) : f.Tangent p :=
  (f.mapOs p.support).partDir p.evalOs (fun j ↦ z j p.support) i

lemma coordDir_raw (p : X.pt A) (i : ι) (g : X.Raw) :
    (f.coordDir z p i).raw g = p.eval (f.derivRaw z i g) := rfl

variable {f}

namespace Chart

lemma derivRaw_coord [DecidableEq ι] (c : f.Chart x (fun i ↦ z i x)) (i j : ι) :
    f.derivRaw z i (z j) x = if i = j then 1 else 0 :=
  c.formal.partDeriv_coord i j

lemma coordDir_raw_coord [DecidableEq ι]
    (c : f.Chart p.support (fun i ↦ z i p.support)) (i j : ι) :
    (f.coordDir z p i).raw (z j) = if i = j then 1 else 0 :=
  c.formal.partDir_coord p.evalOs i j

lemma sum_smul_coordDir [Fintype ι]
    (c : f.Chart p.support (fun i ↦ z i p.support)) (v : f.Tangent p) :
    ∑ i, v.raw (z i) • f.coordDir z p i = v :=
  c.formal.sum_smul_partDir v

lemma raw_eq_sum [Fintype ι]
    (c : f.Chart p.support (fun i ↦ z i p.support)) (v : f.Tangent p) (g : X.Raw) :
    v.raw g = ∑ i, v.raw (z i) * p.eval (f.derivRaw z i g) :=
  c.formal.tangent_eq_sum v _

variable {Y T : Scheme.{u}} {f' : Y ⟶ T} {y : Y}

lemma derivRaw_map (a : Y ⟶ X) (b : T ⟶ S) (sq : a ≫ f = f' ≫ b)
    (c : f.Chart (a y) (fun i ↦ z i (a y)))
    (c' : f'.Chart y (fun i ↦ a.rawMap (z i) y)) (i : ι) (g : X.Raw) :
    f'.derivRaw (fun i ↦ a.rawMap (z i)) i (a.rawMap g) y =
      a.rawMap (f.derivRaw z i g) y := by
  have e : b (f' y) = f (a y) := congrArg (fun g : Y ⟶ S ↦ g y) sq.symm
  refine c.formal.partDeriv_map (b.mapOs' _ _ e) (a.mapOs y) ?_ c'.formal i (g _)
  refine (a.comp_mapOs' f y _ _ rfl rfl).symm.trans (Eq.trans ?_ (f'.comp_mapOs' b y _ _ rfl e))
  simp only [sq]

lemma baseChange_raw {a : Y ⟶ X} {b : T ⟶ S} (sq : IsPullback a f' f b)
    (c : f.Chart (a y) (fun i ↦ z i (a y))) :
    f'.Chart y (fun i ↦ a.rawMap (z i) y) :=
  c.baseChange sq

lemma derivRaw_baseChange {a : Y ⟶ X} {b : T ⟶ S} (sq : IsPullback a f' f b)
    (c : f.Chart (a y) (fun i ↦ z i (a y))) (i : ι) (g : X.Raw) :
    f'.derivRaw (fun i ↦ a.rawMap (z i)) i (a.rawMap g) y =
      a.rawMap (f.derivRaw z i g) y :=
  c.derivRaw_map z a b sq.w (c.baseChange_raw z sq) i g

end Chart

/-! ## Finite differences -/

open Scheme.pt

lemma Chart.eval_sub_mem (c : f.Chart x (fun i ↦ z i x))
    {B : Type u} [CommRing B] [IsLocalRing B] {r : A →+* B} [IsLocalHom r]
    {p q : X.pt A} (hx : p.support = x)
    (hr : p.map r = q.map r) (e : f.pt p = f.pt q) (g : X.Raw) :
    p.eval g - q.eval g ∈ Ideal.span (Set.range fun i ↦ p.eval (z i) - q.eval (z i)) := by
  let I := Ideal.span (Set.range fun i ↦ p.eval (z i) - q.eval (z i))
  have le : I ≤ RingHom.ker r := Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ by
    apply RingHom.mem_ker.mpr
    rw [map_sub, ← eval_map, ← eval_map, hr, sub_self])
  let r' := Ideal.Quotient.lift I r (fun _ ha ↦ le ha)
  have := r'.domain_nontrivial
  let π := Ideal.Quotient.mk I
  have surj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective π surj
  have := IsLocalRing.of_surjective π surj
  have : IsLocalHom r' := ⟨by
    rintro a ha
    obtain ⟨b, rfl⟩ := surj a
    exact (IsUnit.of_map r b ha).map π⟩
  have : p.map π = q.map π := c.ext_local (p := r') z
    ((support_map ..).trans hx) (by rw [Scheme.pt.map_map, Scheme.pt.map_map]; exact hr)
    (by rw [pt_map, pt_map, e]) fun i ↦ by
      rw [eval_map, eval_map]
      exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_range_self i))
  apply Ideal.Quotient.eq.mp
  rw [← eval_map, ← eval_map, this]

variable {W : Scheme.{u}} {a b : W ⟶ X} {d : X ⟶ W}

lemma Chart.diff_mem (c : f.Chart x (fun i ↦ z i x))
    (e : a ≫ f = b ≫ f) (da : d ≫ a = 𝟙 X) (db : d ≫ b = 𝟙 X) (g : X.Raw) :
    a.rawMap g (d x) - b.rawMap g (d x) ∈
      Ideal.span (Set.range fun i ↦ a.rawMap (z i) (d x) - b.rawMap (z i) (d x)) := by
  simpa only [eval_pt, eval_ptOs] using
    c.eval_sub_mem z (p := a.pt (W.ptOs (d x))) (q := b.pt (W.ptOs (d x))) (r := d.mapOs x)
      (by rw [support_pt, support_ptOs, ← comp_apply, da]; rfl)
      (by rw [← pt_map, ← pt_map, ← pt_ptOs, ← pt_comp, ← pt_comp, da, db])
      (by rw [← pt_comp, ← pt_comp, e]) g

section fintype

variable [Fintype ι]

/-- Finite-difference identity at `y` expressing `g(a) - g(b)` as a linear
combination of the `zᵢ(a) - zᵢ(b)`. -/
def DifferenceAt (a b : W ⟶ X) (y : W) (z : ι → X.Raw) (g : X.Raw) (u : ι → W.Raw) : Prop :=
  a.rawMap g y - b.rawMap g y =
    ∑ i, (a.rawMap (z i) y - b.rawMap (z i) y) * u i y

lemma Chart.exists_difference (c : f.Chart x (fun i ↦ z i x))
    (e : a ≫ f = b ≫ f) (da : d ≫ a = 𝟙 X) (db : d ≫ b = 𝟙 X) (g : X.Raw) :
    ∃ u : ι → W.Raw, (∀ i, W.RegAt (d x) (u i)) ∧ DifferenceAt a b (d x) z g u := by
  obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun (W.Os (d x))).mp
    (c.diff_mem z e da db g)
  choose u hu eu using fun i ↦ W.exists_regAt (v i)
  refine ⟨u, hu, hv.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)⟩
  rw [smul_eq_mul, mul_comm, eu]

variable {z} {g : X.Raw} {u : ι → W.Raw}

lemma differenceAt_iff {y : W} : DifferenceAt a b y z g u ↔
    (a.rawMap g - b.rawMap g) y =
      (∑ i, (a.rawMap (z i) - b.rawMap (z i)) * u i) y := by
  simp [DifferenceAt]

lemma DifferenceAt.eventually {y : W} (h : DifferenceAt a b y z g u)
    (ha : a y = x) (hb : b y = x)
    (hz : ∀ i, X.RegAt x (z i)) (hg : X.RegAt x g) (hu : ∀ i, W.RegAt y (u i)) :
    ∀ᶠ y' in 𝓝 y, DifferenceAt a b y' z g u := by
  have reg {t} (ht : X.RegAt x t) : W.RegAt y (a.rawMap t - b.rawMap t) :=
    .sub (.map a y (ha.symm ▸ ht)) (.map b y (hb.symm ▸ ht))

  simp only [differenceAt_iff]
  refine (reg hg).eventuallyEq ?_ (differenceAt_iff.mp h)
  exact (W.regAtSubring y).sum_mem fun i _ ↦ (reg (hz i)).mul (hu i)

lemma DifferenceAt.raw_eq_sum (sq : IsPullback a b f f)
    {q : W.pt A} (ha : a.pt q = p) (hb : b.pt q = p)
    (h : DifferenceAt a b q.support z g u)
    (v : f.Tangent p) :
    v.raw g = ∑ i, v.raw (z i) * q.eval (u i) := by
  obtain ⟨w, hw⟩ := (bijective_prod_relD sq rfl sq.w.symm ha hb).2 (v, 0)
  obtain ⟨hwa, hwb⟩ := Prod.mk.inj hw
  have raw (t) : w.raw (a.rawMap t - b.rawMap t) = v.raw t := by
    rw [Tangent.raw_sub, ← relD_raw a (g := f) rfl ha,
      ← relD_raw b sq.w.symm hb, hwa, hwb, Tangent.zero_raw, sub_zero]
  rw [← raw, w.raw_congr (differenceAt_iff.mp h), Tangent.raw_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Tangent.raw_mul, map_sub, ← eval_pt, ← eval_pt, ha, hb, sub_self, zero_mul, zero_add,
      raw, mul_comm]

lemma DifferenceAt.eval_eq (sq : IsPullback a b f f)
    {q : W.pt A} (ha : a.pt q = p) (hb : b.pt q = p)
    (h : DifferenceAt a b q.support z g u)
    (c : f.Chart p.support (fun i ↦ z i p.support)) (i : ι) :
    q.eval (u i) = p.eval (f.derivRaw z i g) := by
  classical
  rw [← coordDir_raw, h.raw_eq_sum sq ha hb]
  simp [c.coordDir_raw_coord z]

lemma DifferenceAt.diag_eq (sq : IsPullback a b f f)
    (da : d ≫ a = 𝟙 X) (db : d ≫ b = 𝟙 X)
    (h : DifferenceAt a b (d x) z g u)
    (c : f.Chart x (fun i ↦ z i x)) (i : ι) :
    d.rawMap (u i) x = f.derivRaw z i g x := by
  simpa only [eval_pt, eval_ptOs] using
    DifferenceAt.eval_eq (z := z) (g := g) (u := u) sq
      (q := d.pt (X.ptOs x)) (p := X.ptOs x)
      (by rw [← pt_comp, da, pt_id]) (by rw [← pt_comp, db, pt_id])
      (by rwa [support_pt, support_ptOs]) (by rwa [support_ptOs]) i

end fintype

lemma Chart.regAt_derivRaw [Finite ι] (c : f.Chart x (fun i ↦ z i x))
    (hz : ∀ i, X.RegAt x (z i)) {g : X.Raw} (hg : X.RegAt x g) (i : ι) :
    X.RegAt x (f.derivRaw z i g) := by
  let := Fintype.ofFinite ι
  suffices ∀ {W : Scheme.{u}} {a b : W ⟶ X} {d : X ⟶ W}, IsPullback a b f f →
      d ≫ a = 𝟙 X → d ≫ b = 𝟙 X → X.RegAt x (f.derivRaw z i g) from
    this (.of_hasPullback f f) (pullback.diagonal_fst f) (pullback.diagonal_snd f)
  intro W a b d sq da db
  obtain ⟨u, hu, h⟩ := c.exists_difference z sq.w da db g
  refine ((hu i).map d x).congr ?_
  have ha : a (d x) = x := by rw [← comp_apply, da]; rfl
  have hb : b (d x) = x := by rw [← comp_apply, db]; rfl
  filter_upwards [c.eventually z hz, (d.continuous.tendsto x).eventually
    (h.eventually ha hb hz hg hu)] with y cy hy
  exact hy.diag_eq sq da db cy i

end AlgebraicGeometry.Scheme.Hom

namespace RingHom

variable {R A k : Type*} [CommRing R] [CommRing A] [CommRing k]
  {ι : Type*} {f : R →+* A} {z : ι → A}

/-- The ideal of derivatives of `g` relative to `f`. -/
def critIdeal (f : R →+* A) (g : A) : Ideal A :=
  LinearMap.range (Tangent.eval (f := f) (x := RingHom.id A) g)

lemma mem_critIdeal {g a : A} : a ∈ f.critIdeal g ↔
    ∃ v : f.Tangent (RingHom.id A), v g = a := .rfl

lemma critIdeal_le_ker {g : A} {x : A →+* k} (h : ∀ v : f.Tangent x, v g = 0) :
    f.critIdeal g ≤ RingHom.ker x := by
  intro a ha
  obtain ⟨v, rfl⟩ := mem_critIdeal.mp ha
  exact h (Tangent.map x v)

lemma partDeriv_mem_critIdeal (f : R →+* A) (z : ι → A) (i : ι) (g : A) :
    f.partDeriv z i g ∈ f.critIdeal g :=
  mem_critIdeal.mpr ⟨_, rfl⟩

lemma FormalChart.critIdeal_eq [_root_.Finite ι] (c : f.FormalChart z) (g : A) :
    f.critIdeal g = Ideal.span (Set.range fun i ↦ f.partDeriv z i g) := by
  apply le_antisymm
  · let := Fintype.ofFinite ι
    intro a ha
    obtain ⟨v, rfl⟩ := mem_critIdeal.mp ha
    rw [c.tangent_eq_sum v g]
    exact sum_mem fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))

  · exact Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ partDeriv_mem_critIdeal ..)

end RingHom

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {A : Type u} [CommRing A] [IsLocalRing A] {ι : Type*}

/-- Critical point (relative to `f`). For `f` smooth, this says that all
partial derivatives of `g` in local coordinates vanish at `p`. -/
def Critical (f : X ⟶ S) (p : X.pt A) (g : X.Raw) : Prop :=
  ∀ v : f.Tangent p, v.raw g = 0

/-- Nondegenerate critical point (relative to `f`). Intended for
field-valued points in the smooth locus of `f`; then the second condition
means the Hessian has trivial kernel. -/
@[mk_iff] structure Morse (f : X ⟶ S) (p : X.pt A) (g : X.Raw) : Prop where
  critical : f.Critical p g
  eq_zero (v : f.Tangent p) : f.Critical v.dualPt g → v = 0

variable {f : X ⟶ S} {p : X.pt A} {g g' : X.Raw}

lemma critical_congr (f : X ⟶ S) (e : g p.support = g' p.support) :
    f.Critical p g ↔ f.Critical p g' :=
  forall_congr' fun v ↦ by rw [v.raw_congr e]

lemma Critical.congr (h : f.Critical p g) (e : g p.support = g' p.support) :
    f.Critical p g' :=
  (f.critical_congr e).mp h

lemma Critical.add (h : f.Critical p g) (h' : f.Critical p g') :
    f.Critical p (g + g') :=
  fun v ↦ by rw [Tangent.raw_add, h v, h' v, zero_add]

lemma Critical.neg (h : f.Critical p g) : f.Critical p (-g) :=
  fun v ↦ by rw [Tangent.raw_neg, h v, neg_zero]

@[simp] lemma critical_neg : f.Critical p (-g) ↔ f.Critical p g :=
  ⟨fun h ↦ by simpa using h.neg, .neg⟩

@[simp] lemma critical_add_base (r : S.Raw) :
    f.Critical p (g + f.rawMap r) ↔ f.Critical p g := by
  simp [Critical]

lemma Morse.congr (h : f.Morse p g) (e : g p.support = g' p.support) :
    f.Morse p g' :=
  ⟨h.critical.congr e, fun v hv ↦ h.eq_zero v (hv.congr (by rw [v.support_dualPt, e]))⟩

lemma morse_congr (f : X ⟶ S) (e : g p.support = g' p.support) :
    f.Morse p g ↔ f.Morse p g' :=
  ⟨fun h ↦ h.congr e, fun h ↦ h.congr e.symm⟩

lemma Morse.neg (h : f.Morse p g) : f.Morse p (-g) :=
  ⟨h.critical.neg, fun v hv ↦ h.eq_zero v (critical_neg.mp hv)⟩

@[simp] lemma morse_neg : f.Morse p (-g) ↔ f.Morse p g :=
  ⟨fun h ↦ by simpa using h.neg, .neg⟩

@[simp] lemma morse_add_base (r : S.Raw) :
    f.Morse p (g + f.rawMap r) ↔ f.Morse p g := by
  simp [morse_iff]

section map

variable {Y T : Scheme.{u}} {f' : Y ⟶ T} {p' : Y.pt A}

lemma Critical.map (h : f.Critical p g)
    (a : Y ⟶ X) (b : T ⟶ S) (sq : a ≫ f = f' ≫ b) (hp : a.pt p' = p) :
    f'.Critical p' (a.rawMap g) :=
  fun v ↦ by rw [← dPt_raw a b sq hp]; exact h _

lemma critical_map_iff (a : Y ⟶ X) (b : T ⟶ S) (sq : a ≫ f = f' ≫ b) (hp : a.pt p' = p)
    (hs : Function.Surjective (a.dPt b sq hp)) :
    f'.Critical p' (a.rawMap g) ↔ f.Critical p g := by
  refine ⟨fun h v ↦ ?_, fun h ↦ h.map a b sq hp⟩
  obtain ⟨v, rfl⟩ := hs v
  rw [dPt_raw]
  exact h v

lemma Morse.of_map (a : Y ⟶ X) (b : T ⟶ S) (sq : a ≫ f = f' ≫ b) (hp : a.pt p' = p)
    (hs : Function.Surjective (a.dPt b sq hp))
    (h : f'.Morse p' (a.rawMap g)) : f.Morse p g := by
  refine ⟨(critical_map_iff a b sq hp hs).mp h.critical, fun v hv ↦ ?_⟩
  obtain ⟨v, rfl⟩ := hs v
  rw [h.eq_zero v (hv.map a b sq (dPt_dualPt ..).symm), map_zero]

lemma morse_map_iff (a : Y ⟶ X) (b : T ⟶ S) (sq : a ≫ f = f' ≫ b) (hp : a.pt p' = p)
    (hs : Function.Bijective (a.dPt b sq hp))
    (hs' : ∀ v : f'.Tangent p',
      Function.Surjective (a.dPt b sq (Eq.refl (a.pt v.dualPt)))) :
    f'.Morse p' (a.rawMap g) ↔ f.Morse p g := by
  refine ⟨Morse.of_map a b sq hp hs.2, fun h ↦
    ⟨h.critical.map a b sq hp, fun v hv ↦ hs.1 ?_⟩⟩
  rw [map_zero]
  apply h.eq_zero
  rw [dPt_dualPt]
  exact (critical_map_iff a b sq rfl (hs' v)).mp hv

variable {a : Y ⟶ X} {b : T ⟶ S}

lemma critical_baseChange_iff (sq : IsPullback a f' f b) (hp : a.pt p' = p) :
    f'.Critical p' (a.rawMap g) ↔ f.Critical p g :=
  critical_map_iff _ _ sq.w hp (bijective_dPt_of_isPullback sq hp).2

lemma morse_baseChange_iff (sq : IsPullback a f' f b) (hp : a.pt p' = p) :
    f'.Morse p' (a.rawMap g) ↔ f.Morse p g :=
  morse_map_iff _ _ sq.w hp (bijective_dPt_of_isPullback sq hp)
    (fun _ ↦ (bijective_dPt_of_isPullback sq rfl).2)

variable {q : Y ⟶ S}

lemma EtaleAt.critical_map_iff (ha : a.EtaleAt p'.support)
    (e : a ≫ f = q) (hp : a.pt p' = p) :
    q.Critical p' (a.rawMap g) ↔ f.Critical p g :=
  Hom.critical_map_iff _ (𝟙 S) (by rw [e, Category.comp_id]) hp
    (ha.bijective_relD e hp).2

lemma EtaleAt.morse_map_iff (ha : a.EtaleAt p'.support)
    (e : a ≫ f = q) (hp : a.pt p' = p) :
    q.Morse p' (a.rawMap g) ↔ f.Morse p g :=
  Hom.morse_map_iff _ (𝟙 S) (by rw [e, Category.comp_id]) hp (ha.bijective_relD e hp)
    (fun v ↦ (EtaleAt.bijective_relD e rfl (by rwa [v.support_dualPt])).2)

end map

lemma Critical.critIdeal_le (h : f.Critical p g) :
    (f.mapOs p.support).critIdeal (g p.support) ≤ RingHom.ker p.evalOs :=
  RingHom.critIdeal_le_ker h

lemma Critical.eval_derivRaw (h : f.Critical p g) (z : ι → X.Raw) (i : ι) :
    p.eval (f.derivRaw z i g) = 0 := h (f.coordDir z p i)

namespace Chart

variable [Finite ι] (z : ι → X.Raw)

lemma critIdeal_eq {x : X} (c : f.Chart x (fun i ↦ z i x)) (g : X.Raw) :
    (f.mapOs x).critIdeal (g x) =
      Ideal.span (Set.range fun i ↦ f.derivRaw z i g x) :=
  c.formal.critIdeal_eq _

variable (c : f.Chart p.support (fun i ↦ z i p.support))

include c

lemma critical_iff :
    f.Critical p g ↔ ∀ i, p.eval (f.derivRaw z i g) = 0 := by
  let := Fintype.ofFinite ι
  exact ⟨fun h ↦ h.eval_derivRaw z, fun h v ↦ by rw [c.raw_eq_sum z]; simp [h]⟩

lemma critical_dualPt_iff (v : f.Tangent p) :
    f.Critical v.dualPt g ↔ f.Critical p g ∧ ∀ i, v.raw (f.derivRaw z i g) = 0 := by
  rw [c.critical_iff z, Chart.critical_iff z (by rwa [v.support_dualPt]),
    ← forall_and]
  refine forall_congr' fun i ↦ ?_
  rw [v.eval_dualPt]
  exact TrivSqZeroExt.ext_iff

lemma morse_iff : f.Morse p g ↔ f.Critical p g ∧
    ∀ v : f.Tangent p, (∀ i, v.raw (f.derivRaw z i g) = 0) → v = 0 := by
  rw [Hom.morse_iff]
  apply and_congr_right
  intro h
  simp only [c.critical_dualPt_iff z, h, true_and]

end Chart

lemma critical_of_mem_sq (f : X ⟶ S)
    (h : g p.support ∈ RingHom.ker p.evalOs ^ 2) :
    f.Critical p g :=
  fun v ↦ RingHom.Tangent.apply_eq_zero_of_mem_sq v h

lemma critical_congr_sq (f : X ⟶ S)
    (h : g p.support - g' p.support ∈ RingHom.ker p.evalOs ^ 2) :
    f.Critical p g ↔ f.Critical p g' := by
  have u : f.Critical p (g - g') := f.critical_of_mem_sq h
  exact ⟨fun hg ↦ by simpa using u.neg.add hg, fun hg ↦ by simpa using u.add hg⟩

lemma Chart.morse_congr_cube [Finite ι] (z : ι → X.Raw)
    (c : f.Chart p.support (fun i ↦ z i p.support))
    (h : g p.support - g' p.support ∈ RingHom.ker p.evalOs ^ 3) :
    f.Morse p g ↔ f.Morse p g' := by
  rw [c.morse_iff z, c.morse_iff z]
  refine and_congr (f.critical_congr_sq (Ideal.pow_le_pow_right (by decide : 2 ≤ 3) h))
    (forall_congr' fun v ↦ imp_congr (forall_congr' fun i ↦ ?_) Iff.rfl)
  have e : v.raw (f.derivRaw z i (g - g')) = 0 :=
    f.critical_of_mem_sq (RingHom.Tangent.apply_mem_pow _ h) v
  rw [map_sub, Tangent.raw_sub, sub_eq_zero] at e
  rw [e]

lemma Chart.derivRaw_sum_sq [Fintype ι] (z : ι → X.Raw)
    {x : X} (c : f.Chart x (fun i ↦ z i x)) (i : ι) :
    f.derivRaw z i (∑ j, z j ^ 2) x = z i x + z i x := by
  classical
  simp [sq, derivRaw_mul, c.derivRaw_coord z, Finset.sum_add_distrib]

lemma Chart.morse_sum_sq [Fintype ι] (z : ι → X.Raw)
    (c : f.Chart p.support (fun i ↦ z i p.support))
    (hz : ∀ i, p.eval (z i) = 0) (h2 : IsUnit (2 : A)) :
    f.Morse p (∑ i, z i ^ 2) := by
  rw [c.morse_iff z, c.critical_iff z]
  constructor
  · intro i
    rw [p.eval_congr (t := z i + z i) (c.derivRaw_sum_sq z i), map_add, hz, zero_add]
  · intro v hv
    refine c.formal.unramCoord.ext_tangent fun i ↦ ?_
    change v.raw (z i) = 0
    apply h2.mul_right_inj.mp
    rw [mul_zero, two_mul, ← Tangent.raw_add, ← v.raw_congr (c.derivRaw_sum_sq z i)]
    exact hv i

end AlgebraicGeometry.Scheme.Hom
