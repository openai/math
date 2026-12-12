module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.FormalArc
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Arc
public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.OneVariable


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights

open VolumeComparison Puiseux MarkedSystems PuiseuxBounds HahnSeries
open LaurentSeries Puiseux

variable {K : Type} [CommRing K]

/-- Set horizontal coordinate to zero: read as Laurent in the vertical coordinate. -/
def vein : Puiseux Bool K →+ K⸨X⸩ where
  toFun f := {
    coeff n := f.coeff (fuse 0 n)
    isPWO_support' := by
      obtain ⟨m, hm⟩ := bddBelow f
      have : BddBelow (Function.support (fun n => f.coeff (fuse 0 n))) :=
        ⟨m false, fun _ h => hm h false⟩
      exact Set.IsWF.isPWO this.wellFoundedOn_lt
  }
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma coeff_vein (f : Puiseux Bool K) (n) : (vein f).coeff n = f.coeff (fuse 0 n) := rfl

lemma fuse_zero : fuse (0 : ℤ) 0 = 0 := by ext ⟨⟩ <;> rfl

lemma fuse_inj : Function.Injective (@fuse ℤ 0) :=
  fun _ _ h => congrFun h false

lemma vein_laurent (f : K⸨X⸩) : vein (laurent false f) = f := by
  ext n
  rw [coeff_vein, show fuse 0 n = Pi.single false n by ext ⟨⟩ <;> simp, coeff_laurent]

@[simp] lemma vein_one : vein (1 : Puiseux Bool K) = 1 := by simpa using vein_laurent (1 : K⸨X⸩)

lemma vein_mul {f g : Puiseux Bool K}
    (hf : ∀ i ∈ f.support, 0 ≤ i true)
    (hg : ∀ i ∈ g.support, 0 ≤ i true) :
    vein (f * g) = vein f * vein g := by
  ext n
  rw [coeff_vein, coeff_mul, coeff_mul]
  symm
  refine Finset.sum_bij (fun p _ => (fuse 0 p.1, fuse 0 p.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨a, b⟩ h
    obtain ⟨ha, hb, eq⟩ := Finset.mem_antidiagonal.mp h
    refine Finset.mem_antidiagonal.mpr ⟨ha, hb, ?_⟩
    ext ⟨⟩
    · exact eq
    · exact zero_add (0 : ℤ)
  · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ eq
    exact Prod.ext (fuse_inj (Prod.mk.inj eq).1) (fuse_inj (Prod.mk.inj eq).2)
  · rintro ⟨a, b⟩ h
    obtain ⟨ha, hb, eq⟩ := Finset.mem_antidiagonal.mp h
    obtain ⟨a0, b0⟩ := (add_eq_zero_iff_of_nonneg (hf _ ha) (hg _ hb)).mp (congrFun eq true)
    have ae : fuse 0 (a false) = a := by ext ⟨⟩; rfl; exact a0.symm
    have be : fuse 0 (b false) = b := by ext ⟨⟩; rfl; exact b0.symm
    refine ⟨(a false, b false), Finset.mem_antidiagonal.mpr
      ⟨?_, ?_, congrFun eq false⟩, Prod.ext ae be⟩
    · exact show fuse 0 (a false) ∈ f.support by rwa [ae]
    · exact show fuse 0 (b false) ∈ g.support by rwa [be]

lemma vein_sum {f : Puiseux Bool K} {σ : K →+* ℂ} {z : ℂ} (h : Absolute σ (fuse 0 z) f) :
    HasSumAt (mapHom σ (vein f)) z (eval σ (fuse 0 z) f) := by
  have van (i) (hi : i ∉ Set.range (fuse 0)) : term σ (fuse 0 z) f i = 0 := by
    have h0 : i true ≠ 0 := fun he => hi ⟨i false, by ext ⟨⟩; rfl; exact he.symm⟩
    simp [term, mon, zero_zpow _ h0]
  have hs := (fuse_inj.hasSum_iff van).mpr h.summable.of_norm.hasSum
  simpa [HasSumAt, Function.comp_def, term, mon, eval] using hs

open scoped PowerSeries

lemma curve_eq (p : Polynomial K) (e : ℕ+) :
    curve e p = laurent false (expand e (p : K⟦X⟧)) := by
  have X : curve e (Polynomial.X : Polynomial K) =
      laurent false (expand e ((Polynomial.X : Polynomial K) : K⟦X⟧)) := by
    rw [curve_X, Polynomial.coe_X, PowerSeries.coe_X, expand_single, laurent_single, mul_one]
    have : Pi.single false (e : ℤ) = peg e := by ext ⟨⟩ <;> simp [peg]
    rw [this, w]
  induction p using Polynomial.induction_on with
  | C => rw [curve_C, Polynomial.coe_C, PowerSeries.coe_C, expand_C, laurent_C]
  | add p q ih jh => simp [ih, jh]
  | monomial n c ih =>
      rw [pow_succ, ← mul_assoc, map_mul, ih, X]
      simp only [Polynomial.coe_mul, map_mul]

variable {A : Type} [CommRing A] {G : Type} [Group G] {m : Option (Sheet A)}
  {C : PuncturedLineData A} {c : A} {b : A →+* qbar} {F : Torsor C.B G} {u : Polynomial qbar} {e : ℕ+}

lemma vein_gx (x : A) : vein (gx m b x) = HahnSeries.C (b x) := by
  ext n : 2
  rw [coeff_vein, C_apply, coeff_single]
  split_ifs with h
  · rw [h, fuse_zero, (gx_start x).1]
  · by_contra hn
    exact h ((gx_start (m := m) (b := b) x).2 (fuse 0 n) hn)

/-- Arc in absolute cage coordinates (center c; often zero). -/
def vo (c : A) (b : A →+* qbar) (u : Polynomial qbar) := Polynomial.C (b c) + u

@[simp] lemma vo_zero : vo 0 b u = u := by simp [vo]

namespace Reed

variable (r : Reed m C c b F u e)

def Upper : Prop :=
  ∀ f : F, ∀ i ∈ (r.π f).support, 0 ≤ i true

/-- Identification of a complex sector frame via this formal branch (intended
for an upper reed). -/
def Pins (σ : qbar →+* ℂ) (z : ℂ) (x : F →+* ℂ) : Prop :=
  ∀ f : F, HasSumAt (mapHom σ (vein (r.π f))) (q (z/e.val)) (x f)

variable {r} {σ : qbar →+* ℂ} {z : ℂ} {x : F →+* ℂ}

lemma Safe.upper (h : r.Safe σ 0 z) : r.Upper :=
  fun f i hi => (h f).regular i hi true rfl

lemma Safe.pins (h : r.Safe σ 0 (q (z/e.val))) : r.Pins σ z h.hear :=
  fun f => vein_sum (h f)

namespace Upper

def pick (h : r.Upper) : F →+* (↥qbar)⸨X⸩ where
  toFun f := vein (r.π f)
  map_add' := by simp
  map_zero' := by simp
  map_one' := by simp
  map_mul' f g := by rw [map_mul, vein_mul (h f) (h g)]

variable (σ)

def sprinkle (h : r.Upper) := (mapHom σ).comp h.pick

lemma coeff_sprinkle (h : r.Upper) (f : F) (n : ℤ) :
    (h.sprinkle σ f).coeff n = σ ((r.π f).coeff (fuse 0 n)) := rfl

lemma sprinkle_base (h : r.Upper) (a : A) :
    h.sprinkle σ (algebraMap C.B F (algebraMap A C.B a)) = HahnSeries.C (σ (b a)) := by
  change mapHom _ (vein (r.π _)) = _
  rw [r.base, vein_gx, mapHom_C]

lemma sprinkle_w (h : r.Upper) :
    h.sprinkle σ (algebraMap C.B F C.w) =
      expand e ((vo c b u).map σ : ℂ⟦X⟧) := by
  have : PowerSeries.map σ u = ↑(u.map σ) := by ext; simp
  change mapHom _ (vein (r.π _)) = _
  rw [r.line, map_add, vein_gx, curve_eq, vein_laurent, map_add, mapHom_C,
    mapHom_expand, mapHom_coe, this, vo, Polynomial.map_add, Polynomial.map_C,
    Polynomial.coe_add, Polynomial.coe_C, map_add, map_add, PowerSeries.coe_C, expand_C]

lemma arc_ok (h : r.Upper) : C.ArcOK (σ.comp b) ((vo c b u).map σ) := by
  intro i hi he
  have := (((C.w_clear i hi).map (algebraMap C.B F)).map (h.sprinkle σ)).ne_zero
  apply this
  rw [map_sub, map_sub, h.sprinkle_base, h.sprinkle_w, he, Polynomial.coe_C,
    PowerSeries.coe_C, expand_C]
  exact sub_self _

lemma branch (h : r.Upper) (z : ℂ) :
    Branch (C.arc (σ.comp b) ((vo c b u).map σ) z) e (h.sprinkle σ) := by
  let s := C.arc (σ.comp b) ((vo c b u).map σ) z
  have H : (h.sprinkle σ).comp (algebraMap C.B F) =
      (expand e).toRingHom.comp s.float := by
    unfold s
    apply C.hom_ext
    · intro a
      rw [RingHom.comp_apply, RingHom.comp_apply, h.sprinkle_base, PuncturedLineData.arc_base,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, expand_C, RingHom.comp_apply]
    · rw [RingHom.comp_apply, RingHom.comp_apply, h.sprinkle_w,
        PuncturedLineData.arc_w _ _ _ _ (h.arc_ok σ)]
      rfl
  exact DFunLike.congr_fun H

end Upper

lemma Pins.follows (hx : r.Pins σ z x)
    {τ : qbar →+* ℂ} {z' : ℂ} {y : F →+* ℂ} (hy : r.Pins τ z' y)
    {α : ℂ →+* ℂ} (hα : α.comp σ = τ)
    (h : r.Upper) :
    Follows (C.arc (σ.comp b) ((vo c b u).map σ) z)
      (C.arc (τ.comp b) ((vo c b u).map τ) z') α x y := by
  subst τ
  exact ⟨e, h.sprinkle σ, h.branch σ z, hx, hy⟩

end Reed

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights
