module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Unif
public import OAI.NumberTheory.Transcendence.Geo.An.SFT
public import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
public import OAI.NumberTheory.Transcendence.Geo.An.ChowSpec
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Basic
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced

/-!
# Group structure on the cubic

The chord formula (here used for subtraction) gives a generic law.
Uniformization of the family shows that this law extends continuously and
so algebraically, and gives its identification analytically. We use a smooth
quasi-projective parameter base.

## Extension
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology PeriodPair
open OAI.NumberTheory.Transcendence.Analytic

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Cubic

variable {S : Scheme.{0}}
variable {k : Type} [Field k]

lemma rel_ext {X Y : SFT S} (π : S ⟶ Sp k) [Smooth π] [Smooth X.π] (ι : k →+* ℂ)
    {f g : X ⟶ Y}
    (h : ∀ (b : S.pt ℂ) (x : X.pt b), f.pt x = g.pt x) : f = g :=
  have := Smooth.isReduced (X.π ≫ π)
  SFT.Hom.ext (Scheme.Hom.ext_geom Y.π (by rw [f.over,g.over])
    (X.π ≫ π) (Sp.pt ι) fun x => congrArg Subtype.val (h _ ⟨x.val,rfl⟩))

lemma extend_rel [ExtendContinuous] {X Y : SFT S} (π : S ⟶ Sp k)
    [Smooth π] [IsSFT π] [IsQuasiProjective π] [Smooth X.π] [IsQuasiProjective Y.π]
    (ι : k →+* ℂ)
    (g : X.X.pt ℂ → Y.X.pt ℂ)
    (gp : ∀ x, Y.π.pt (g x) = X.π.pt x)
    (gc : ∀ s, Continuous (fun x : (X.π ≫ π).An s => g x.val))
    {U : Scheme.{0}} (j : U ⟶ X.X) [IsOpenImmersion j] (hd : DenseRange j)
    (v : U ⟶ Y.X) (hv : v ≫ Y.π = j ≫ X.π)
    (he : ∀ x : U.pt ℂ, v.pt x = g (j.pt x)) :
    ∃ f : X ⟶ Y, ∀ x : X.X.pt ℂ, f.hom.pt x = g x := by
  have := Smooth.isReduced (X.π ≫ π)
  have step (σ : k →+* ℂ) :
      ∃ f : X ⟶ Y, j ≫ f.hom = v ∧
        ∀ x : (X.π ≫ π).An (Sp.pt σ), f.hom.pt x.val = g x.val := by
    let G (x : (X.π ≫ π).An (Sp.pt σ)) : (Y.π ≫ π).An (Sp.pt σ) :=
      ⟨g x.val, by rw [Scheme.pt.pt_comp,gp,← Scheme.pt.pt_comp,x.property]⟩
    obtain ⟨f,hf,eq,jf⟩ := ExtendContinuous.exists_morphism σ G ((gc _).subtype_mk _)
      j hd v (by rw [← Category.assoc, hv, Category.assoc])
        (fun x => Subtype.ext (he x.val))
    have eq' (x : (X.π ≫ π).An (Sp.pt σ)) : f.pt x.val = g x.val :=
      congrArg Subtype.val (congrFun eq x)
    have w : f ≫ Y.π = X.π :=
      Scheme.Hom.ext_geom π (by rw [Category.assoc, hf])
        (X.π ≫ π) (Sp.pt σ) (fun x => by rw [Scheme.pt.pt_comp,eq' x,gp])
    exact ⟨⟨f,w⟩,jf,eq'⟩
  obtain ⟨f,jf,_⟩ := step ι
  refine ⟨f,fun x => ?_⟩
  obtain ⟨f',jf',hf'⟩ := step ((X.π ≫ π).pt x).toRingHom
  have : IsDominant j := ⟨hd⟩
  have e : f.hom = f'.hom :=
    ext_of_isDominant_of_isSeparated Y.π (by rw [f.over,f'.over]) j (jf.trans jf'.symm)
  rw [e]
  exact hf' ⟨x,(Sp.pt_toRingHom _).symm⟩

open AlgebraicGeometry.AffineSpace in
lemma reg_ext (π : S ⟶ Sp k) [Smooth π] (s : (Sp k).pt ℂ)
    {r r' : S.Raw} (hr : S.RegOn Set.univ r) (hr' : S.RegOn Set.univ r')
    (he : ∀ x : π.An s, x.val.eval r = x.val.eval r') : r = r' := by
  have := Smooth.isReduced π
  have h : homOfRaw π (fun _ : Unit => r) (fun _ => hr) =
      homOfRaw π (fun _ => r') (fun _ => hr') := by
    have hf := homOfRaw_over π (fun _ : Unit => r) (fun _ => hr)
    have hf' := homOfRaw_over π (fun _ : Unit => r') (fun _ => hr')
    refine Scheme.Hom.ext_geom _ (hf.trans hf'.symm) π s (fun x =>
      pt_ext_raw (by rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp,hf,hf']) fun i => ?_)
    rw [Scheme.pt.eval_pt,Scheme.pt.eval_pt,rawMap_homOfRaw,rawMap_homOfRaw]
    exact he x
  exact (rawMap_homOfRaw _ _ _ ()).symm.trans
    ((congrArg (fun f => f.rawMap (raw _ ())) h).trans (rawMap_homOfRaw ..))

variable {X : Scheme.{0}}

lemma reg_pow {U : Set X} {r : X.Raw} (h : X.RegOn U r) (n : ℕ) :
    X.RegOn U (r^n) := (X.regOnSubring U).pow_mem h n

lemma reg_div {r s : X.Raw} (hr : X.RegOn Set.univ r) (hs : X.RegOn Set.univ s)
    (hu : ∀ x, IsUnit (s x)) :
    ∃ t : X.Raw, X.RegOn Set.univ t ∧
      ∀ a : X.pt ℂ, a.eval t = a.eval r / a.eval s := by
  obtain ⟨u,rfl⟩ := Pi.isUnit_iff.mpr hu
  refine ⟨_,hr.mul hs.units_inv,fun a => ?_⟩
  rw [eq_div_iff (u.isUnit.map a.eval).ne_zero, ← map_mul,mul_assoc,Units.inv_mul,mul_one]

variable (C : Cubic S)

lemma interp (π : X ⟶ Sp k) [Smooth π] (s : (Sp k).pt ℂ)
    (b : X ⟶ S) (g : X.pt ℂ → C.space.X.pt ℂ) (gp : ∀ a, C.space.π.pt (g a) = b.pt a)
    {r t : X.Raw} (hr : X.RegOn Set.univ r) (ht : X.RegOn Set.univ t)
    (he : ∀ a, (g a).support ∈ C.aff ∧ (g a).eval C.x = a.eval r ∧ (g a).eval C.y = a.eval t) :
    ∃ f : X ⟶ C.space.X, f ≫ C.space.π = b ∧ ∀ a, f.pt a = g a := by
  have h : t ^ 2 = 4 * r ^ 3 - b.rawMap C.p * r - b.rawMap C.q := by
    have hp : X.RegOn Set.univ (b.rawMap C.p) := C.rp.map b
    have hq : X.RegOn Set.univ (b.rawMap C.q) := C.rq.map b
    have h4 : X.RegOn Set.univ 4 := ofNat_mem (X.regOnSubring _) _
    refine reg_ext π s (reg_pow ht _) (((h4.mul (reg_pow hr _)).sub (hp.mul hr)).sub hq) fun a => ?_
    obtain ⟨ha,hx,hy⟩ := he a.val
    simpa only [hx,hy,gp,Scheme.pt.eval_pt,map_mul,map_sub,map_pow,map_ofNat]
      using C.cubic_eval ha
  obtain ⟨f,hf,hv⟩ := C.exists_hom_aff b r t hr ht h
  refine ⟨f,hf,fun a =>
    C.unique_point (by rw [← Scheme.pt.pt_comp,hf,gp]) ?_ (C.aff_local_iff.mpr (he a))⟩
  rw [← Scheme.pt.pt_comp]
  convert hv.rep a using 1
  funext i; fin_cases i <;> simp

/-! ### Subtraction -/

abbrev pairs := C.space.prod C.space
abbrev A := (SFT.fst C.space C.space)
abbrev B := (SFT.snd C.space C.space)

local instance smProd (Y Z : SFT S) [Smooth Y.π] [Smooth Z.π] : Smooth (Y.prod Z).π :=
  inferInstanceAs (Smooth (Limits.pullback.fst Y.π Z.π ≫ Y.π))

def log (x : C.space.X.pt ℂ) : ℂ := (C.surj_e x rfl).choose

lemma e_log (x : C.space.X.pt ℂ) :
    C.e (C.space.π.pt x) (C.log x) = x := (C.surj_e x rfl).choose_spec

def diff (x : C.pairs.X.pt ℂ) : C.space.X.pt ℂ :=
  C.e (C.pairs.π.pt x) (C.log (C.A.hom.pt x) - C.log (C.B.hom.pt x))

lemma π_diff (x : C.pairs.X.pt ℂ) : C.space.π.pt (C.diff x) = C.pairs.π.pt x :=
  C.π_e _ _

lemma diff_eq {x : C.pairs.X.pt ℂ} {a b : ℂ}
    (ha : C.e (C.pairs.π.pt x) a = C.A.hom.pt x) (hb : C.e (C.pairs.π.pt x) b = C.B.hom.pt x) :
    C.e (C.pairs.π.pt x) (a-b) = C.diff x := by
  have h (f : C.pairs ⟶ C.space) :
      f.hom.pt x = C.e (C.pairs.π.pt x) (C.log (f.hom.pt x)) :=
    by rw [← f.pt_over,e_log]
  rw [diff,e_eq, sub_sub_sub_comm]
  exact sub_mem (C.e_eq.mp (ha.trans (h _))) (C.e_eq.mp (hb.trans (h _)))

lemma continuous_diff [IsLocallyNoetherian S]
    (π : S ⟶ Sp k) [Smooth π] (s) :
    Continuous (fun x : (C.pairs.π ≫ π).An s => C.diff x.val) := by
  rw [continuous_iff_continuousAt]
  intro x
  have step (f : C.pairs ⟶ C.space) :
      ∃ l, HolAt l x ∧ ∀ᶠ t in 𝓝 x, C.e (C.pairs.π.pt t.val) (l t) = f.hom.pt t.val := by
    have w := f.over_assoc π
    obtain ⟨l,hl,he⟩ := C.local_log π (f.hom.an w x)
    refine ⟨_,hl.comp (f.hom.regAt_an w x),?_⟩
    filter_upwards [(f.hom.continuous_an w).continuousAt.eventually he] with t ht
    rw [← f.pt_over]
    exact ht
  obtain ⟨a,ha,ea⟩ := step C.A
  obtain ⟨b,hb,eb⟩ := step C.B
  have h : HolAt (fun t : (C.pairs.π ≫ π).An s => C.pairs.π.pt t.val) x :=
    (C.pairs.π.regAt_pt x.val).comp regAt_subtype_val
  refine ((C.hol_e h (ha.sub hb)).congr ?_).continuousAt
  filter_upwards [ea,eb] with t h₁ h₂
  exact C.diff_eq h₁ h₂

/-- Secant locus of pairs in the affine part, with distinct x. -/
def locus : C.pairs.X.Opens where
  carrier := {x | C.A.hom x ∈ C.aff ∧ C.B.hom x ∈ C.aff ∧
    IsUnit ((C.A.hom.rawMap C.x - C.B.hom.rawMap C.x) x)}
  is_open' := isOpen_iff_mem_nhds.mpr (by
    rintro x ⟨ha,hb,h⟩
    have hu := ((C.reg_x.map C.A.hom _ ha).sub
      (C.reg_x.map C.B.hom _ hb)).eventually_isUnit h
    exact ((C.aff.isOpen.preimage C.A.hom.continuous).eventually_mem ha).and
      (((C.aff.isOpen.preimage C.B.hom.continuous).eventually_mem hb).and hu))

lemma mem_locus (x : C.pairs.X.pt ℂ) :
    x.support ∈ C.locus ↔
      (C.A.hom.pt x).support ∈ C.aff ∧ (C.B.hom.pt x).support ∈ C.aff ∧
      (C.A.hom.pt x).eval C.x ≠ (C.B.hom.pt x).eval C.x := by
  rw [Scheme.pt.support_pt, Scheme.pt.support_pt, Scheme.pt.eval_pt, Scheme.pt.eval_pt,
    ← sub_ne_zero, ← map_sub, isUnit_iff_ne_zero.symm, Scheme.pt.eval_def, isUnit_map_iff]
  rfl

def epi (b : S.pt ℂ) (z : ℂ) : C.space.pt b := ⟨C.e b z, C.π_e ..⟩

lemma epi_surj (b) : Function.Surjective (C.epi b) :=
  fun x => let ⟨_,he⟩ := C.surj_e x.val x.property; ⟨_,Subtype.ext he⟩

lemma continuous_epi (b) : Continuous (C.epi b) :=
  (continuous_iff_continuousAt.mpr fun z => (C.e_hol b z).continuousAt).subtype_mk _

lemma dense_locus (π : S ⟶ Sp k) [Smooth π] (s : (Sp k).pt ℂ) :
    DenseRange C.locus.ι := by
  rw [DenseRange,Scheme.Opens.range_ι,dense_iff_inter_open]
  intro U hU hn
  obtain ⟨x,hx⟩ := (C.pairs.π ≫ π).exists_geom_of_locallyClosed s hn hU.isLocallyClosed
  let b := C.pairs.π.pt x.val
  let y : C.pairs.pt b := ⟨x.val,rfl⟩
  let F z w := SFT.pairPt (C.epi b z) (C.epi b w)
  obtain ⟨z,hz⟩ := C.epi_surj b (C.A.pt y)
  obtain ⟨w,hw⟩ := C.epi_surj b (C.B.pt y)
  have h : (F z w).val.support ∈ U := by
    dsimp only [F]
    rw [hz, hw, SFT.pairPt_fst_snd]
    exact hx
  have step {v : ℂ} {g : ℂ → C.pairs.pt b} (hc : Continuous g)
      (h : (g v).val.support ∈ U) :
      ∀ᶠ t in 𝓝[≠] v, (g t).val.support ∈ U :=
    ((Scheme.pt.continuous_support.comp (continuous_subtype_val.comp hc)).continuousAt.eventually
      (hU.eventually_mem h)).filter_mono nhdsWithin_le_nhds
  obtain ⟨w,h,hw⟩ := ((step (g := F z)
    (SFT.continuous_pairPt continuous_const (C.continuous_epi b)) h).and
      (punct_off (C.pair b) _)).exists
  obtain ⟨z,h,hz,hd⟩ := ((step (g := (F · w))
    (SFT.continuous_pairPt (C.continuous_epi b) continuous_const) h).and
      ((punct_off (C.pair b) _).and (punct_X hw _))).exists
  refine ⟨_,h,(C.mem_locus _).mpr ?_⟩
  dsimp only [F,A,B]
  rw [← SFT.pt_val,← SFT.pt_val,SFT.fst_pairPt,SFT.snd_pairPt]
  dsimp only [epi]
  exact ⟨C.aff_e.mpr hz,C.aff_e.mpr hw,by rwa [C.x_e hz,C.x_e hw]⟩

lemma secant {x : C.pairs.X.pt ℂ} (h : x.support ∈ C.locus)
    {m : ℂ} (hm : m = ((C.A.hom.pt x).eval C.y + (C.B.hom.pt x).eval C.y) /
      ((C.A.hom.pt x).eval C.x - (C.B.hom.pt x).eval C.x)) :
    (C.diff x).support ∈ C.aff ∧
    (C.diff x).eval C.x = m ^ 2 / 4 - (C.A.hom.pt x).eval C.x - (C.B.hom.pt x).eval C.x ∧
    (C.diff x).eval C.y =
      m * ((C.A.hom.pt x).eval C.x - (C.diff x).eval C.x) - (C.A.hom.pt x).eval C.y := by
  obtain ⟨a,ha⟩ := C.surj_e _ (C.A.pt_over x)
  obtain ⟨b,hb⟩ := C.surj_e _ (C.B.pt_over x)
  rw [C.mem_locus,← ha,← hb,C.aff_e,C.aff_e] at h
  obtain ⟨h1,h2,h⟩ := h
  rw [C.x_e h1,C.x_e h2] at h
  have hs : a-b ∉ _ := fun g => h (X_eq g)
  rw [sub_eq_add_neg] at hs
  rw [← ha,← hb,C.y_e h1,C.y_e h2,C.x_e h1,C.x_e h2] at hm
  rw [← C.diff_eq ha hb,← ha,← hb,C.x_e h1,C.x_e h2,C.y_e h1,sub_eq_add_neg a b,
    C.x_e hs,C.y_e hs]

  obtain ⟨t,ht⟩ := exists_chord h1 (by simpa using h2) hs
  rw [weierstrassP_neg,derivWeierstrassP_neg] at ht
  have he := ht.slope
  rw [sub_neg_eq_add] at he
  rw [he,mul_div_cancel_right₀ _ (sub_ne_zero.mpr h)] at hm
  exact ⟨C.aff_e.mpr hs,hm.symm ▸ ht.X,hm.symm ▸ ht.Y⟩

lemma secant_raw [IsLocallyNoetherian S]
    (π : S ⟶ Sp k) [Smooth π] (s : (Sp k).pt ℂ) :
    ∃ f : C.locus.toScheme ⟶ C.space.X,
      f ≫ C.space.π = C.locus.ι ≫ C.pairs.π ∧
      ∀ x, f.pt x = C.diff (C.locus.ι.pt x) := by
  let U := C.locus.toScheme
  let j := C.locus.ι
  have hu (x : U) : j x ∈ C.locus := x.property
  let x₁ := j.rawMap (C.A.hom.rawMap C.x)
  let x₂ := j.rawMap (C.B.hom.rawMap C.x)
  let y₁ := j.rawMap (C.A.hom.rawMap C.y)
  let y₂ := j.rawMap (C.B.hom.rawMap C.y)
  have hx₁ : U.RegOn Set.univ x₁ := fun z _ => ((C.reg_x.map _).map j) z (hu z).1
  have hy₁ : U.RegOn Set.univ y₁ := fun z _ => ((C.reg_y.map _).map j) z (hu z).1
  have hx₂ : U.RegOn Set.univ x₂ := fun z _ => ((C.reg_x.map _).map j) z (hu z).2.1
  have hy₂ : U.RegOn Set.univ y₂ := fun z _ => ((C.reg_y.map _).map j) z (hu z).2.1
  obtain ⟨m,hm,em⟩ := reg_div (hy₁.add hy₂) (hx₁.sub hx₂) (by
    intro z
    dsimp only [x₁,x₂]
    rw [← map_sub,Scheme.Hom.rawMap_apply]
    exact (hu z).2.2.map _)
  have h4 : U.RegOn Set.univ 4 := ofNat_mem (U.regOnSubring _) _
  obtain ⟨t,ht,et⟩ := reg_div (reg_pow hm 2) h4
    (fun z => C.four_eval ((j ≫ C.pairs.π).pt (U.ptOs z)))
  have hx := (ht.sub hx₁).sub hx₂
  refine C.interp (j ≫ C.pairs.π ≫ π) s (j ≫ C.pairs.π) (fun a => C.diff (j.pt a))
    (fun a => by rw [π_diff,Scheme.pt.pt_comp]) hx ((hm.mul (hx₁.sub hx)).sub hy₁) fun a => ?_
  have h := C.secant (x := j.pt a) (by rw [Scheme.pt.support_pt]; exact hu _)
    (m := a.eval m) (by simp only [em a,map_sub,map_add,x₁,x₂,y₁,y₂,Scheme.pt.eval_pt])
  obtain ⟨ha,e1,e2⟩ := h
  simp only [ha,e1,e2,map_sub,map_mul,et,map_pow,map_ofNat,x₁,x₂,y₁,Scheme.pt.eval_pt,and_self]

/-- An algebraic difference law with the analytic description, with an
extensionality criterion sufficient for transferring group axioms. -/
structure Law where
  sub : C.pairs ⟶ C.space
  sub_pt (b : S.pt ℂ) (z w : ℂ) :
    sub.pt (SFT.pairPt (C.epi b z) (C.epi b w)) = C.epi b (z-w)
  ext_triple {f g : C.pairs.prod C.space ⟶ C.space}
    (h : ∀ (b : S.pt ℂ) (x : (C.pairs.prod C.space).pt b), f.pt x = g.pt x) : f = g

lemma hasLaw [ExtendContinuous]
    (π : S ⟶ Sp k) [Smooth π] [IsSFT π] [IsQuasiProjective π] (ι : k →+* ℂ) :
    Nonempty C.Law := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨f,hf,he⟩ := C.secant_raw π (Sp.pt ι)
  have := IsProjective.isQuasiProjective C.space.π
  obtain ⟨g,hg⟩ := extend_rel π ι C.diff C.π_diff (C.continuous_diff π)
    C.locus.ι (C.dense_locus π (Sp.pt ι)) f hf he
  refine ⟨g,fun b z w => ?_,rel_ext π ι⟩
  let x := SFT.pairPt (C.epi b z) (C.epi b w)
  have eq : C.pairs.π.pt x.val = b := x.property
  refine Subtype.ext ((hg x.val).trans ?_)
  change _ = C.e b (z-w)
  symm
  convert C.diff_eq (x := x.val) (a := z) (b := w) ?_ ?_ using 1
  · rw [eq]
  · rw [eq,← SFT.pt_val,SFT.fst_pairPt]
    rfl
  · rw [eq,← SFT.pt_val,SFT.snd_pairPt]
    rfl

/-! ### Algebraic group -/

def origin {R : Type} [CommRing R] (s : S.pt R) : C.space.pt s :=
  ⟨C.inf.pt s,C.π_inf s⟩

lemma epi_zero (b : S.pt ℂ) : C.epi b 0 = C.origin b :=
  Subtype.ext (C.e_zero _)

namespace Law

variable {C} (d : C.Law) {R R' : Type} [CommRing R] [CommRing R'] {s : S.pt R}

def delta (x y : C.space.pt s) : C.space.pt s := d.sub.pt (SFT.pairPt x y)

lemma delta_map (x y : C.space.pt s) (f : R →+* R') :
    d.delta (x.map f) (y.map f) = (d.delta x y).map f := by
  rw [delta,delta,← SFT.map_pairPt,SFT.Hom.pt_map]

def neg (x : C.space.pt s) := d.delta (C.origin s) x
def add (x y : C.space.pt s) := d.delta x (d.neg y)

structure Term (d : C.Law) where
  pt {R : Type} [CommRing R] {s : S.pt R} : C.space.pt s → C.space.pt s → C.space.pt s → C.space.pt s
  map {R R' : Type} [CommRing R] [CommRing R'] {s : S.pt R} (x y z : C.space.pt s) (f : R →+* R') :
    pt (x.map f) (y.map f) (z.map f) = (pt x y z).map f
  eval : ℂ → ℂ → ℂ → ℂ
  eval_pt (b : S.pt ℂ) (x y z) :
    pt (C.epi b x) (C.epi b y) (C.epi b z) = C.epi b (eval x y z)

def x : Term d := ⟨fun x _ _ => x,fun _ _ _ _ => rfl,fun x _ _ => x,fun _ _ _ _ => rfl⟩
def y : Term d := ⟨fun _ y _ => y,fun _ _ _ _ => rfl,fun _ y _ => y,fun _ _ _ _ => rfl⟩
def z : Term d := ⟨fun _ _ z => z,fun _ _ _ _ => rfl,fun _ _ z => z,fun _ _ _ _ => rfl⟩

instance : Zero (Term d) where
  zero := ⟨fun _ _ _ => C.origin _,fun _ _ _ _ => Subtype.ext (Scheme.pt.pt_map ..),
    fun _ _ _ => 0,fun b _ _ _ => (C.epi_zero b).symm⟩

instance : Sub (Term d) where
  sub u v :=
    ⟨fun x y z => d.delta (u.pt x y z) (v.pt x y z),
     fun x y z f => by rw [u.map,v.map,d.delta_map],
     fun x y z => u.eval x y z - v.eval x y z,
     fun b x y z => by rw [u.eval_pt,v.eval_pt,delta,d.sub_pt]⟩

instance : Neg (Term d) := ⟨(0 - ·)⟩
instance : Add (Term d) := ⟨fun u v => u - -v⟩

lemma term_alg (u : Term d) :
    ∃ f : C.pairs.prod C.space ⟶ C.space, ∀ {R : Type} [CommRing R]
      {s : S.pt R} (x y z : C.space.pt s),
      f.pt (SFT.pairPt (SFT.pairPt x y) z) = u.pt x y z := by
  obtain ⟨f,hf⟩ := SFT.exists_hom_of_pt (X := C.pairs.prod C.space)
    (fun v => u.pt ((SFT.fst _ _).pt ((SFT.fst _ _).pt v))
      ((SFT.snd _ _).pt ((SFT.fst _ _).pt v)) ((SFT.snd _ _).pt v))
    (by intros; simp only [SFT.Hom.pt_map,u.map])
  exact ⟨f,fun _ _ _ => by simp only [hf,SFT.fst_pairPt,SFT.snd_pairPt]⟩

lemma transfer (u v : Term d) (he : ∀ x y z, u.eval x y z = v.eval x y z)
    (x y z : C.space.pt s) : u.pt x y z = v.pt x y z := by
  obtain ⟨f,hf⟩ := d.term_alg u
  obtain ⟨g,hg⟩ := d.term_alg v
  have h : f = g := by
    apply d.ext_triple
    intro b t
    rw [← SFT.pairPt_fst_snd t,← SFT.pairPt_fst_snd ((SFT.fst _ _).pt t),hf,hg]
    suffices ∀ r s t : C.space.pt b, u.pt r s t = v.pt r s t from this _ _ _
    intro r s t
    obtain ⟨_,rfl⟩ := C.epi_surj b r
    obtain ⟨_,rfl⟩ := C.epi_surj b s
    obtain ⟨_,rfl⟩ := C.epi_surj b t
    rw [u.eval_pt,v.eval_pt,he]
  rw [← hf,h, hg]

@[implicit_reducible] def grp (s : S.pt R) : AddCommGroup (C.space.pt s) where
  zero := C.origin s
  add := d.add
  neg := d.neg
  zero_add a := d.transfer (0+d.x) d.x (fun x _ _ => show 0 - (0 - x) = x by ring) a a a
  add_zero a := d.transfer (d.x+0) d.x (fun x _ _ => show x - (0 - 0) = x by ring) a a a
  neg_add_cancel a := d.transfer (-d.x+d.x) 0 (fun x _ _ => sub_self (0 - x)) a a a
  add_comm a b := d.transfer (d.x+d.y) (d.y+d.x)
    (fun x y _ => show x - (0 - y) = y - (0 - x) by ring) a b b
  add_assoc a b c := d.transfer (d.x+d.y+d.z) (d.x+(d.y+d.z))
    (fun x y z => show x-(0-y)-(0-z)=x-(0-(y-(0-z))) by ring) a b c
  nsmul := @nsmulRec _ ⟨C.origin s⟩ ⟨d.add⟩
  zsmul := @zsmulRec _ ⟨C.origin s⟩ ⟨d.add⟩ ⟨d.neg⟩ (@nsmulRec _ ⟨C.origin s⟩ ⟨d.add⟩)

/-- The cubic as a commutative algebraic group. -/
@[implicit_reducible] def group : AGp S where
  alg := C.space
  grp := d.grp
  naturality := by
    intro R R' _ _ s s' f h x y
    subst s'
    exact ((d.x+d.y).map x y x f).symm

lemma zero_val : (0 : d.group.pt s).val = C.inf.pt s := rfl

/-- Analytic covering, algebraic addition. -/
def unif (b : S.pt ℂ) : ℂ →+ d.group.pt b where
  toFun := C.epi b
  map_zero' := C.epi_zero b
  map_add' z w := by
    change C.epi b (z+w) = d.add _ _
    rw [add,neg,delta,delta,← epi_zero,sub_pt,sub_pt]
    simp

lemma unif_val (b : S.pt ℂ) (z) : (d.unif b z).val = C.e b z := rfl

lemma unif_surj (b : S.pt ℂ) : Function.Surjective (d.unif b) := C.epi_surj b

lemma unif_ker {b : S.pt ℂ} {z} : d.unif b z = 0 ↔ z ∈ (C.pair b).lattice := by
  rw [← map_zero (d.unif b)]
  exact ((Subtype.ext_iff (a1 := C.epi b z) (a2 := C.epi b 0)).trans C.e_eq).trans (by simp)

end Law

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Cubic
