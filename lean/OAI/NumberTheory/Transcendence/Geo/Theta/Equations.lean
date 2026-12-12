module

public import OAI.NumberTheory.Transcendence.Geo.Theta.Chow
public import OAI.NumberTheory.Transcendence.Geo.Theta.Samples
public import OAI.NumberTheory.Transcendence.Geo.An.CutOut
import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine
import OAI.NumberTheory.Transcendence.Geo.Proj.Polynomial

/-!
# Algebraic preparation of a relative theta variety

Given regular functions giving required theta values at torsion, over a
smooth affine base, we construct the projective variety and candidate
morphisms. All is prepared up to shrinking the base.

* `Kit` : grid and required samples
* `Input` : analytic deformation and algebraic functions
* `Prepared` : variety smooth with correct dimension after shrinking,
  matches theta analytically, also supplying candidate morphisms
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry PSpace CategoryTheory Limits OAI.NumberTheory.Transcendence.Analytic Filter Topology

namespace AlgebraicGeometry

open OAI.NumberTheory.Transcendence

variable {S X : Scheme.{0}} {ι : Type}

/-- Given sections on a proper family having no common zero on the central
fiber, we can shrink and get projective morphisms with specified values. -/
private lemma shrink_map
    (π : X ⟶ S) [IsProper π] (s : S.pt ℂ)
    {L : X.Line} {w : ι → X.Raw}
    (hr : ∀ i, L.Reg (w i))
    (hn : ∀ x : π.fiberPt s, x.val.eval ∘ w ≠ 0) :
    ∃ U ∈ 𝓝 s.support, ∀ {T} (a : T ⟶ X), Set.range (a ≫ π) ⊆ U →
      ∃ j : T ⟶ PSpace ι, ∀ (y : T.pt ℂ) (v : ι → ℂ) (c : ℂ),
        (a.pt y).eval ∘ w = c • v → Rep (j.pt y) v := by
  let P z := ∃ i, z ∈ X.unitOpen (w i)
  have h := π.eventually_of_geom s (P := P) (by
    intro x
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (hn x)
    have : IsUnit (x.val.eval (w i)) := hi.isUnit
    rw [Scheme.pt.eval_def, isUnit_map_iff, ← (hr i).mem_unitOpen] at this
    exact ((X.unitOpen (w i)).isOpen.eventually_mem this).mono fun _ hz => ⟨_,hz⟩)
  refine ⟨_, h, fun {T} a ha => ?_⟩
  have hg : (a.lineMap L).Generates (fun i => a.rawMap (w i)) := by
    refine ⟨fun i => (hr i).pull _, fun z => ?_⟩
    obtain ⟨i,hi⟩ := ha (Set.mem_range_self z) (a z) rfl
    refine ⟨i, ?_⟩
    rw [← ((hr i).pull a).mem_unitOpen, ← (hr i).preimage_unitOpen]
    exact hi
  refine ⟨hg.hom, fun y v c he => ?_⟩
  have hv : Rep (hg.hom.pt y) (c • v) := by
    rw [← he]
    simpa only [Function.comp_def, Scheme.pt.eval_pt] using hg.hasCoords.rep y
  obtain ⟨u,rfl⟩ := hv.unimod.isUnit_factor (w := v) c fun _ => rfl
  simpa [← Units.smul_def] using hv.unit_smul u⁻¹

end AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Theta.Power

open Exponential.Siegel
open scoped Matrix.Norms.Elementwise

variable {g : ℕ} {P : Power g} {τ : Mat g}
variable {k R : Type} [Field k] [CommRing R] {π : Sp R ⟶ Sp k} {q : (Sp k).pt ℂ}

def third : Option (Idx g) → Rational g
  | none => 0
  | some i => Pi.single i 3⁻¹

/-- Analytic data good for cutting out and interpolation. -/
structure Kit (P : Power g) where
  t : Mat g
  D : ℕ
  S : Finset (Rational g)
  ge : 2 ≤ D
  grid : P.Grid t D S
  cuts : CP.Cuts grid.good.proj D
  tangent : CP.CutsTangent grid.good.proj D

lemma Good.kit [SmoothChow] (h : P.Good τ) : ∃ K : P.Kit, K.t = τ := by
  obtain ⟨D,hD,hc,ht,he⟩ := ((eventually_ge_atTop 2).and h.chow).exists
  obtain ⟨S,hS⟩ := h.exists_grid he
  exact ⟨⟨τ,D,S,hD,hS,hc,ht⟩,rfl⟩

/-- Values needed include those for zero/level and for interpolation. -/
def Kit.need (K : P.Kit) : Finset (Rational g) :=
  K.S ∪ K.S.image₂ (· - ·) K.S ∪ K.S.image₂ (· + ·) K.S ∪ Finset.univ.image third

structure Matches (K : P.Kit) (v : Rational g → P.K → R)
    (s : (Sp R).pt ℂ) (t : Mat g) : Prop where
  good : P.Good t
  detects : P.Detects t K.D K.S
  eval (x) : x ∈ K.need → s.toRingHom ∘ v x = P.G t x

lemma Matches.grid_eval {K : P.Kit} {v : Rational g → P.K → R}
    {s : (Sp R).pt ℂ} {t} (h : Matches K v s t) (x : K.S) :
    s.toRingHom ∘ v x = P.G t x :=
  h.eval x (by simp [Kit.need])

/-- Input for relative algebraization. -/
structure Input (P : Power g) (π : Sp R ⟶ Sp k) (q : (Sp k).pt ℂ) where
  K : P.Kit
  v : Rational g → P.K → R
  o : π.An q
  τ : π.An q → Mat g
  eq : τ o = K.t
  hol : HolAt (fun s i j => τ s i j) o
  match_nhds : ∀ᶠ s in 𝓝 o, Matches K v s.val (τ s)

lemma Kit.matches_eventually (K : P.Kit) {v : Rational g → P.K → R}
    {o : π.An q} {f : π.An q → Mat g} (ht : Tendsto f (𝓝 o) (𝓝 K.t))
    (h : ∀ᶠ s in 𝓝 o, P.Good (f s) ∧
      ∀ x ∈ K.need, s.val.toRingHom ∘ v x = P.G (f s) x) :
    ∀ᶠ s in 𝓝 o, Matches K v s.val (f s) := by
  filter_upwards [h, ht.eventually (K.grid.detects.eventually K.grid.good)]
    with s hs he using ⟨hs.1,he hs.1,hs.2⟩

namespace Input

variable (I : Input P π q)

abbrev Fits := Matches I.K I.v

lemma fits : I.Fits I.o.val I.K.t := I.eq ▸ I.match_nhds.self_of_nhds

lemma continuousAt : ContinuousAt I.τ I.o :=
  I.hol.continuousAt

private lemma holFam (z) : HolAt (fun x : π.An q × Vec g => P.F (I.τ x.1) x.2) (I.o,z) := by
  let f (p : (Fin g → Fin g → ℂ) × Vec g) := P.F (Matrix.of p.1) p.2
  have ha : HolAt f ((fun i j => I.τ I.o i j),z) := by
    apply holAt_iff.mpr
    exact I.match_nhds.self_of_nhds.good.analytic_uncurry z
  exact ha.comp (x := (I.o,z)) ((I.hol.comp (f := Prod.fst) (x := (I.o,z)) regAt_fst).prodMk regAt_snd)

/-- The variety and candidate morphisms. `U` is the locus we can restrict to. -/
structure Prepared (Z : Embedded (Sp R) P.K) (U : Set (Sp R)) : Prop where
  central : Set.range I.K.grid.good.proj = Z.image I.o.val
  mem {s t} (h : I.Fits s t) : ∀ z, h.good.proj z ∈ Z.image s
  smooth (x) : Z.π x ∈ U → Z.π.SmoothAt x ∧ Z.π.rdim x = g
  level {T : Scheme.{0}} (a : T ⟶ Sp R) (ha : Set.range a ⊆ U) (i : Option (Idx g)) :
    ∃ j : T ⟶ PSpace P.K, ∀ (x : T.pt ℂ) (t) (h : I.Fits (a.pt x) t),
      j.pt x = h.good.proj (tors t (third i))
  pair {T : Scheme.{0}} (a : T ⟶ Sp R) (ha : Set.range a ⊆ U)
      (b c : T ⟶ Z.X) (hb : b ≫ Z.π = a) (hc : c ≫ Z.π = a) :
    ∃ j : T ⟶ PSpace P.Output, ∀ (x : T.pt ℂ) (t) (h : I.Fits (a.pt x) t) z w,
      Z.j.pt (b.pt x) = h.good.proj z → Z.j.pt (c.pt x) = h.good.proj w →
      Rep (j.pt x) (P.Fadd t I.K.D z w)

/-! ## Cutting out, smoothness -/

open MvPolynomial

private lemma free : FreeSamples I.K.D
    (fun x : I.K.S => I.o.val.toRingHom ∘ I.v x) :=
  I.K.grid.freeSamples _ _ I.fits.grid_eval

private lemma equations :
    ∃ Z : Embedded (Sp R) P.K, Z.Captures I.o.val I.K.grid.good.proj I.K.D ∧
      ∀ {s t} (h : I.Fits s t) z, h.good.proj z ∈ Z.image s := by
  let J := {p : MvPolynomial P.K R // p.IsHomogeneous I.K.D ∧ ∀ x : I.K.S, p.eval (I.v x) = 0}
  obtain ⟨Z,hZ⟩ := Embedded.exists_equations (fun i : J => i.val) (fun i => ⟨_,i.property.1⟩)
  have hm {s t} (h : I.Fits s t) (z) : h.good.proj z ∈ Z.image s := by
    refine (hZ s (h.good.rep z)).mpr fun i => ?_
    rw [← eval_map]
    refine h.detects.eval_zero h.good (i.property.1.map _) (fun x hx => ?_) z
    rw [← h.grid_eval ⟨x,hx⟩, ← map_eval, i.property.2, map_zero]
  refine ⟨Z,hZ.captures (hm I.fits) (fun p hd hv => ?_), hm⟩
  have hp (x : I.K.S) : p.eval (I.o.val.toRingHom ∘ I.v x) = 0 := by
    let h := I.K.grid.good
    rw [I.fits.grid_eval x, eval_G h.siegel hd, hv _ _ (h.rep _), mul_zero]
  refine Submodule.span_mono ?_ (I.free.mem_span hd hp)
  rintro _ ⟨p,hd,hv,rfl⟩
  exact ⟨⟨p,hd,hv⟩,rfl⟩

private lemma smooth [ParamSmooth] [Smooth π] {Z : Embedded (Sp R) P.K}
    (hc : Z.Captures I.o.val I.K.grid.good.proj I.K.D)
    (hm : ∀ {s t} (h : I.Fits s t) z, h.good.proj z ∈ Z.image s) :
    ∀ᶠ s in 𝓝 I.o.val.support, ∀ x, Z.π x = s → Z.π.SmoothAt x ∧ Z.π.rdim x = g := by
  classical
  let h0 := I.K.grid.good
  let c : π.An q × Vec g → CP P.K :=
    fun x => if h : I.Fits x.1.val (I.τ x.1) then h.good.proj x.2 else h0.proj 0
  have he (x : π.An q × Vec g) (h : I.Fits x.1.val (I.τ x.1)) : c x = h.good.proj x.2 := dite_eq_left h
  have hh (z : Vec g) : ∀ᶠ x in 𝓝 (I.o,z), I.Fits x.1.val (I.τ x.1) :=
    by
      have e := (continuous_fst.continuousAt (x := (I.o,z))).eventually I.match_nhds
      exact e
  refine hc.family ?_ I.K.cuts I.K.tangent h0.immersion (π.smoothAt _)
    c (fun z => ?_) (fun z => CP.regAt_of_rep (I.holFam z) ?_) (fun z => ?_)
  · simpa [Vec] using pureDim_model (Vec g)
  · apply Rep.unique _ (h0.rep z)
    have hz := (hh z).self_of_nhds
    rw [he _ hz]
    nth_rw 1 [← I.eq]
    exact hz.good.rep z
  · filter_upwards [hh z] with x h
    rw [he x h]
    exact h.good.rep _
  · filter_upwards [hh z] with x h
    rw [he x h]
    exact hm h _

/-! ## Candidate morphisms -/

private lemma level (i : Option (Idx g)) :
    ∃ U ∈ 𝓝 I.o.val.support, ∀ {T : Scheme.{0}} (a : T ⟶ Sp R), Set.range a ⊆ U →
      ∃ j : T ⟶ PSpace P.K, ∀ (x : T.pt ℂ) (t) (h : I.Fits (a.pt x) t),
        j.pt x = h.good.proj (tors t (third i)) := by
  let w b := Sp.raw (I.v (third i) b)
  have he {s t} (h : I.Fits s t) :
      s.eval ∘ w = P.gauge t (third i) • P.F t (tors t (third i)) := by
    rw [← P.G_eq h.good.siegel, ← h.eval _ (by simp [Kit.need])]
    exact funext fun _ => Sp.eval_raw ..
  obtain ⟨U,hU,hm⟩ := shrink_map (𝟙 (Sp R)) I.o.val (w := w)
    (fun _ _ => (Sp.regAt_raw _ _).line) (by
      rintro ⟨x,hx⟩
      rw [Scheme.pt.pt_id] at hx
      change x.eval ∘ w ≠ 0
      rw [hx, he I.fits]
      exact smul_ne_zero (P.gauge_ne _ _) (I.fits.good.F_ne _))
  refine ⟨U,hU,fun a ha => ?_⟩
  obtain ⟨j,hj⟩ := hm a (by simpa)
  exact ⟨j, fun x _ h => (hj x _ _ (he h)).unique (h.good.rep _)⟩

/-- The interpolation coefficients for addition. -/
private def coeffs (x y : I.K.S) : P.Output → R :=
  tuple I.K.D (I.v (x.val - y.val)) (I.v (x.val + y.val)) (I.v x) (I.v y)

private lemma eval_coeffs {s t} (h : I.Fits s t) (x y : I.K.S) (i) :
    s.toRingHom (I.coeffs x y i) = P.Gadd t I.K.D x y i := by
  have hs : x.val - y.val ∈ I.K.need := by
    simp only [Kit.need, Finset.mem_union]
    exact .inl (.inl (.inr (Finset.mem_image₂.mpr ⟨_,x.property,_,y.property,rfl⟩)))
  have ha : x.val + y.val ∈ I.K.need := by
    simp only [Kit.need, Finset.mem_union]
    exact .inl (.inr (Finset.mem_image₂.mpr ⟨_,x.property,_,y.property,rfl⟩))
  rw [Gadd, ← h.eval _ hs, ← h.eval _ ha, ← h.grid_eval x, ← h.grid_eval y]
  simp [coeffs, tuple]

/-- Interpolation realized as sections of a line bundle. -/
private lemma pair_sections {T : Scheme.{0}} (a : T ⟶ Sp R) (b c : T ⟶ PSpace P.K) :
    ∃ (L : T.Line) (u : P.Output → T.Raw),
      (∀ i, L.Reg (u i)) ∧
      ∀ (r : T.pt ℂ) (t) (h : I.Fits (a.pt r) t) (z w),
        b.pt r = h.good.proj z → c.pt r = h.good.proj w →
        ∃ d : ℂ, r.eval ∘ u = d • P.Fadd t I.K.D z w ∧ (a.pt r = I.o.val → d ≠ 0) := by
  obtain ⟨d,p,hd,hp,he⟩ := I.free.interpolate
  let ℓ (j : T ⟶ PSpace P.K) (x) :=
    a.polyRaw (fun i => j.rawMap (PSpace.X i)) (p x)
  have hr (j : T ⟶ PSpace P.K) x : ((j.lineMap (O1 P.K)) ^ I.K.D).Reg (ℓ j x) :=
    a.reg_polyRaw (hp x) (generates_pull_X j).reg
  let u i := ∑ x, ∑ y, a.spCoord (I.coeffs x y i) * (ℓ b x * ℓ c y)
  refine ⟨_, u, fun i => LineBundle.reg_sum fun x _ => LineBundle.reg_sum fun y _ =>
    ((hr b x).mul (hr c y)).left_mul' (fun _ => a.regAt_spCoord ..), ?_⟩
  intro r t h z w hz hw
  let φ := (a.pt r).toRingHom
  let v x z := ((p x).map φ).eval (P.F t z)
  have hL : P.Lagrange t I.K.D I.K.S (φ d) v :=
    h.detects.lagrange h.good _ _ h.grid_eval _ _ hp he
  have aux (j : T ⟶ PSpace P.K) (z) (hj : j.pt r = h.good.proj z) :
      ∃ e : ℂ, e ≠ 0 ∧ ∀ x, r.eval (ℓ j x) = e * v x z := by
    have hrep := (hasCoords_pull_X j).rep r
    rw [hj] at hrep
    obtain ⟨e,he⟩ := (h.good.rep z).exists_unit_smul hrep
    refine ⟨e.val ^ I.K.D, pow_ne_zero _ e.ne_zero, fun x => ?_⟩
    unfold ℓ
    rw [Scheme.pt.eval_polyRaw, ← he]
    exact (eval_map φ _ _).symm.trans (eval_scale ((hp x).map φ) e.val _)
  obtain ⟨e,hne,hb⟩ := aux b z hz
  obtain ⟨f,hnf,hc⟩ := aux c w hw
  refine ⟨(e * f) * φ d ^ 2, ?_, fun hr => mul_ne_zero (mul_ne_zero hne hnf)
    (pow_ne_zero _ (by simpa [φ, hr]))⟩
  ext i : 1
  simp only [Function.comp_apply, u, map_sum, map_mul, Scheme.Hom.eval_spCoord, I.eval_coeffs h, hb,
    hc, Pi.smul_apply, smul_eq_mul]
  rw [mul_assoc (e*f), ← hL.add I.K.ge]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ac_rfl

/-- Algebraic preparation. -/
theorem prepared [ParamSmooth] [Smooth π] :
    ∃ Z, ∃ U ∈ 𝓝 I.o.val.support, I.Prepared Z U := by
  obtain ⟨Z,hcap,hm⟩ := I.equations
  have hcen := hcap.range I.K.cuts
  let p := pullback.fst Z.π Z.π
  let p' := pullback.snd Z.π Z.π
  let f := p ≫ Z.π
  obtain ⟨L,u,hr,hv⟩ := I.pair_sections f (p ≫ Z.j) (p' ≫ Z.j)
  obtain ⟨U,hU,hpair⟩ := shrink_map f I.o.val hr (by
    rintro ⟨r,hf⟩
    have h : I.Fits (f.pt r) I.K.t := hf.symm ▸ I.fits
    have aux (j) (e : j ≫ Z.π = f) : (j ≫ Z.j).pt r ∈ Set.range h.good.proj := by
      rw [hcen, Scheme.pt.pt_comp]
      exact Z.mem_image_iff.mpr ⟨_, by rw [← Scheme.pt.pt_comp,e,hf], rfl⟩
    obtain ⟨z,hz⟩ := aux p rfl
    obtain ⟨w,hw⟩ := aux p' pullback.condition.symm
    obtain ⟨d,hd,hne⟩ := hv r _ h z w hz.symm hw.symm
    change r.eval ∘ u ≠ 0
    rw [hd]
    have hn := h.good.F_ne
    exact smul_ne_zero (hne hf) (tuple_ne _ (hn _) (hn _) (hn _) (hn _)))
  choose V hV hlev using I.level
  refine ⟨Z, _, inter_mem (I.smooth hcap hm) (inter_mem hU (iInter_mem.mpr hV)),
    hcen, hm, fun x hx => hx.1 x rfl, ?_, ?_⟩
  · exact fun a ha i => hlev i a (fun _ hx => Set.mem_iInter.mp (ha hx).2.2 i)
  · intro T a ha b c hb hc
    let e := pullback.lift b c (hb.trans hc.symm)
    have he : e ≫ f = a := (pullback.lift_fst_assoc ..).trans hb
    obtain ⟨j,hj⟩ := hpair e (by rw [he]; exact fun _ hx => (ha hx).2.1)
    refine ⟨j,fun x t h z w hz hw => ?_⟩
    have ht : I.Fits (f.pt (e.pt x)) t := by rwa [← Scheme.pt.pt_comp, he]
    obtain ⟨d,hd,-⟩ := hv (e.pt x) t ht z w
      (by rw [← Scheme.pt.pt_comp, pullback.lift_fst_assoc, Scheme.pt.pt_comp]; exact hz)
      (by rw [← Scheme.pt.pt_comp, pullback.lift_snd_assoc, Scheme.pt.pt_comp]; exact hw)
    exact hj x _ d hd

end Input
end OAI.NumberTheory.Transcendence.Theta.Power
