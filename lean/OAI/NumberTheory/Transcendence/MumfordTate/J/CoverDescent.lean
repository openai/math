module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.CoverIncidence
public import OAI.NumberTheory.Transcendence.Groups.Group.Faithful
import OAI.NumberTheory.Transcendence.Groups.Group.Descent
import OAI.NumberTheory.Transcendence.Groups.Group.Equations
import OAI.NumberTheory.Transcendence.Groups.RSys.Joint
import OAI.NumberTheory.Transcendence.MumfordTate.J.OrbitSpec
import OAI.NumberTheory.Transcendence.Groups.Affine.Descent

/-!
# Maximal cover over the rationals

Descend the geometric universal cover. Universality supplies the unique
field-conjugation isomorphisms. It doesn't have to supply continuity:
the dominant lifted word after finite base change identifies enough
coordinates to give the actual descent.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Groups Set Matrix

variable {n : Type} [DecidableEq n] [Fintype n] {G : Model n} {μ : Cochar n qbar}

namespace GeoCover

variable {A : GeoCover G μ}

lemma Universal.sigma_lift (ha : A.Universal) (hg : G.IsGroup ℂ) (σ : GalC) :
    ∃ f : A.X →* A.X, SigmaRegular σ f ∧
      ∀ x, twist σ (A.q x).val = (A.q (f x)).val := by
  obtain ⟨m, H, hc, hi, e, re, se⟩ := exists_twist_group A.connected σ.symm
  have : Affine H := hc.affine
  have hm (τ : GalC) := hg.definedOver τ (.rat τ)
  let r : G.group ℂ ≃* G.group ℂ :=
    { toFun x := ⟨twist σ.symm x.val, hm _ x.prop⟩
      invFun x := ⟨twist σ x.val, hm _ x.prop⟩
      map_mul' _ _ := Subtype.ext (twist_mul ..)
      left_inv _ := Subtype.ext (twist_twist_symm ..)
      right_inv _ := Subtype.ext (twist_symm_twist ..) }
  have sr : SigmaRegular σ.symm r := sigmaRegular_twistOn σ.symm (hm _)
  let q := r.toMonoidHom.comp (A.q.comp e.symm.toMonoidHom)
  have sq : Function.Surjective q := r.surjective.comp (A.surj.comp e.symm.surjective)
  have fq : (q.ker : Set H).Finite :=
    A.finite.of_injOn (f := e.symm)
      (fun _ hx => r.injective (Eq.trans hx (map_one r).symm)) e.symm.injective.injOn
  have lift (τ) : ∃ g : ℂˣ →* H, Regular g ∧ ∀ t, (q (g t)).val = μ.gal τ t := by
    let s := (Fixes.rat σ).algEquiv
    obtain ⟨g, rg, eg⟩ := A.lift (galRes s * τ)
    refine ⟨e.toMonoidHom.comp (g.comp (twistMulEquiv σ).toMonoidHom),
      re.comp_symm (rg.comp_sigma (sigmaRegular_twist σ)), fun t => ?_⟩
    change twist σ.symm (A.q (e.symm (e (g (twist s.toRingEquiv t))))).val = _
    rw [MulEquiv.symm_apply_apply, eg, ← Cochar.twist_gal]
    exact twist_symm_twist σ _
  let B : GeoCover G μ :=
    ⟨H, hi.univ_subgroup, q, sr.comp_symm (A.regular.comp_sigma se), sq, fq, lift⟩
  obtain ⟨f, rf, ef⟩ := ha B
  refine ⟨e.symm.toMonoidHom.comp f, se.comp_reg rf, fun x => ?_⟩
  rw [← ef]
  exact twist_twist_symm _ _

lemma Universal.action (ha : A.Universal) (hg : G.IsGroup ℂ) :
    ∃ _ : HasSigma A.X, TwistMul A.X ∧
      (∀ σ, SigmaRegular σ (twist σ : A.X → A.X)) ∧
      EquivariantOver ℚ (fun x => (A.q x).val) := by
  choose r sr er using ha.sigma_lift hg
  have refl (g : A.X →* A.X) (sg : Regular g) (h : ∀ x, (A.q (g x)).val = (A.q x).val) :
      ∀ x, g x = x :=
    congrFun (eq_of_same_lift A.q A.finite A.connected sg regular_id
      (fun x => Subtype.ext (h x)) 1 (map_one g))
  have inv (σ : GalC) : Function.LeftInverse (r σ.symm) (r σ) :=
    refl ((r σ.symm).comp _) ((sr σ.symm).comp_symm (sr σ))
      (fun x => by simpa only [MonoidHom.comp_apply, ← er] using twist_symm_twist σ _)
  let : HasSigma A.X :=
    { twist := fun σ => r σ
      twist_refl := refl _ (sr _).regular (fun x => by rw [← er, twist_refl])
      twist_trans σ τ x := by
        apply (inv (σ.trans τ).symm).injective
        rw [inv (σ.trans τ)]
        refine (refl ((r _).comp ((r τ).comp (r σ)))
          ((sr (σ.trans τ).symm).comp_symm ((sr τ).comp (sr σ))) ?_ x).symm
        intro y
        simp only [MonoidHom.comp_apply, ← er, ← twist_trans σ τ, twist_symm_twist] }
  exact ⟨_, ⟨fun σ => map_mul (r σ)⟩, sr, fun σ _ => er σ⟩

end GeoCover

lemma finite_orbit_of_alg
    {X : Type} [Preaffine X] [HasSigma X] [Affine X] [RationalFrame X]
    {a : X} (ha : IsRationalPoint qbar a) :
    (range fun σ : GalC => twist σ a).Finite := by
  have hd := definedOver_singleton_iff.mpr ha
  have hs : (zConjugates ℚ ({a} : Set X)).Finite :=
    zClosed_singleton.finite_zConjugates ℚ qbar hd
  apply hs.of_injOn _ singleton_injective.injOn
  rintro _ ⟨σ, rfl⟩
  exact ⟨σ, .rat _, image_singleton⟩

lemma algWord_equivariant {N} (v : Fin N → Cochar n qbar) :
    ∃ a : Fin N → GL n ℂ, (range fun σ : GalC => twist σ a).Finite ∧
      ∀ σ : GalC, twist σ a = a → ∀ x,
        twist σ (algWord v x) = algWord v (twist σ x) := by
  let a (i) := ((v i).base ℂ).2
  refine ⟨a, finite_orbit_of_alg (isRationalPoint_pi_iff.mpr fun i =>
    isRationalPoint_gl_iff_range.mpr ⟨(v i).2, rfl⟩), fun σ h x => ?_⟩
  refine (map_seqProd (twistMulEquiv σ).toMonoidHom _).trans (congrArg seqProd (funext fun i => ?_))
  have e : ((v i).base ℂ).map σ.toRingHom = (v i).base ℂ := Prod.ext rfl (congrFun h i)
  exact ((Cochar.twist_hom ((v i).base ℂ) σ _).trans (by rw [e]; rfl))

namespace GeoCover

variable {A : GeoCover G μ} {D : Type} [Preaffine D]

lemma LiftsAll.pointed {v : D → GL n ℂ} (hv : LiftsAll G μ v) {o : D} (ho : v o = 1)
    (A : GeoCover G μ) :
    ∃ l : D → A.X, Regular l ∧ l o = 1 ∧ ∀ x, (A.q (l x)).val = v x := by
  obtain ⟨l, hl, e⟩ := hv A
  exact ⟨(fun x => (l o)⁻¹ * l x), regular_const.mul hl,
    inv_mul_cancel _, fun x => by simp [e, ho]⟩

omit [Preaffine D] in
lemma dense_lift {l : D → A.X}
    (h : range (fun x => (A.q (l x)).val) = G.group ℂ) :
    zClosure (range l) = univ := by
  refine zClosure_range_lift (f := fun x => A.q (l x)) ?_ A.connected _ A.finite (fun _ => rfl)
  rintro ⟨g, hg⟩
  obtain ⟨x, e⟩ := h.symm.subset hg
  exact ⟨x, Subtype.ext e⟩

lemma Universal.descent (ha : A.Universal) (hg : Generating G μ) :
    ∃ _ : HasSigma A.X, TwistMul A.X ∧ RationalFrame A.X ∧
      EquivariantOver ℚ (fun x => (A.q x).val) := by
  obtain ⟨_, mul, hσ, he⟩ := ha.action hg.isGroup
  refine ⟨_, mul, ?_, he⟩
  obtain ⟨N, r, hs, _⟩ := hg.exists_algWord []
  let v := algWord (fun i => (r i).cochar μ)
  have hv : LiftsAll G μ v :=
    LiftsAll.seqProd (v := fun i => (r i).hom μ) fun _ => liftsAll_label _
  obtain ⟨l, hl, one, e⟩ := hv.pointed (algWord_one _) A
  have hd : zClosure (range l) = univ := by
    apply dense_lift
    rw [funext e, hg.isGroup.coe]; exact hs
  obtain ⟨a, hf, ea⟩ := algWord_equivariant (fun i => (r i).cochar μ)
  refine hl.rationalFrame_of_dominant_finite hd hσ a hf (fun σ h x => ?_)
  have eq : (fun y => twist σ (l (twist σ.symm y))) = l := by
    refine eq_of_same_lift _ A.finite
      (zIrreducible_power _ zIrreducible_univ_units).zConnected
      ((hσ σ).comp_symm (hl.comp_sigma (sigmaRegular_twist _))) hl
      (fun y => Subtype.ext ?_) 1 (by simp [one])
    simp only [← he σ (.rat _), e, v, ea σ h, twist_twist_symm]
  simpa using congrFun eq (twist σ x)

lemma Universal.embed (ha : A.Universal) (hg : Generating G μ) :
    ∃ m, ∃ f : A.X →* GL (Fin m) ℂ, Regular f ∧ Function.Injective f ∧
      DefinedOver ℚ (range f) ∧
      ∃ loc : n → Fin m, ∀ x, (A.q x).val.val = (f x).val.submatrix loc loc := by
  obtain ⟨_, mul, rat, he⟩ := ha.descent hg
  obtain ⟨d, r, hr, hi, re⟩ := exists_faithful_rat A.X
  let e := Fintype.equivFin (n ⊕ Fin d)
  let q := (G.group ℂ).subtype.comp A.q
  let f := (glReindex e).toMonoidHom.comp (glSum.comp (q.prod r))
  have ef : EquivariantOver ℚ f :=
    (equivariant_glReindex _ _).comp ((equivariant_glSum _).comp
      (equivariantOver_prod_iff.mpr ⟨he, re⟩))
  refine ⟨_, f, (regular_glReindex e).comp (regular_glSum.comp (A.regular.subtype_val.prodMk hr)),
    ?_, ?_, e ∘ Sum.inl, ?_⟩
  · exact fun x y h => hi (congrArg Prod.snd (glSum_injective ((glReindex e).injective h)))
  · simpa using definedOver_univ.image ef
  · intro x
    ext i j
    change _ = (glSum (q x, r x)).val (e.symm (e _)) (e.symm (e _))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl

end GeoCover

lemma exists_reduced_model {s : Set (GL n ℂ)}
    (hc : ZClosed s) (hd : DefinedOver ℚ s) :
    ∃ H : Model n, H.pts ℂ = s ∧ H.Reduced := by
  obtain ⟨u, hu⟩ := IsNoetherian.noetherian (GLRelations ℤ s)
  let H : Model n := ⟨u.toList⟩
  have gen : Ideal.span {p | p ∈ H.eqns} = GLRelations ℤ s := by
    simpa [H, Ideal.span] using hu
  have pts : H.pts ℂ = s := by
    ext x
    rw [hc.mem_iff_isModelPoint hd]
    let I := RingHom.ker (MvPolynomial.aeval (R := ℤ) (glEntries x))
    rw [H.mem_pts]
    constructor
    · intro hx p hp
      have : GLRelations ℤ s ≤ I :=
        gen ▸ Ideal.span_le.mpr (fun _ h => hx _ h)
      exact this hp
    · intro hx p hp
      exact hx _ (gen ▸ Ideal.subset_span hp)
  refine ⟨H, pts, ?_⟩
  rw [Model.Reduced, pts, ← Ideal.map_span, gen]
  exact hd.map_GLRelations_from_int ℚ

namespace Cover

variable {c : Cover G}

/-- Promotion of rational data to a geometric cover. -/
@[expose] def geo (hc : c.Good) (hl : ∃ ν, c.IsLift μ ν) : GeoCover G μ where
  X := c.H.group ℂ
  affine := hc.upstairs.isGroup.closed.affine
  connected := hc.upstairs.zConnected_group.univ_subgroup
  q := hc.iso.hom
  regular := hc.iso.regular
  surj := hc.iso.surjective_hom
  finite := hc.iso.finite_ker
  lift := hl.elim fun _ hv => hv.gal_lift hc.iso.toIsHom

lemma isMaximal_of_geo (hc : c.Good) (hl : ∃ ν, c.IsLift μ ν)
    (hu : (geo hc hl).Universal) : c.IsMaximal μ where
  toGood := hc
  lifts := hl
  universal {X} _ _ _ _ _ hx p hp hs hf hv := by
    let B : GeoCover G μ := ⟨X, hx, p, hp, hs, hf, hv⟩
    obtain ⟨f, ⟨hr, he⟩, h⟩ := hu.unique B
    exact ⟨f, ⟨hr, fun y => congrArg Subtype.val (he y)⟩, fun _ h' =>
      h _ ⟨h'.1, fun y => Subtype.ext (h'.2 y)⟩⟩

lemma IsMaximal.universal_geo (hc : c.IsMaximal μ) :
    (geo hc.toGood hc.lifts).Universal := by
  intro B
  obtain ⟨f, hr, he⟩ := (hc.universal B.connected B.q B.regular B.surj B.finite B.lift).exists
  exact ⟨f, hr, fun y => Subtype.ext (he y)⟩

lemma good_of_isHom (h : c.IsHom ℂ) (hg : G.Good)
    (hu : ZConnected (c.H.pts ℂ))
    (hs : SurjOn c.q (c.H.pts ℂ) (G.pts ℂ)) (hf : (c.Z ℂ).Finite) : c.Good := by
  refine ⟨hg, ⟨h.source, hu⟩, h, hs, hf, ?_⟩
  intro z y hz hy
  let f (x) := x * z * x⁻¹
  have rf : Regular f := by unfold f; fun_prop
  have hm : Set.MapsTo f (c.H.pts ℂ) (c.Z ℂ) := by
    intro x hx
    have h1 := h.source.mul_mem hx hz.1
    have h2 := h.source.inv_mem hx
    refine ⟨h.source.mul_mem h1 h2, ?_⟩
    unfold f; rw [h.q_mul h1 h2, h.q_mul hx hz.1, h.q_inv hx, hz.2, mul_one, mul_inv_cancel]
  have sub := finite_connected_subsingleton (hf.subset hm.image_subset) (hu.image rf)
  have eq : f y = f 1 := sub (mem_image_of_mem _ hy) (mem_image_of_mem _ h.source.one_mem)
  simp only [f, one_mul, inv_one, mul_one, mul_inv_eq_iff_eq_mul] at eq
  exact eq.symm

lemma isMaximal_of_embed {A : GeoCover G μ} (ha : A.Universal) (hg : G.Good)
    (f : A.X →* GL (Fin c.m) ℂ) (hr : Regular f) (hi : Function.Injective f)
    (eq : c.H.pts ℂ = range f)
    (hf : ∀ x, (A.q x).val.val = (f x).val.submatrix c.loc c.loc) :
    c.IsMaximal μ := by
  have hu := c.H.isGroup_of_eq f.range eq
  have mt (x) : c.MapsTo (f x) (A.q x).val := ⟨hf _, by simpa using hf (x⁻¹)⟩
  have ef (x) := (mt x).q_eq
  have h : c.IsHom ℂ := by
    refine ⟨hu, hg.isGroup, ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨x, rfl⟩ := eq.subset hy
      rw [ef]
      exact mt x
    · intro y hy
      obtain ⟨x, rfl⟩ := eq.subset hy
      rw [ef]
      exact hg.isGroup.mem.mp (A.q x).property
    · intro y z hy hz
      obtain ⟨x, rfl⟩ := eq.subset hy
      obtain ⟨u, rfl⟩ := eq.subset hz
      rw [← map_mul, ef, ef, ef, map_mul]; rfl
  have hc : c.Good := by
    apply good_of_isHom h hg
    · rw [eq]
      simpa using A.connected.image hr
    · intro g hg'
      obtain ⟨x, hx⟩ := A.surj ⟨g, G.pts_subset hg'⟩
      exact ⟨f x, eq.symm.subset (mem_range_self x), by rw [ef, hx]⟩
    · refine (A.finite.image f).subset fun y hy => ?_
      obtain ⟨x, rfl⟩ := eq.subset hy.1
      exact ⟨x, Subtype.ext ((ef x).symm.trans hy.2), rfl⟩
  let g := f.codRestrict (c.H.group ℂ)
    (fun x => c.H.pts_subset (eq.symm.subset (mem_range_self x)))
  have rg : Regular g := hr.codRestrict _
  have gs : Function.Surjective g := by
    intro y
    obtain ⟨x, hx⟩ := eq.subset (hu.mem.mp y.property)
    exact ⟨x, Subtype.ext hx⟩
  have gi : Function.Injective g := fun _ _ e => hi (congrArg Subtype.val e)
  have hl : ∃ ν, c.IsLift μ ν := by
    obtain ⟨l, rl, el⟩ := A.lift 1
    exact hc.iso.exists_lift (g.comp l) (rg.comp rl) (fun t => (ef _).trans (el t))
  apply isMaximal_of_geo hc hl
  intro B
  obtain ⟨p, rp, ep⟩ := ha B
  have : Affine (c.H.group ℂ) := hu.closed.affine
  obtain ⟨k, rk, ek⟩ := rg.exists_factor gs rp (by rw [g.ker_eq_bot gi]; exact bot_le)
  refine ⟨k, rk, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := gs y
  exact (congrArg B.q (DFunLike.congr_fun ek x)).trans
    ((ep x).trans (Subtype.ext (ef x).symm))

end Cover

theorem Generating.exists_maximal (hg : Generating G μ) :
    ∃ c : Cover G, c.IsMaximal μ ∧ c.H.Reduced := by
  obtain ⟨A, ha⟩ := hg.exists_universal
  obtain ⟨m, f, hr, hi, hd, loc, hf⟩ := ha.embed hg
  obtain ⟨H, eq, red⟩ := exists_reduced_model hr.zClosed_monoidHom_range hd
  exact ⟨⟨m, H, loc⟩, Cover.isMaximal_of_embed ha hg.toGood f hr hi eq hf, red⟩

theorem MaximalCoverTheory.assemblyStep : MaximalCoverTheory where
  exists_maximal := Generating.exists_maximal
  incidence := incidence_maximal

/-! ## Positive certificate for maximality -/

namespace Cover

variable {N M : ℕ} {c : Cover G} {ν : Cochar (Fin c.m) qbar}

/-- The projection of each letter is a conjugate. -/
@[expose] def Letters (c : Cover G) (μ : Cochar n qbar)
    (v : Fin N → Cochar (Fin c.m) qbar) : Prop :=
  ∀ i, (∀ t, ((v i).base ℂ).hom t ∈ c.H.pts ℂ) ∧
    ∃ σ, ∃ g ∈ G.pts ℂ, ∀ t, c.q (((v i).base ℂ).hom t) = g * μ.gal σ t * g⁻¹

/-- A word landing in the cover, surjective with irreducible self-incidence. -/
@[expose] def Witness (c : Cover G) (μ : Cochar n qbar)
    (v : Fin N → Cochar (Fin c.m) qbar) (M : ℕ) : Prop :=
  c.Letters μ v ∧ range (wordPow (algWord v) M) = c.H.pts ℂ ∧
  ∃ u, ZOpen u ∧ u.Nonempty ∧ ZIrreducible (fiberSquare (wordPow (algWord v) M) u)

variable {v : Fin N → Cochar (Fin c.m) qbar}

lemma Witness.zConnected (h : c.Witness μ v M) : ZConnected (c.H.pts ℂ) := by
  rw [← h.2.1, ← image_univ]
  exact (zIrreducible_power _ (zIrreducible_power _ zIrreducible_univ_units)).zConnected.image
    (regular_wordPow (regular_algWord v) _)

lemma Witness.isMaximal (h : c.Witness μ v M) (hc : c.Good) (hl : c.IsLift μ ν) :
    c.IsMaximal μ := by
  apply isMaximal_of_geo hc ⟨ν, hl⟩
  let f (i) := ((v i).base ℂ).hom.codRestrict (c.H.group ℂ)
    (fun t => c.H.pts_subset ((h.1 i).1 t))
  let q := (G.group ℂ).subtype.comp hc.iso.hom
  have lift (i) : GeoCover.LiftsAll G μ (q.comp (f i)) := by
    obtain ⟨σ, g, hg, e⟩ := (h.1 i).2
    exact GeoCover.liftsAll_conjugate _ σ g (G.pts_subset hg) e
  let g (x : Fin N → ℂˣ) := seqProd fun i => f i (x i)
  let l := wordPow g M
  have liftl : GeoCover.LiftsAll G μ (q ∘ l) := by
    have : q ∘ g = fun x => seqProd (fun i => (q.comp (f i)) (x i)) := funext fun _ => map_seqProd q _
    rw [show q ∘ l = _ from funext (map_wordPow q g), this]
    exact (GeoCover.LiftsAll.seqProd lift).wordPow M
  let w := wordPow (algWord v) M
  have eq (x) : (l x).val = w x := by
    refine (map_wordPow (c.H.group ℂ).subtype g x).trans ?_
    have : (c.H.group ℂ).subtype ∘ g = algWord v := funext fun _ => map_seqProd _ _
    rw [this]
  have reg : Regular l := by
    rw [regular_subtype_iff, funext eq]
    exact regular_wordPow (regular_algWord v) M
  have surj : Function.Surjective l := by
    intro y
    obtain ⟨x, hx⟩ := h.2.1.symm.subset (hc.iso.source.mem.mp y.property)
    exact ⟨x, Subtype.ext ((eq x).trans hx)⟩
  have irr := zIrreducible_power (Fin M) (zIrreducible_power (Fin N) zIrreducible_univ_units)
  refine GeoCover.universal_of_sat 1 irr.zConnected l reg liftl ?_
  obtain ⟨u, hu, ne, hi⟩ := h.2.2
  have : fiberSquare w u = fiberSquare l u := by
    simp [fiberSquare, ← eq]
  apply liftSaturated_of_fiberSquare surj hu.zConstructible (by
    simpa using irr.zClosure_inter hu (by simpa))
  rw [← this]
  exact hi

lemma letter_proj (hc : c.IsHom ℂ) (hl : c.IsLift μ ν)
    (i : WordLabel c.H) :
    ∃ g ∈ G.pts ℂ, ∀ t, c.q (i.hom ν t) = g * μ.gal i.1 t * g⁻¹ := by
  let y := GeneralLinearGroup.map (algebraMap qbar ℂ) i.2.val
  have hy : y ∈ c.H.pts ℂ := c.H.map_mem _ i.2.property
  refine ⟨_, hc.q_mem hy, fun t => ?_⟩
  have hm : ν.gal i.1 t ∈ c.H.pts ℂ := (hl.map hc i.1).mem t
  have he : c.q (ν.gal i.1 t) = μ.gal i.1 t := (hl.map hc i.1).q_eq t
  rw [i.hom_eq]
  change c.q (y * _ * y⁻¹) = _
  rw [hc.q_mul (hc.source.mul_mem hy hm) (hc.source.inv_mem hy), hc.q_mul hy hm, hc.q_inv hy, he]

lemma IsMaximal.exists_witness (hc : c.IsMaximal μ) (hg : Generating G μ) :
    ∃ N M, ∃ v : Fin N → _, c.Witness μ v M := by
  obtain ⟨ν, hl⟩ := hc.lifts
  have ha := hg.lift hc.toGood hl
  have hh := hc.iso.toIsHom
  obtain ⟨d, u, hu⟩ := μ.exists_isOrbit
  choose σ e using hu.exists_conj
  have h1 : 1 ∈ c.H.pts qbar :=
    (hh.source.of_injective (algebraMap qbar ℂ) (algebraMap qbar ℂ).injective).one_mem
  let j (i) : WordLabel c.H := (σ i, ⟨1, h1⟩)
  obtain ⟨N, l, hs, hj⟩ := ha.exists_algWord (List.ofFn j)
  let v := fun i => (l i).cochar ν
  have ha' : c.Letters μ v :=
    fun i => ⟨ha.wordLabel_mem (l i), _, letter_proj hh hl (l i)⟩
  have hi := zIrreducible_power (Fin N) zIrreducible_univ_units
  refine match hc.incidence_source hi _ (regular_algWord v) (algWord_one _) ?_ ?_ with
  | ⟨M, _, hm1, hm2⟩ => ⟨N, M, v, ha', hm1, hm2⟩
  · unfold v
    rw [hs, ← hh.source.coe]
    exact hh.source.closed.zSubgroupClosure_eq
  · intro τ
    obtain ⟨k, hk⟩ := hu.exists_index τ
    obtain ⟨i, e'⟩ := hj (j k) (List.mem_ofFn.mpr ⟨k, rfl⟩)
    have eq : μ.gal (l i).1 = μ.gal τ := by
      rw [e']
      exact congrArg (fun v : Cochar n qbar => (v.base ℂ).hom) ((e k).trans hk)
    obtain ⟨g, hg', eg⟩ := letter_proj hh hl (l i)
    refine ⟨g, hg', (fun t b => if b = i then t else 1), ?_, fun t => ?_⟩
    · rw [regular_pi_iff]
      intro b
      by_cases h : b = i
      · simp only [ite_eq_left h]; exact regular_id'
      · simp only [ite_eq_right h]; exact regular_const
    · rw [algWord_single, ← eq]
      exact eg t

end Cover

end OAI.NumberTheory.Transcendence.MumfordTate.J
