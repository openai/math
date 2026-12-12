module

public import OAI.NumberTheory.Transcendence.MumfordTate.Companions.Tags
public import OAI.NumberTheory.Transcendence.Groups.RSys.Restrict
public import OAI.NumberTheory.Transcendence.Groups.Group.Quotient

/-!
# Operations on objects; geometric origin and local realization

Establishes `Adequacy` given generators, tensor closure
and arithmetic comparison.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Companions

open Matrix Groups
open Function (Injective Surjective Bijective)

variable {K k : IntermediateField ℚ ℂ}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

variable {k' : IntermediateField ℚ ℂ} {p : Nat.Primes}
variable {l : Type} [DecidableEq l] [Fintype l]

namespace Fam

variable {I : Type} {U : Fam I n} {V : Fam I m} {W : Fam I l}
variable {i : Matrix m n ℂ}

lemma Inter.range (h : U.Inter V i) : V.Stable i.mulVecLin.range := by
  intro a v hv
  obtain ⟨w, rfl⟩ := (mat_mem_range _).mp hv
  rw [← msq_mulVec (h a)]
  exact (mat_mem_range _).mpr ⟨_, rfl⟩

lemma dual_dual (U : Fam I n) : U.dual.dual = U := funext fun _ => glDual_glDual _

lemma Inter.transpose (h : U.Inter V i) : V.dual.Inter U.dual iᵀ :=
  fun a => msq_dual (h a)

lemma Inter.comp {j : Matrix l m ℂ} (h : V.Inter W j) (g : U.Inter V i) :
    U.Inter W (j * i) :=
  fun a => msq_comp (h a) (g a)

lemma IsHom.transpose (h : U.IsHom k V i) : V.dual.IsHom k U.dual iᵀ :=
  ⟨h.rat.transpose, h.inter.transpose⟩

lemma IsHom.comp {j : Matrix l m ℂ} (h : V.IsHom k W j) (g : U.IsHom k V i) :
    U.IsHom k W (j * i) :=
  ⟨h.rat.mat_mul g.rat, h.inter.comp g.inter⟩

lemma IsHom.mono (h : U.IsHom k V i) (hk : k ≤ k') : U.IsHom k' V i :=
  ⟨h.rat.weaken hk, h.inter⟩

end Fam

variable {U : Fam (Tag K) n} {V : Fam (Tag K) m}
variable {geo gen : Pred K}

namespace Presents

variable {X : Sys K l} {f : X.group →* GL n ℂ} {g : X.group →* GL m ℂ}

lemma mono (hf : Presents k X U f) (hk : k ≤ k') : Presents k' X U f :=
  ⟨hf.reg, fun _ h => hf.rat _ (h.weaken hk), hf.eq⟩

lemma rat_prod (hf : Presents k X U f) (hg : Presents k X V g) :
    RationalOn k (f.prod g) :=
  fun _ h _ _ _ => Prod.ext (hf.rat _ h _ _ _) (hg.rat _ h _ _ _)

lemma reg_prod (hf : Presents k X U f) (hg : Presents k X V g) :
    Regular (f.prod g) := hf.reg.prodMk hg.reg

lemma sum (hf : Presents k X U f) (hg : Presents k X V g) :
    Presents k X (U.sum V) (glSum.comp (f.prod g)) :=
  ⟨regular_glSum.monoidHom_comp (hf.reg_prod hg),
    (equivariant_glSum _).comp_rationalOn (hf.rat_prod hg),
    by rw [← hf.eq, ← hg.eq]; rfl⟩

lemma tens (hf : Presents k X U f) (hg : Presents k X V g) :
    Presents k X (U.tens V) (glTens.comp (f.prod g)) :=
  ⟨regular_glTens.monoidHom_comp (hf.reg_prod hg),
    (equivariant_glTens _).comp_rationalOn (hf.rat_prod hg),
    by rw [← hf.eq, ← hg.eq]; rfl⟩

lemma dual (hf : Presents k X U f) : Presents k X U.dual (glDual.comp f) :=
  ⟨regular_glDual.monoidHom_comp hf.reg,
    (equivariant_glDual _).comp_rationalOn hf.rat, by rw [← hf.eq]; rfl⟩

end Presents

namespace Obj

lemma mono (hu : Obj geo k U) (hk : k ≤ k') : Obj geo k' U := by
  obtain ⟨_, _, hx, _, hf⟩ := hu
  exact (hf.mono hk).obj hx

lemma sum (ctx : Context geo) (hu : Obj geo k U) (hv : Obj geo k V) :
    Obj geo k (U.sum V) := by
  obtain ⟨_, _, hx, ⟨_, hf⟩, _, hg⟩ := hu.joint ctx hv
  exact (hf.sum hg).obj hx

lemma tens (ctx : Context geo) (hu : Obj geo k U) (hv : Obj geo k V) :
    Obj geo k (U.tens V) := by
  obtain ⟨_, _, hx, ⟨_, hf⟩, _, hg⟩ := hu.joint ctx hv
  exact (hf.tens hg).obj hx

lemma dual (hu : Obj geo k U) : Obj geo k U.dual := by
  obtain ⟨_, _, hx, _, hf⟩ := hu
  exact hf.dual.obj hx

lemma stable_realize (ctx : Context geo) (hu : Obj geo k U) (j : Idn p) (S) :
    (U.realize j).Stable S ↔ U.Stable S := by
  rw [Fam.stable_iff_hull, Fam.stable_iff_hull, hu.hull_realize ctx]

lemma lift (ctx : Context geo) (hu : Obj geo k U) {i : Matrix n m ℂ}
    (hi : Injective i.mulVec) (hr : IsRationalPoint k i)
    (hs : U.Stable i.mulVecLin.range) :
    ∃ V, Obj geo k V ∧ V.IsHom k U i := by
  obtain ⟨_, X, hx, f, hf⟩ := hu
  rw [← hf.eq] at hs ⊢
  obtain ⟨g, he⟩ := exists_lift_gl f hi
    ((stable_code (ctx.arith hx) hf.reg _).mp hs)
  have hg : Presents k X (code X g) g :=
    ⟨hf.reg.of_subrep hi he, hf.rat.of_subrep hi hr he, rfl⟩
  exact ⟨_, hg.obj hx, hr, fun a => he _⟩

lemma of_sub (ctx : Context geo) (hu : Obj geo k U) {i : Matrix n m ℂ}
    (h : V.IsHom k U i) (hi : Injective i.mulVec) : Obj geo k V := by
  obtain ⟨W, hw, h'⟩ := hu.lift ctx hi h.rat h.inter.range
  have e : W = V :=
    funext fun a => Units.ext (mat_cancel_left hi ((h'.inter a).trans (h.inter a).symm))
  exact e ▸ hw

lemma of_quot (ctx : Context geo) (hu : Obj geo k U) {q : Matrix m n ℂ}
    (h : U.IsHom k V q) (hq : Surjective q.mulVec) : Obj geo k V := by
  rw [← V.dual_dual]
  exact (hu.dual.of_sub ctx h.transpose (minj_transpose.mpr hq)).dual

end Obj

/-- Context and generation by the indicated systems. -/
structure Base (geo gen : Pred K) : Prop extends Context geo where
  generates : gen.Generate = geo

lemma Base.le (b : Base geo gen) : gen ≤ geo := by
  rw [← b.generates]
  exact RSys.Pred.le_generate _

variable {j : Idn p}

private lemma lift_sub (ctx : Context geo) (hu : Obj geo ⊤ U) {r : Fam (GK K) m}
    {i : Matrix n m ℂ} (h : r.Inter (U.realize j) i) (hi : Injective i.mulVec) :
    ∃ V, Obj geo ⊤ V ∧ V.realize j = r := by
  obtain ⟨V, hv, h'⟩ := hu.lift ctx hi (isRationalPoint_top _)
    ((hu.stable_realize ctx j _).mp h.range)
  exact ⟨V, hv, funext fun g => Units.ext (mat_cancel_left hi
    ((h'.inter (.gal j g)).trans (h g).symm))⟩

lemma Origin.lift (b : Base geo gen) {r : Fam (GK K) n} (h : Origin gen j r) :
    ∃ U, Obj geo ⊤ U ∧ U.realize j = r := by
  have c := b.toContext
  induction h with
  | of hx => exact ⟨_, c.obj (b.le _ _ _ _ hx) _, rfl⟩
  | unit =>
    refine ⟨_, c.obj c.closed.unit _, ?_⟩
    rw [tags_unit]; rfl
  | sum _ _ ih ih' =>
    obtain ⟨_, hu, rfl⟩ := ih
    obtain ⟨_, hv, rfl⟩ := ih'
    exact ⟨_, hu.sum c hv, rfl⟩
  | tens _ _ ih ih' =>
    obtain ⟨_, hu, rfl⟩ := ih
    obtain ⟨_, hv, rfl⟩ := ih'
    exact ⟨_, hu.tens c hv, rfl⟩
  | dual _ ih =>
    obtain ⟨_, hu, rfl⟩ := ih
    exact ⟨_, hu.dual, rfl⟩
  | sub _ h hi ih =>
    obtain ⟨_, hu, rfl⟩ := ih
    exact lift_sub c hu h hi
  | quot _ h hq ih =>
    obtain ⟨_, hu, rfl⟩ := ih
    obtain ⟨V, hv, e⟩ := lift_sub (j := j) c hu.dual h.transpose (minj_transpose.mpr hq)
    refine ⟨_, hv.dual, ?_⟩
    change (V.realize j).dual = _
    rw [e, Fam.dual_dual]

lemma Base.origin_tags (b : Base geo gen) {X : Sys K n} (hx : geo X) (j : Idn p) :
    Origin gen j ((tags X).realize j) := by
  have c := b.toContext
  have ge : gen.Generate ≤ geo := b.generates.le
  rw [← b.generates] at hx
  induction hx with
  | of h => exact .of h
  | unit =>
    rw [tags_unit]
    exact Origin.unit
  | sum h g ih ih' =>
    rw [tags_sum (c.et (ge _ _ _ _ h)) (c.et (ge _ _ _ _ g))]
    exact Origin.sum ih ih'
  | tens h g ih ih' =>
    rw [tags_tens (c.et (ge _ _ _ _ h)) (c.et (ge _ _ _ _ g))]
    exact Origin.tens ih ih'
  | dual h ih =>
    rw [tags_dual (c.et (ge _ _ _ _ h))]
    exact Origin.dual ih
  | @subquotient _ _ _ _ _ _ X Y hy h ih =>
    have gy : geo Y := ge _ _ _ _ hy
    have gx : geo X := c.closed.subquotient gy h
    obtain ⟨_, Z, _, _, i, hi, q, hq⟩ := h
    have gz : geo Z := c.closed.subquotient gy (.of_mono i hi)
    have hz : Origin gen j ((tags Z).realize j) :=
      ih.sub (fun g => ((c.morphism gz gy _).mpr i).inter _) hi
    exact hz.quot (fun g => ((c.morphism gz gx _).mpr q).inter _) hq

lemma Obj.origin (b : Base geo gen) (hu : Obj geo k U) (j : Idn p) :
    Origin gen j (U.realize j) := by
  obtain ⟨_, _, hx, _, h, hi⟩ := hu.embedding b.toContext
  exact (b.origin_tags hx j).sub (fun g => h.inter _) hi

lemma continuousRep_mk {r : Fam (GK K) n} (h1 : r 1 = 1)
    (hm : ∀ g h, r (g * h) = r g * r h)
    (hc : Continuous fun g => (r g).val.map j.symm.toRingHom) :
    ContinuousRep j r := by
  let r' : GK K →* GL n (PadicAlgCl p) :=
    (GeneralLinearGroup.map j.symm.toRingHom).comp
      { toFun := r, map_one' := h1, map_mul' := hm }
  refine ⟨h1, hm, show Continuous (r' : _ → _) from ?_⟩
  have hc' : Continuous fun g => (r' g).val := hc
  exact Units.continuous_iff.mpr ⟨hc', by
    simpa [Function.comp_def] using hc'.comp continuous_inv⟩

lemma realize_tags_map {X : Sys K n} (j : Idn p) (g) :
    GeneralLinearGroup.map j.symm.toRingHom ((tags X).realize j g) =
      GeneralLinearGroup.map (algebraMap ℚ_[p] _) (X.rhoAdic p g) := by
  ext
  exact j.symm_apply_apply _

lemma realize_tags_rep {X : Sys K n} (h : X.Etale) (j : Idn p) :
    ContinuousRep j ((tags X).realize j) := by
  apply continuousRep_mk
  · rw [Fam.realize, tags, h.rhoAdic_one, map_one]
  · simp [Fam.realize, tags, h.rhoAdic_mul]
  change Continuous fun g => (GeneralLinearGroup.map j.symm.toRingHom _).val
  simp_rw [realize_tags_map]
  exact (Units.continuous_iff.mp (h.continuous_rhoAdic p)).1.matrix_map
    (continuous_algebraMap ℚ_[p] (PadicAlgCl p))

lemma ContinuousRep.of_sub {s : Fam (GK K) m} {r : Fam (GK K) n}
    (hs : ContinuousRep j s) {i : Matrix m n ℂ}
    (h : r.Inter s i) (hi : Injective i.mulVec) :
    ContinuousRep j r := by
  apply continuousRep_mk
  · refine Units.ext (mat_cancel_left hi ?_)
    rw [h 1, hs.1, Units.val_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]
  · intro g g'
    refine Units.ext (mat_cancel_left hi ?_)
    rw [h _, hs.2.1, Units.val_mul, Units.val_mul, msq_mul (h _) (h _)]
  obtain ⟨q, hq⟩ := minj_iff_leftInverse.mp hi
  have e (g) : (r g).val = q * ((s g).val * i) := by
    rw [← h g, ← Matrix.mul_assoc, hq, Matrix.one_mul]
  simp_rw [e, Matrix.map_mul]
  have hc : Continuous fun g => (s g).val.map j.symm.toRingHom :=
    (Units.continuous_iff.mp hs.2.2).1
  exact continuous_const.matrix_mul (hc.matrix_mul continuous_const)

lemma Obj.rep (ctx : Context geo) (hu : Obj geo k U) (j : Idn p) :
    ContinuousRep j (U.realize j) := by
  obtain ⟨_, _, hx, _, h, hi⟩ := hu.embedding ctx
  exact (realize_tags_rep (ctx.et hx) j).of_sub (fun _ => h.inter _) hi

lemma Base.localAd (b : Base geo gen) (j : Idn p) : LocalAdequacy geo gen j where
  rep _ h := by
    obtain ⟨_, hu, rfl⟩ := h.lift b
    exact hu.rep b.toContext _
  equivalence _ := ⟨Origin.lift b, by
    rintro ⟨_, hu, rfl⟩
    exact hu.origin b _⟩
  injective hu hv := (hu.realize_inj b.toContext hv j).mp
  morphism hu hv := hu.inter_realize b.toContext hv j
  compatible hu _ hj := hu.compatible b.toContext hj

theorem Base.adequacy (b : Base geo gen) : Adequacy geo gen where
  supply := idnSupply
  exists_idn := idn_nonempty
  generates := b.generates
  pro := b.toContext.pro
  rational := b.toContext.rational
  localAd := b.localAd

/-! ## More linear algebra for subrepresentations -/

namespace Fam

variable {I : Type} {A : Fam I n} {B : Fam I m} {C : Fam I l}
variable {f : Matrix m n ℂ}

lemma IsHom.range (h : A.IsHom k B f) : B.Subrep k f.mulVecLin.range :=
  ⟨h.rat.definedOver_range, h.inter.range⟩

lemma IsHom.ker (h : A.IsHom k B f) : A.Subrep k f.mulVecLin.ker := by
  refine ⟨h.rat.definedOver_ker, ?_⟩
  intro i v hv
  change f *ᵥ v = 0 at hv
  change f *ᵥ _ = 0
  rw [msq_mulVec (h.inter i), hv, mulVec_zero]

lemma IsHom.cancel_left {g : Matrix l m ℂ} (h : B.IsHom k C g) (hi : Injective g.mulVec)
    (hc : A.IsHom k C (g * f)) :
    A.IsHom k B f :=
  ⟨h.rat.mat_cancel_left hi hc.rat,
    fun a => msq_cancel_left (h.inter a) hi (hc.inter a)⟩

lemma IsHom.exists_inverse (h : A.IsHom k B f) (hb : Bijective f.mulVec) :
    ∃ g : Matrix n m ℂ, B.IsHom k A g ∧ g * f = 1 ∧ f * g = 1 := by
  obtain ⟨g, hg⟩ := minj_iff_leftInverse.mp hb.1
  have hfg : f * g = 1 := mat_cancel_right hb.2 (by
    rw [Matrix.mul_assoc, hg, Matrix.mul_one, Matrix.one_mul])
  exact ⟨g, h.cancel_left hb.1 (hfg.symm ▸ .one B _), hg, hfg⟩

lemma Iso.refl (A : Fam I n) (k : IntermediateField ℚ ℂ) : A.Iso k A :=
  ⟨1, .one _ _, mbij_one⟩

lemma Iso.trans (e : A.Iso k B) (d : B.Iso k C) : A.Iso k C := by
  obtain ⟨_, e, eb⟩ := e
  obtain ⟨_, d, db⟩ := d
  exact ⟨_, d.comp e, mbij_mul db eb⟩

lemma Iso.symm (e : A.Iso k B) : B.Iso k A := by
  obtain ⟨f, e, eb⟩ := e
  obtain ⟨g, hg, h, -⟩ := e.exists_inverse eb
  exact ⟨g, hg, (mbij_mul_iff_left eb).mp (by rw [h]; exact mbij_one)⟩

lemma Iso.mono (e : A.Iso k B) (hk : k ≤ k') : A.Iso k' B := by
  obtain ⟨_, e, eb⟩ := e
  exact ⟨_, e.mono hk, eb⟩

lemma Subrep.mono {S} (h : A.Subrep k S) (hk : k ≤ k') : A.Subrep k' S :=
  ⟨h.rat.weaken hk, h.stable⟩

lemma Subrep.bot (A : Fam I n) (k : IntermediateField ℚ ℂ) : A.Subrep k ⊥ :=
  ⟨definedOver_sub_bot, fun i v h => by
    rw [show v = 0 from h, mulVec_zero]; exact Submodule.zero_mem _⟩

lemma Subrep.top (A : Fam I n) (k : IntermediateField ℚ ℂ) : A.Subrep k ⊤ :=
  ⟨definedOver_sub_top, fun _ _ _ => Submodule.mem_top⟩

lemma Simple.trivial (h : A.Simple k) {S} (hs : A.Subrep k S) :
    S = ⊥ ∨ S = ⊤ := by
  by_contra! hne
  exact h.cov S hs (bot_lt_iff_ne_bot.mpr hne.1) (lt_top_iff_ne_top.mpr hne.2)

lemma Simple.minj (h : A.Simple k) (hf : A.IsHom k B f) (hn : f ≠ 0) :
    Injective f.mulVec := by
  rcases h.trivial hf.ker with hk | hk
  · exact (LinearMap.ker_eq_bot (f := f.mulVecLin)).mp hk
  exfalso; apply hn
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [zero_mulVec]
  change _ ∈ f.mulVecLin.ker
  rw [hk]
  exact Submodule.mem_top

lemma Simple.semisimple (h : A.Simple k) : A.Semisimple k := by
  intro S hs
  rcases h.trivial hs with rfl|rfl
  · exact ⟨_, .top _ _, isCompl_bot_top⟩
  exact ⟨_, .bot _ _, isCompl_top_bot⟩

lemma Subrep.comap (hf : A.IsHom k B f) {S} (hs : B.Subrep k S) :
    A.Subrep k (S.comap f.mulVecLin) := by
  refine ⟨hs.rat.mat_comap hf.rat, ?_⟩
  intro i v hv
  change f *ᵥ _ ∈ S
  rw [msq_mulVec (hf.inter i)]
  exact hs.stable i hv

lemma Simple.iso (h : A.Simple k) (e : A.Iso k B) : B.Simple k := by
  obtain ⟨f, hf, hi, hs⟩ := e
  have hb : Submodule.comap f.mulVecLin ⊥ = ⊥ := LinearMap.ker_eq_bot.mpr hi
  refine ⟨.bot .., .top .., ?_, ?_⟩
  · apply (Submodule.comap_lt_comap_iff_of_surjective (f := f.mulVecLin) hs).mp
    rw [hb]; exact h.lt
  · intro Z hz h₁ h₂
    have hm := Submodule.comap_strictMono_of_surjective (f := f.mulVecLin) hs
    exact h.cov _ (hz.comap hf) (lt_of_le_of_lt bot_le (hm h₁)) (hm h₂)

lemma sum_inl (A : Fam I n) (B : Fam I m) (k : IntermediateField ℚ ℂ) :
    A.IsHom k (A.sum B) (matInl _ _ _) :=
  ⟨isRationalPoint_one.fromRows isRationalPoint_zero, fun _ => msq_matInl _ _⟩

lemma sum_inr (A : Fam I n) (B : Fam I m) (k : IntermediateField ℚ ℂ) :
    B.IsHom k (A.sum B) (matInr _ _ _) :=
  ⟨isRationalPoint_zero.fromRows isRationalPoint_one, fun _ => msq_matInr _ _⟩

lemma sum_fst (A : Fam I n) (B : Fam I m) (k : IntermediateField ℚ ℂ) :
    (A.sum B).IsHom k A (matFst _ _ _) :=
  ⟨isRationalPoint_one.fromCols isRationalPoint_zero, fun _ => msq_matFst _ _⟩

lemma IsHom.fromCols {g : Matrix m l ℂ} (hf : A.IsHom k B f) (hg : C.IsHom k B g) :
    (A.sum C).IsHom k B (f.fromCols g) :=
  ⟨hf.rat.fromCols hg.rat, fun i => msq_fromCols (hf.inter i) (hg.inter i)⟩

lemma SplitIn.trans (h : A.SplitIn k B) (h' : B.SplitIn k C) :
    A.SplitIn k C := by
  obtain ⟨_, _, hi, hp, e⟩ := h
  obtain ⟨_, q, hj, hq, d⟩ := h'
  exact ⟨_, _, hj.comp hi, hp.comp hq,
    by rw [Matrix.mul_assoc, ← Matrix.mul_assoc q, d, Matrix.one_mul, e]⟩

end Fam

omit [DecidableEq n] [DecidableEq m] [DecidableEq l] [Fintype m] in
lemma bijective_fromCols {f : Matrix m n ℂ} {g : Matrix m l ℂ}
    (hi : Injective f.mulVec) (hj : Injective g.mulVec)
    (hd : IsCompl f.mulVecLin.range g.mulVecLin.range) :
    Bijective (f.fromCols g).mulVec := by
  refine ⟨?_, ?_⟩
  · change Injective (f.fromCols g).mulVecLin
    rw [injective_iff_map_eq_zero]
    intro v h
    change f.fromCols g *ᵥ v = 0 at h
    rw [fromCols_mulVec] at h
    have ha : f *ᵥ (v ∘ Sum.inl) = 0 := Submodule.disjoint_def.mp hd.disjoint _
      ((mat_mem_range _).mpr ⟨_, rfl⟩)
      (by rw [eq_neg_of_add_eq_zero_left h]; exact neg_mem ((mat_mem_range _).mpr ⟨_, rfl⟩))
    rw [ha, zero_add] at h
    have h₁ : v ∘ Sum.inl = 0 := hi (by rw [ha, mulVec_zero])
    have h₂ : v ∘ Sum.inr = 0 := hj (by rw [h, mulVec_zero])
    exact funext (Sum.rec (congrFun h₁) (congrFun h₂))
  · intro v
    have : v ∈ f.mulVecLin.range ⊔ g.mulVecLin.range :=
      hd.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp this
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    exact ⟨Sum.elim x y, by rw [fromCols_mulVec]; rfl⟩

lemma Obj.obtain_mono (ctx : Context geo) (hu : Obj geo k U) {S} (hs : U.Subrep k S) :
    ∃ (m : FI) (V : Fam (Tag K) m), Obj geo k V ∧
      ∃ i, V.IsHom k U i ∧ Injective i.mulVec ∧ i.mulVecLin.range = S := by
  obtain ⟨i, hr, hi, he⟩ := hs.rat.exists_minj_range (Fintype.card_fin _).symm
  obtain ⟨_, hv, h⟩ := hu.lift ctx hi hr (he.symm ▸ hs.stable)
  exact ⟨.of _, _, hv, i, h, hi, he⟩

lemma Obj.split_mono (ctx : Context geo) (hv : Obj geo k V) (hs : V.Semisimple k)
    {i} (h : U.IsHom k V i) (hi : Injective i.mulVec) :
    ∃ p, V.IsHom k U p ∧ p * i = 1 := by
  obtain ⟨T, ht, hc⟩ := hs _ h.range
  obtain ⟨_, W, -, j, g, hj, rfl⟩ := hv.obtain_mono ctx ht
  obtain ⟨d, hd, e, -⟩ := (h.fromCols g).exists_inverse (bijective_fromCols hi hj hc)
  refine ⟨_, (U.sum_fst W k).comp hd, ?_⟩
  rw [← cols_mul_matInl i j, Matrix.mul_assoc, ← Matrix.mul_assoc d,
    e, Matrix.one_mul, matFst_mul_matInl]

lemma Obj.semisimple_iff_split (ctx : Context geo) (hv : Obj geo k V) :
    V.Semisimple k ↔ ∀ (n : FI) (U : Fam (Tag K) n), Obj geo k U →
      ∀ i, U.IsHom k V i → Injective i.mulVec →
        ∃ p, V.IsHom k U p ∧ p * i = 1 := by
  refine ⟨fun h _ _ _ _ => hv.split_mono ctx h, ?_⟩
  intro hs S hS
  obtain ⟨_, _, hu, i, h, hi, rfl⟩ := hv.obtain_mono ctx hS
  obtain ⟨p, hp, he⟩ := hs _ _ hu i h hi
  have pr : LinearMap.IsProj i.mulVecLin.range (i * p).mulVecLin := by
    constructor
    · intro v
      change (i * p) *ᵥ v ∈ _
      rw [← mulVec_mulVec]
      exact (mat_mem_range _).mpr ⟨_, rfl⟩
    · rintro _ ⟨v, rfl⟩
      change (i * p) *ᵥ i *ᵥ v = i *ᵥ v
      rw [mulVec_mulVec, Matrix.mul_assoc, he, Matrix.mul_one]
  exact ⟨_, (h.comp hp).ker, pr.isCompl⟩

lemma Fam.exists_series {I : Type} (A : Fam I n) (k : IntermediateField ℚ ℂ) :
    ∃ d S, A.Series k d S := by
  suffices ∀ V, A.Subrep k V → ∃ (d : ℕ) (S : ℕ → Submodule ℂ (n → ℂ)),
      S 0 = V ∧ S d = ⊤ ∧ ∀ i, i < d → A.Step k (S i) (S (i+1)) by
    obtain ⟨_, _, h, h', h''⟩ := this ⊥ (.bot ..)
    exact ⟨_, _, h, h', h''⟩
  intro V
  induction V using (wellFounded_gt (α := Submodule ℂ (n → ℂ))).induction with
  | h V ih =>
    intro hv
    rcases lt_or_eq_of_le (le_top (a := V)) with lt|rfl
    · let s := {Z | A.Subrep k Z ∧ V < Z}
      have ne : s.Nonempty := ⟨⊤, .top .., lt⟩
      let W := wellFounded_lt.min s ne
      have hw : W ∈ s := wellFounded_lt.min_mem s ne
      obtain ⟨d, S, h, last, step⟩ := ih W hw.2 hw.1
      refine ⟨d+1, fun i => Nat.casesOn i V S, rfl, last, ?_⟩
      rintro (_|i) ilt
      · change A.Step k V (S 0)
        rw [h]
        exact ⟨hv, hw.1, hw.2, fun Z hg hlt => wellFounded_lt.not_lt_min s ⟨hg, hlt⟩⟩
      · exact step i (Nat.lt_of_succ_lt_succ ilt)
    · exact ⟨0, fun _ => ⊤, rfl, rfl, fun i h => (Nat.not_lt_zero i h).elim⟩

end OAI.NumberTheory.Transcendence.MumfordTate.Companions
