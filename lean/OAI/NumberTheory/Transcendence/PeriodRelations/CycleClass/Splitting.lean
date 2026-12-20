module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.ConstantRank

import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Splitting principle

Finishes ChernIdentities, TraceThm and CompareChern. For the latter we need a
relative form of the splitting principle. If X maps to S (qp), and x
is a K-class on S, then equations in cohomology of X can be tested
after pulling back along smooth-projective T → S splitting x.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

universe u v

section

variable {X Y : Scheme.{0}}

@[expose] public def K0.lines (X : Scheme.{0}) : AddSubgroup (K0 X) :=
  AddSubgroup.closure (Set.range K0.line)

public lemma K0.lines_line (L : X.Line) : line L ∈ lines X :=
  AddSubgroup.subset_closure ⟨_,rfl⟩

public lemma K0.pull_lines (f : X ⟶ Y) {x} (h : x ∈ lines Y) :
    pull f x ∈ lines X :=
  (show lines Y ≤ (lines X).comap (pull f) by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨L,rfl⟩
    change pull f (line L) ∈ lines X
    rw [pull_line]
    exact lines_line _) h

end

namespace Newton

section Split

attribute [local instance] ProjectiveBundles.assemblyStep

variable {k k₀ R : Type} [CommRing k] [CommRing k₀] [CommRing R]
  {H : Coh.{u} k R} {c : H.C1} {good : SchFT k → Prop}
  {X Y : SchFT k} {S T : SchFT k₀}
  (hb : H.Splitting c good) {d : ℤ}

/-- Equal after splitting x, witnessed along commutative squares (including
those factoring through a cartesian square). -/
@[expose] public def After (good : SchFT k → Prop) (S : SchFT k₀)
    (f : X.X ⟶ S.X) (x : K0 S.X) (u v : H.g X d) : Prop :=
  ∀ {T} (t : T ⟶ S) [Smooth t.hom] [IsProjective t.hom],
    K0.pull t.hom x ∈ K0.lines T.X →
    ∀ {Y} (_ : good Y) (g : Y ⟶ X) (b : Y.X ⟶ T.X),
    g.hom ≫ f = b ≫ t.hom → H.pull g _ u = H.pull g _ v

include hb

lemma After.done (hx : good X)
    {f : X.X ⟶ S.X} {x} {u v : H.g X d} (h : After good S f x u v)
    (lines : x ∈ K0.lines S.X) : u = v := by
  simpa [hb.pull_id hx] using h (𝟙 S) (by simpa) hx (𝟙 X) f (by simp)

lemma After.step (hx : good X) (hy : good Y)
    {f : X.X ⟶ S.X} {x} {u v : H.g X d} (h : After good S f x u v)
    (t : T ⟶ S) [Smooth t.hom] [IsProjective t.hom] (g : Y ⟶ X)
    {b : Y.X ⟶ T.X} (sq : g.hom ≫ f = b ≫ t.hom)
    {y} (err : K0.pull t.hom x - y ∈ K0.lines T.X) :
    After good T b y (H.pull g _ u) (H.pull g _ v) := by
  intro U a _ _ lines Z hz z b' sq'
  have ht : K0.pull (a ≫ t).hom x ∈ K0.lines U.X := by
    rw [SFT.comp_hom, K0.pull_comp]
    have := (K0.lines _).add_mem (K0.pull_lines a.hom err) lines
    rwa [map_sub, sub_add_cancel] at this
  have : Smooth (a ≫ t).hom := by rw [SFT.comp_hom]; infer_instance
  have : IsProjective (a ≫ t).hom := by rw [SFT.comp_hom]; infer_instance
  simpa [hb.pull_comp hz hy hx] using h _ ht hz (z ≫ g) b' (by
    rw [SFT.comp_hom, Category.assoc, sq, ← Category.assoc, sq',
        Category.assoc, SFT.comp_hom])

omit hb in
lemma inherit_qp (hs : IsQuasiProjective S.π) (t : T ⟶ S) [IsProjective t.hom] :
    IsQuasiProjective T.π := by
  have := IsProjective.isQuasiProjective t.hom
  rw [← t.over]
  infer_instance

lemma detect_uniform (hs : IsQuasiProjective S.π) (hx : good X)
    {E : SheafM S.X} {n} (he : E.VBOfRank n)
    {f : X.X ⟶ S.X} {u v : H.g X d} (h : After good S f (K0.mk he.vb) u v) :
    u = v := by
  induction n generalizing S X with
  | zero =>
    apply h.done hb hx
    have : K0.mk he.vb = 0 := KGroup.mk_zero _ (subsingleton_of_rank_zero he)
    exact this ▸ (K0.lines _).zero_mem
  | succ n ih =>
    obtain ⟨T,t,L,p⟩ := ProjectiveBundles.exists_pb S hs E he
    obtain ⟨Y,g,M,q⟩ := ProjectiveBundles.exists_pb X (hb.qp hx) _ (pullrk f he)
    have := p.smooth
    have := p.proj
    have := q.smooth
    have := q.proj
    have hy := hb.stable hx g
    apply hb.toBundleFormula.pull_injective hx hy g (Nat.succ_pos n) q.family
    obtain ⟨F,hf,eq⟩ := p.split he
    obtain ⟨lq,_⟩ := q.univ
    obtain ⟨b,sq,_⟩ := p.univ.lift (lq.comp _ (fun x => (f.map𝒪.isBC_unitMod E x).span_range))
    refine ih (inherit_qp hs t) hy hf (h.step hb hx hy t g sq.symm ?_)
    rw [eq, add_sub_cancel_left]
    exact K0.lines_line L

attribute [local instance] os_local

lemma detect_mk (hs : IsQuasiProjective S.π) (hx : good X)
    {E : SheafM S.X} (he : E.VB)
    {f : X.X ⟶ S.X} {u v : H.g X d} (h : After good S f (K0.mk he) u v) :
    u = v := by
  apply detect_rank hb hx (pullvb f he)
  intro Y hy g _ _ n r
  obtain ⟨T,t,op,proj,ran,rank⟩ := exists_stratum S he n
  have sub : Set.range (g.hom ≫ f) ⊆ Set.range t.hom := by
    rw [ran]
    obtain ⟨_,u⟩ := (SheafPull.pullMod g.hom _).comp (.pullMod f E)
    rintro _ ⟨y,rfl⟩
    exact (rk_pull he u y).symm.trans (r.finrank y)
  refine detect_uniform hb (inherit_qp hs t) hy rank
    (h.step hb hx hy t g (IsOpenImmersion.lift_fac _ _ sub).symm ?_)
  rw [K0.pull_mk, sub_self]
  exact (K0.lines _).zero_mem

lemma detect_aux {S₀ : SchFT k₀} (x : K0 S₀.X) (a : S ⟶ S₀)
    (hs : IsQuasiProjective S.π) (hx : good X)
    {f : X.X ⟶ S.X} {u v : H.g X d} (h : After good S f (K0.pull a.hom x) u v) :
    u = v := by
  induction x using KGroup.induction generalizing S X with
  | zero => exact h.done hb hx (by rw [map_zero]; exact (K0.lines _).zero_mem)
  | mk E he =>
    change After _ _ _ (K0.pull a.hom (K0.mk he)) _ _ at h
    rw [K0.pull_mk] at h
    exact detect_mk hb hs hx _ h
  | neg x ih =>
    refine ih a hs hx (f := f) ?_
    intro T t _ _ lines
    exact h t (by rw [map_neg, map_neg]; exact (K0.lines _).neg_mem lines)
  | add x y ih jh =>
    refine ih a hs hx (f := f) ?_
    intro T t _ _ lines Y hy g b sq
    exact jh (t ≫ a) (inherit_qp hs t) hy (h.step hb hx hy t g sq (by
      rw [SFT.comp_hom, K0.pull_comp, map_add, map_add, add_sub_cancel_right]
      exact lines))

public lemma detect (hs : IsQuasiProjective S.π) (hx : good X) (f : X.X ⟶ S.X)
    (x : K0 S.X) {u v : H.g X d} (h : After good S f x u v) :
    u = v := by
  apply detect_aux hb x (𝟙 S) hs hx (f := f)
  rwa [SFT.id_hom, K0.pull_id]

omit hb in
lemma lift_over (g : Y ⟶ X) {Z : SchFT k} (p : Z ⟶ X)
    (b : Y.X ⟶ Z.X) (fac : b ≫ p.hom = g.hom) :
    ∃ i : Y ⟶ Z, i ≫ p = g :=
  ⟨⟨b, by rw [← p.over, ← Category.assoc, fac, g.over]⟩, SFT.Hom.ext fac⟩

lemma via (hx : good X) (hy : good Y)
    {Z : SchFT k} (hz : good Z) {u v : H.g X d} {p : Z ⟶ X}
    {g : Y ⟶ X} (b : Y.X ⟶ Z.X) (fac : b ≫ p.hom = g.hom)
    (h : H.pull p _ u = H.pull p _ v) :
    H.pull g _ u = H.pull g _ v := by
  obtain ⟨i,rfl⟩ := lift_over g p b fac
  rw [hb.pull_comp hy hz hx, LinearMap.comp_apply, h, LinearMap.comp_apply]

public lemma splitting (hx : good X) (x : K0 X.X) {u v : H.g X d}
    (h : ∀ (T) (t : T ⟶ X) [Smooth t.hom] [IsProjective t.hom],
      K0.pull t.hom x ∈ K0.lines T.X → H.pull t _ u = H.pull t _ v) :
    u = v := by
  apply detect hb (hb.qp hx) hx (𝟙 X.X) x
  intro T t _ _ lines Y hy g b sq
  rw [Category.comp_id] at sq
  exact via hb hx hy (hb.stable hx t) b sq.symm (h T t lines)

/-! ## Uniqueness -/

lemma root_graph (hx : good X) (i : ℕ) (x : K0 X.X) (lines : x ∈ K0.lines X.X) :
    (x, power hb hx i x) ∈ H.rootGraph c X i := by
  induction lines using AddSubgroup.closure_induction with
  | mem x h =>
    obtain ⟨L,rfl⟩ := h
    rw [power_line]
    exact AddSubgroup.subset_closure ⟨L,rfl⟩
  | zero => rw [map_zero]; exact (H.rootGraph c X i).zero_mem
  | add _ _ _ _ ih ih' => rw [map_add]; exact (H.rootGraph c X i).add_mem ih ih'
  | neg _ _ ih => rw [map_neg]; exact (H.rootGraph c X i).neg_mem ih

lemma isPsum_iff (hx : good X) (i : ℕ) (f) :
    H.IsPsum c X i f ↔ f = power hb hx i := by
  refine ⟨fun hf => AddMonoidHom.ext fun x => ?_, by rintro rfl; exact isPsum hb hx i⟩
  apply splitting hb hx x
  intro T t _ _ lines
  have ht := hb.stable hx t
  rw [pull_power hb hx ht]
  exact hf T t x _ (root_graph hb ht i _ lines)

lemma psum_eq (hx : good X) (i : ℕ) : H.psum c X i = power hb hx i := by
  have ex : ∃ f, H.IsPsum c X i f := ⟨_,isPsum hb hx i⟩
  rw [Coh.psum, dite_eq_left ex]
  exact (isPsum_iff hb hx i _).mp ex.choose_spec

lemma law : H.PowerLaw c good where
  isPsum_iff hx i f := by rw [psum_eq hb hx, isPsum_iff hb hx]
  psum_line hx i L := by rw [psum_eq hb hx, power_line]
  pull_psum hx hy f i x := by rw [psum_eq hb hx, psum_eq hb hy, pull_power hb hy hx]

end Split
end Newton

open Newton

public theorem TraceThm.assemblyStep : TraceThm.{u} where
  trace hb _ _ hx _ _ he π _ h i a ha := by
    rw [psum_eq hb hx, power_uniform hb hx he]
    let p := ProjData.mk _ π _ h
    rw [cls_eq hb hx he p]
    exact p.trace hb hx i a ha

lemma stable_sq {k k₀ R : Type} [CommRing k] [CommRing k₀] [CommRing R]
    {H : Coh.{u} k R} {c : H.C1} {good : SchFT k → Prop}
    (hb : H.Splitting c good)
    {X Y : SchFT k} {S T : SchFT k₀} {t : T ⟶ S} [Smooth t.hom] [IsProjective t.hom]
    {f : X.X ⟶ S.X} {a : Y ⟶ X} {b : Y.X ⟶ T.X} (hx : good X)
    (sq : IsPullback a.hom b f t.hom) : good Y :=
  letI : Smooth a.hom := MorphismProperty.of_isPullback sq.flip inferInstance
  letI : IsProjective a.hom := MorphismProperty.of_isPullback sq.flip inferInstance
  hb.stable hx a

public theorem CompareChern.assemblyStep : CompareChern.{u,v} := by
  constructor
  intro k R k' R' k₀ _ _ _ _ _ H H' c c' good good' S X X' f f' i g
    cg hs hb hb' hx hx' x
  apply detect hb' hs hx' f' x
  intro T t _ _ lines Z hz z map sq₀
  obtain ⟨Y,a,b,Y',a',b',g',sq,sq',nat,cmp⟩ := cg T t
  have hy := stable_sq hb hx sq
  have hy' := stable_sq hb' hx' sq'
  apply via hb' hx' hz hy' _ (sq'.lift_fst _ _ sq₀)
  rw [← nat, (law hb).pull_psum hy hx, (law hb').pull_psum hy' hx',
      ← K0.pull_comp, ← K0.pull_comp, sq.w, sq'.w,
      K0.pull_comp, K0.pull_comp]
  generalize K0.pull t.hom x = y at lines ⊢
  induction lines using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨L,rfl⟩ := h
    rw [K0.pull_line, K0.pull_line, (law hb).psum_line hy, (law hb').psum_line hy']
    exact cmp L
  | zero => simp
  | add _ _ _ _ ih ih' => simp [ih, ih']
  | neg _ _ ih => simp [ih]

namespace Newton

/-! ## Twist formula -/

variable {k R : Type} [CommRing k] [Field R]
  {H : Coh.{u} k R} {c : H.C1} {good : SchFT k → Prop} {X Y : SchFT k}
  (hb : H.Splitting c good)

lemma binomial [CharZero R] {A : Type*} [CommRing A] [Algebra R A]
    (x y : A) (i : ℕ) :
    (i.factorial : R)⁻¹ • (x+y)^i =
      ∑ j : Fin (i+1),
        ((↑(i-j.val).factorial : R)⁻¹ • x^(i-j.val)) *
        ((j.val.factorial : R)⁻¹ • y^j.val) := by
  rw [add_comm, add_pow, ← Fin.sum_univ_eq_sum_range, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (i.factorial : R)⁻¹ * i.choose j =
      (↑(i-j.val).factorial : R)⁻¹ * (j.val.factorial : R)⁻¹ := by
    rw [← Nat.choose_mul_factorial_mul_factorial (n := i) (k := j) (by omega),
      Nat.cast_mul, Nat.cast_mul]
    have nz : (i.choose j : R) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    rw [mul_inv_rev, mul_inv_rev, mul_assoc, mul_assoc, inv_mul_cancel₀ nz, mul_one]
  rw [mul_comm _ (↑(i.choose j) : A), ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul R,
      ← mul_smul, e, smul_mul_assoc, mul_smul_comm, ← mul_smul, mul_comm (y^_)]

def character (H : Coh.{u} k R) (c : H.C1) (X : SchFT k) (i : ℕ) :
    K0 X.X →+ H.Ev X :=
  (H.inclEv _ i).toAddMonoidHom.comp (H.ch c _ i)

include hb

lemma exponential (hx : good X) (L : X.X.Line) (i : ℕ) :
    character H c X i (K0.line L) =
      (i.factorial : R)⁻¹ • H.inclEv _ 1 (c X L) ^ i := by
  change H.inclEv _ i (H.ch c X i (K0.line L)) = _
  rw [(law hb).ch_line hx, map_smul]
  exact congrArg _ (H.inclEv_pow (i := 1) ..)

lemma root_twist [CharZero R] (hx : good X) (L : X.X.Line) (i : ℕ)
    (x) (lines : x ∈ K0.lines X.X) :
    character H c X i (K0.twist L x) =
      ∑ j : Fin (i+1), character H c X (i-j.val) (K0.line L) * character H c X j x := by
  induction lines using AddSubgroup.closure_induction with
  | zero => simp
  | add _ _ _ _ ih ih' => simp [ih, ih', mul_add, Finset.sum_add_distrib]
  | neg _ _ ih => simp [ih]
  | mem _ h =>
    obtain ⟨M,rfl⟩ := h
    have : K0.twist L (K0.line M) = K0.line (L*M) := by
      rw [K0.line, K0.twist_mk]; rfl
    rw [this]
    simp only [exponential hb hx, hb.mul hx]
    erw [map_add (H.inclEv X 1)]
    exact binomial ..

lemma twist [CharZero R] : H.TwistLaw c good := by
  constructor
  intro X hx L i x
  apply splitting hb hx x
  intro T t _ _ lines
  have ht := hb.stable hx t
  apply H.inclEv_injective _ i
  simp only [map_sum, hb.pull_cup ht hx, (law hb).pull_ch ht hx, K0.pull_twist, K0.pull_line,
    H.inclEv_cup]
  exact root_twist hb ht _ i _ lines

end Newton

public theorem ChernIdentities.assemblyStep : ChernIdentities.{u} where
  power := law
  twist h := Newton.twist h

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
