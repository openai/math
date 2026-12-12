module

public import OAI.NumberTheory.Transcendence.Exponential.Heights.Web
import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.Exponential.Heights

variable {X Y : Scheme.{0}}

namespace Web

variable {k : Type} [Field k]

def ratio (p : Web X) (x : X.pt k) (i : p.index) : p.index → k :=
  fun j => p.coords x j / p.coords x i

@[simp] lemma ratio_pull (p : Web X) (f : Y ⟶ X) (y : Y.pt k) (i) :
    (p.pull f).ratio y i = p.ratio (f.pt y) i := by
  funext
  simp [ratio,coords_pull]

@[simp] lemma ratio_tensor (p q : Web X) (x : X.pt k) (i i' : p.index) (j j' : q.index) :
    (p.tensor q).ratio x (i,j) (i',j') = p.ratio x i i' * q.ratio x j j' := by
  simp [ratio,coords_tensor,div_mul_div_comm]

end Web


variable {k : Type} [Field k] {ι J : Type}

/-- Polynomial tuple with a proposed unit certificate. -/
structure ChartPoly (k ι J : Type) [Field k] where
  poly : J → MvPolynomial ι k
  dual : J → MvPolynomial ι k
  support : Finset J

def ChartPoly.vec (C : ChartPoly k ι J) (z : ι → k) (j : J) : k :=
  MvPolynomial.eval z (C.poly j)

def ChartPoly.Good (C : ChartPoly k ι J) (z : ι → k) : Prop :=
  ∑ j ∈ C.support, MvPolynomial.eval z (C.dual j) * C.vec z j = 1

lemma ChartPoly.Good.ne {C : ChartPoly k ι J} {z} (h : C.Good z) : C.vec z ≠ 0 := by
  intro e
  simp [ChartPoly.Good,e] at h

private lemma spPull {R : Type} [CommRing R] (f : X ⟶ Y) [IsClosedImmersion f]
    (g : Sp R ⟶ Y) :
    ∃ (A : Type) (_ : CommRing A) (a : Sp A ⟶ X) (r : R →+* A),
      IsPullback a (Sp.map r) f g ∧ Function.Surjective r := by
  obtain ⟨I,e,h⟩ := IsClosedImmersion.Spec_iff.mp
    (inferInstance : IsClosedImmersion (pullback.snd f g))
  refine ⟨_, inferInstance, e.inv ≫ pullback.fst f g,
    Ideal.Quotient.mk I, ?_, Ideal.Quotient.mk_surjective⟩
  exact (IsPullback.of_hasPullback f g).of_iso e (.refl _) (.refl _) (.refl _)
    (by simp) (by simp; exact h) (by simp) (by simp)

private lemma poly_of_web {A : Type} [CommRing A] (r : MvPolynomial ι k →+* A)
    (hr : Function.Surjective r) (p : Web (Sp A)) (hp : p.line = 1) :
    ∃ C : ChartPoly k ι p.index, ∀ (z : ι → k) (y : (Sp A).pt k),
      y.toRingHom.comp r = MvPolynomial.eval z → C.Good z ∧ C.vec z = p.coords y := by
  have hs (i) : ∃ a, Sp.raw a = p.sections i := by
    have h := p.generates.reg i
    rw [hp] at h
    exact Sp.exists_raw _ ((Sp A).regOn_𝒪.mp (h.regOn Set.univ))
  choose a ha using hs
  have hu : PSpace.Unimod a := by
    refine PSpace.unimod_of_local (fun g => ?_)
    obtain ⟨i,hi⟩ := p.existsUnit (Sp.pt g)
    refine PSpace.unimod_of_isUnit (i := i) ?_
    simpa [Web.coords,← ha] using hi
  obtain ⟨s,b,hb⟩ := hu.exists_coeff
  choose P hP using fun i => hr (a i)
  choose Q hQ using fun i => hr (b i)
  refine ⟨⟨P,Q,s⟩, fun z y hy => ⟨?_,?_⟩⟩
  · simpa [ChartPoly.Good, ChartPoly.vec, ← hy, hP, hQ]
      using congrArg y.toRingHom hb
  · funext i
    simp [ChartPoly.vec, ← hy, hP, Web.coords, ← ha]

private lemma ratio_chart (p : Web X) (i) (x : X.pt k) (hi : p.coords x i ≠ 0) :
    PSpace.ofChart i (fun j => p.ratio x i j) = p.generates.hom.pt x := by
  have hrep : PSpace.Rep (p.generates.hom.pt x) (p.coords x) :=
    p.generates.hasCoords.rep x
  have hc := hrep.inChart_iff.mpr (isUnit_iff_ne_zero.mpr hi)
  refine Eq.trans ?_ hc.ofChart_normVec
  congr 1
  funext j
  exact (div_eq_iff hi).mpr ((hrep.mul_normVec hc j).symm.trans (mul_comm ..))

private lemma ratio_affine {C : Web X} {f : X ⟶ Sp k} (e : C.Embeds f) (i : C.index) :
    ∃ (A : Type) (_ : CommRing A) (a : Sp A ⟶ X) (r : MvPolynomial C.index k →+* A),
      Function.Surjective r ∧
      ∀ x : X.pt k, f.pt x = Sp.pt (.id k) → C.coords x i ≠ 0 →
      ∃ y : (Sp A).pt k, a.pt y = x ∧
        y.toRingHom.comp r = MvPolynomial.eval (C.ratio x i) := by
  let v := PSpace.ofChart i (fun j => MvPolynomial.X j.val (R := k))
  let g := prod.lift (Sp.map MvPolynomial.C) v.hom
  unfold Web.Embeds at e
  obtain ⟨A,_,a,r,sq,hr⟩ := spPull (prod.lift f C.generates.hom) g
  refine ⟨A, ‹_›, a, r, hr, fun x hx hi => ?_⟩
  let z := MvPolynomial.eval (C.ratio x i)
  have h : (prod.lift f C.generates.hom).pt x = g.pt (Sp.pt z) := by
    refine Scheme.pt.ext ?_
    change x.hom ≫ prod.lift _ _ = Sp.map z ≫ prod.lift _ _
    rw [prod.comp_lift, prod.comp_lift]
    congr 1
    · change (f.pt x).hom = _
      rw [hx, ← Sp.map_comp]
      rw [show z.comp MvPolynomial.C = .id k from RingHom.ext (fun _ => MvPolynomial.eval_C ..)]
      rfl
    · change (C.generates.hom.pt x).hom = (v.map z).hom
      simp [v,z,ratio_chart C i x hi]
  refine ⟨sq.ptLift _ _ h, sq.ptLift_fst .., ?_⟩
  simpa [-IsPullback.ptLift_snd] using congrArg Scheme.pt.toRingHom (sq.ptLift_snd _ _ h)

/-- Up to a common column factor, polynomial expressions for both tuples;
with polynomial coefficients witnessing unit ideal. -/
structure Certificate (P : PrintPair X) (f : X ⟶ Sp k) (C : Web X) (i : C.index) where
  col : Type
  [finite : Finite col]
  top : ChartPoly k C.index (P.top.index × col)
  bot : ChartPoly k C.index (P.bot.index × col)
  reads (x : X.pt k) : f.pt x = Sp.pt (.id k) → C.coords x i ≠ 0 →
    top.Good (C.ratio x i) ∧ bot.Good (C.ratio x i) ∧
    ∃ v : col → k, v ≠ 0 ∧
      top.vec (C.ratio x i) = (fun jc => P.top.coords x jc.1 * v jc.2) ∧
      bot.vec (C.ratio x i) = (fun jc => P.bot.coords x jc.1 * v jc.2)

attribute [instance] Certificate.finite

theorem Certificate.exists {P : PrintPair X} (h : P.line = 1)
    {f : X ⟶ Sp k} {C : Web X} (e : C.Embeds f) (i : C.index) :
    Nonempty (Certificate P f C i) := by
  obtain ⟨A,_,a,r,hr,hx⟩ := ratio_affine e i
  obtain ⟨w,hw⟩ := Web.exists_affine (a.lineMap P.top.line)⁻¹
  obtain ⟨t,ht⟩ := poly_of_web r hr ((P.top.pull a).tensor w) (by simp [hw])
  obtain ⟨b,hb⟩ := poly_of_web r hr ((P.bot.pull a).tensor w)
    (by simp [hw,P.line_eq_one.mp h])
  refine ⟨{col := w.index
           top := t
           bot := b
           reads := fun x h₀ hi => ?_}⟩
  obtain ⟨y,rfl,hy⟩ := hx _ h₀ hi
  obtain ⟨ht₀,ht₁⟩ := ht _ _ hy
  obtain ⟨hb₀,hb₁⟩ := hb _ _ hy
  rw [Web.coords_tensor, Web.coords_pull] at ht₁ hb₁
  exact ⟨ht₀,hb₀,w.coords y,w.coords_ne y,ht₁,hb₁⟩

open Arith Filter

private lemma logs_outer {κ : Type} [Finite ι] [Finite κ] (v : Emb qbar)
    {z : ι → qbar} {w : κ → qbar} (hz : z ≠ 0) (hw : w ≠ 0) :
    v.logs (fun ij : ι × κ => z ij.1 * w ij.2) = v.logs z + v.logs w := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
  have : Nonempty ι := ⟨i⟩
  have : Nonempty κ := ⟨j⟩
  have h₁ := maxNorm_pos (x := v.hom ∘ z) (fun e => ((map_ne_zero v.hom).mpr hi) (congrFun e i))
  have h₂ := maxNorm_pos (x := v.hom ∘ w) (fun e => ((map_ne_zero v.hom).mpr hj) (congrFun e j))
  have h := Real.log_mul h₁.ne' h₂.ne'
  rw [← maxNorm_outer] at h
  simpa [maxNorm, norm_mul, Emb.logs] using h

lemma Certificate.price {P : PrintPair X} {f : X ⟶ Sp qbar} {C : Web X} {i : C.index}
    (D : Certificate P f C i) (v : Emb qbar) (x : X.pt qbar)
    (hx : f.pt x = Sp.pt (.id _)) (hi : C.coords x i ≠ 0) :
    P.price (x.map v.hom) =
      v.logs (D.top.vec (C.ratio x i)) - v.logs (D.bot.vec (C.ratio x i)) := by
  obtain ⟨_,_,w,hw,t,b⟩ := D.reads x hx hi
  rw [PrintPair.price, Web.price_map, Web.price_map, t, b,
    logs_outer v (P.top.coords_ne _) hw, logs_outer v (P.bot.coords_ne _) hw]
  abel

/-- Increasing finite stages of the coefficient field. -/
def fields : Filter (IntermediateField ℚ qbar) :=
  map (fun s : Finset qbar => IntermediateField.adjoin ℚ (s : Set qbar)) atTop

instance : fields.NeBot := by
  classical
  unfold fields
  infer_instance

lemma fields_number : ∀ᶠ F : IntermediateField ℚ qbar in fields, NumberField F := by
  refine eventually_map.mpr (.of_forall fun s => ?_)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (s : Set qbar)) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral _)
  exact NumberField.of_module_finite ℚ _

lemma fields_mem (x : qbar) : ∀ᶠ F in fields, x ∈ F :=
  eventually_map.mpr ((eventually_ge_atTop ({x} : Finset qbar)).mono fun _ hs =>
    IntermediateField.subset_adjoin _ _ (hs (Finset.mem_singleton_self x)))

lemma fields_eval (p : MvPolynomial ι qbar) :
    ∀ᶠ F in fields, ∀ z : ι → qbar, (∀ i, z i ∈ F) → MvPolynomial.eval z p ∈ F := by
  induction p using MvPolynomial.induction_on with
  | C a => exact (fields_mem a).mono fun F h z _ => by simpa
  | add p q ih jh =>
    filter_upwards [ih,jh] with F h k z hz
    rw [map_add]
    exact F.add_mem (h z hz) (k z hz)
  | mul_X p i ih =>
    filter_upwards [ih] with F h z hz
    rw [map_mul, MvPolynomial.eval_X]
    exact F.mul_mem (h z hz) (hz i)

lemma ChartPoly.fields_vec [Finite J] (C : ChartPoly qbar ι J) :
    ∀ᶠ F in fields, ∀ j z, (∀ i, z i ∈ F) → C.vec z j ∈ F :=
  eventually_all.mpr fun j => fields_eval (C.poly j)

namespace Web

/-- Defined over F in given homogeneous coordinates. -/
def Over (p : Web X) (F : IntermediateField ℚ qbar) (x : X.pt qbar) : Prop :=
  ∀ i j, p.ratio x i j ∈ F

lemma fields_over (p : Web X) (x : X.pt qbar) : ∀ᶠ F in fields, p.Over F x :=
  eventually_all.mpr fun _ => eventually_all.mpr fun _ => fields_mem _

@[simp] lemma over_pull (p : Web X) (f : Y ⟶ X) (F) (y : Y.pt qbar) :
    (p.pull f).Over F y ↔ p.Over F (f.pt y) := by
  simp only [Over, ratio_pull]; rfl

lemma Over.tensor {p q : Web X} {F} {x : X.pt qbar} (h : p.Over F x) (k : q.Over F x) :
    (p.tensor q).Over F x := by
  rintro ⟨i,j⟩ ⟨i',j'⟩
  simpa only [ratio_tensor] using F.mul_mem (h i i') (k j j')

lemma Embeds.fields_over {C : Web X} {f : X ⟶ Sp qbar} (e : C.Embeds f)
    (p : Web X) :
    ∀ᶠ F in fields, ∀ x, f.pt x = Sp.pt (.id _) → C.Over F x → p.Over F x := by
  let P : PrintPair X := ⟨p,p⟩
  let D (i) := (Certificate.exists (P := P) (P.line_eq_one.mpr rfl) e i).some
  filter_upwards [eventually_all.mpr (fun i => (D i).top.fields_vec)] with F h x hx hF j j'
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (C.coords_ne x)
  obtain ⟨_,_,w,hw,t,_⟩ := (D i).reads x hx hi
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hw
  have h' (l) : p.coords x l * w a ∈ F := by
    have := h i (l,a) _ (hF i)
    rw [t] at this
    exact this
  rw [ratio, ← mul_div_mul_right _ _ ha]
  exact F.div_mem (h' _) (h' _)

end Web

/-- A function on embeddings factoring through embeddings of F. -/
def Factors (F : IntermediateField ℚ qbar) (g : Emb qbar → ℝ) : Prop :=
  ∀ v w, v.comap F.val.toRingHom = w.comap F.val.toRingHom → g v = g w

lemma Factors.logs {F} {z : ι → qbar} (hz : ∀ i, z i ∈ F) :
    Factors F (fun v => v.logs z) := by
  let z' (i) : F := ⟨z i, hz i⟩
  intro v w h
  change (v.comap F.val.toRingHom).logs z' = (w.comap F.val.toRingHom).logs z'
  rw [h]

lemma PrintPair.fields_price {P : PrintPair X} (h : P.line = 1)
    {C : Web X} {f : X ⟶ Sp qbar} (e : C.Embeds f) :
    ∀ᶠ F in fields, ∀ x, f.pt x = Sp.pt (.id _) → C.Over F x →
      Factors F (fun v => P.price (x.map v.hom)) := by
  let D (i) := (Certificate.exists h e i).some
  filter_upwards [eventually_all.mpr (fun i =>
    (D i).top.fields_vec.and (D i).bot.fields_vec)] with F hF x hx hxF v w hv
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (C.coords_ne x)
  simp only [(D i).price _ _ hx hi]
  exact congrArg₂ (· - ·)
    (Factors.logs (fun j => (hF i).1 j _ (hxF i)) v w hv)
    (Factors.logs (fun j => (hF i).2 j _ (hxF i)) v w hv)

lemma Web.fields_price_single (p : Web X) (x : X.pt qbar) :
    ∀ᶠ F in fields, Factors F (fun v => p.price (x.map v.hom)) := by
  simp only [Web.price_map]
  exact (eventually_all.mpr (fun i => fields_mem (p.coords x i))).mono fun _ h => Factors.logs h

lemma PrintPair.fields_price_single (P : PrintPair X) (x : X.pt qbar) :
    ∀ᶠ F in fields, Factors F (fun v => P.price (x.map v.hom)) :=
  ((P.top.fields_price_single x).and (P.bot.fields_price_single x)).mono fun _ h v w hv =>
    congrArg₂ (· - ·) (h.1 v w hv) (h.2 v w hv)

end OAI.NumberTheory.Transcendence.Exponential.Heights
