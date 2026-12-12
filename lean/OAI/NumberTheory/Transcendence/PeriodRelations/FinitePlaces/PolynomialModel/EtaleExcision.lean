module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.Vanishing
import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.Polynomials
import Mathlib.RingTheory.Unramified.Finite

/-!
# Vanishing by étale excision

Criterion turning vanishing of pullbacks into quietness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.Generation.Hush

open Function CategoryTheory

variable {A B C E F J K M : Type}
  [CommRing A] [CommRing B] [CommRing C] [CommRing E] [CommRing F] [CommRing J] [CommRing K]
  [CommRing M]

/-- Reduction mod x. -/
structure Closed (x : A) (q : A →+* B) : Prop where
  surj : Surjective q
  van : q x = 0
  lift {T : Type} [CommRing T] (a : A →+* T) : a x = 0 → ∃ b : B →+* T, b.comp q = a

namespace Closed

variable {x : A} {q : A →+* B}

lemma uniq (c : Closed x q) {b d : B →+* E} (h : b.comp q = d.comp q) : b = d :=
  RingHom.ext (fun _ => by obtain ⟨t,rfl⟩ := c.surj ‹B›; exact RingHom.congr_fun h t)

lemma zero (c : Closed x q) (b : B →+* E) : (b.comp q) x = 0 := by
  rw [RingHom.comp_apply,c.van,map_zero]

lemma pull (c : Closed x q) {f : A →+* F} {u : B →+* M} {v : F →+* M}
    (s : RSq q f u v) : Closed (f x) v := by
  refine ⟨s.surj c.surj, ?_, ?_⟩

  · rw [← RingHom.comp_apply, ← s.sq,c.zero]
  · intro T _ a h
    obtain ⟨b,e⟩ := c.lift (a.comp f) h
    obtain ⟨w,-,hw⟩ := s.lift b a e
    exact ⟨w,hw⟩

end Closed

lemma exists_closed (x : A) :
    ∃ (B : Type) (_ : CommRing B) (q : A →+* B), Closed x q := by
  refine ⟨_,_, Ideal.Quotient.mk (Ideal.span {x}), Ideal.Quotient.mk_surjective,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), ?_⟩
  intro T _ a h
  have le : Ideal.span {x} ≤ RingHom.ker a :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h)
  exact ⟨Ideal.Quotient.lift _ a le, RingHom.ext fun _ => rfl⟩

/-- Common reduction implies lifting is unique mod x. -/
private lemma lift_unique {x : A} {f : A →+* B} {v : B →+* F}
    (a : Closed x (v.comp f)) (b : Closed (f x) v)
    {T : Type} [CommRing T] (z : A →+* T) (h : z x = 0) :
    ∃! w : B →+* T, w.comp f = z := by
  obtain ⟨u,rfl⟩ := a.lift z h
  refine ⟨u.comp v, rfl, ?_⟩
  intro w e
  have hw : (w.comp f) x = 0 := e.symm ▸ h
  obtain ⟨u',rfl⟩ := b.lift w hw
  rw [a.uniq (b := u') e]

open scoped TensorProduct in
lemma diag {v : B →+* M} (et : v.Etale) (i j : M →+* F)

    (e : i.comp v = j.comp v) :
    ∃ t : F, ∀ {T : Type} [CommRing T] (a : F →+* T),
      IsUnit (a t) ↔ a.comp i = a.comp j := by
  let := v.toAlgebra
  have : Algebra.Etale B M := et
  let r : M →+* M ⊗[B] M := (Algebra.TensorProduct.includeLeft (S:=B)).toRingHom
  let s : M →+* M ⊗[B] M := Algebra.TensorProduct.includeRight.toRingHom
  have sq : RSq v v r s := RSq.tensor B M M
  obtain ⟨t,h,m⟩ := (Algebra.FormallyUnramified.iff_exists_tensorProduct
    (R := B) (S := M)).mp inferInstance
  obtain ⟨b,rfl,rfl⟩ := sq.lift i j e
  refine ⟨b t, ?_⟩
  intro T _ a
  let c := a.comp b
  change IsUnit (c t) ↔ c.comp r = c.comp s
  constructor
  · intro u
    refine RingHom.ext fun z => ?_
    have ht : (s z - r z)*t = 0 := h z
    have : (c (s z) - c (r z))* c t = 0 := by rw [← map_sub,← map_mul,ht,map_zero]
    exact (sub_eq_zero.mp (u.mul_left_eq_zero.mp this)).symm
  · intro eqn
    suffices c = (c.comp r).comp (Algebra.TensorProduct.lmul' B (S := M)).toRingHom from by
      rw [this,RingHom.comp_apply]
      erw [m,map_one]
      exact isUnit_one
    apply sq.uniq
    · ext; simp [r]
    · rw [← eqn]; ext; simp [s,r]

/-- Shrink fiber product to obtain common neighborhood. -/
private lemma common {x : A} {q : A →+* B} (c : Closed x q)
    {u : A →+* E} {v : A →+* F} {r : E →+* M} {s : F →+* M} {d : B →+* M}
    (se : RSq q u d r) (sf : RSq q v d s) (et : d.Etale)
    {f : E →+* J} {g : F →+* J} (p : RSq u v f g) :
    ∃ t : J, ∀ {K : Type} [CommRing K] (o : J →+* K), Open t o →
      ∃ w : K →+* M, w.comp (o.comp f) = r ∧ w.comp (o.comp g) = s ∧
        Closed (o (f (u x))) w := by
  have cr := c.pull se
  have cs := c.pull sf
  obtain ⟨L,_,q',c'⟩ := exists_closed (f (u x))
  have ex : f (u x) = g (v x) := RingHom.congr_fun p.sq x
  obtain ⟨i,ei⟩ := cr.lift (q'.comp f) c'.van
  have : q' (g (v x)) = 0 := by rw [← ex,c'.van]
  obtain ⟨j,ej⟩ := cs.lift (q'.comp g) this
  obtain ⟨t,ht⟩ := diag et i j (by
    apply c.uniq
    rw [RingHom.comp_assoc, se.sq, ← RingHom.comp_assoc,ei]
    rw [RingHom.comp_assoc _ _ j, sf.sq, ← RingHom.comp_assoc _ _ j,ej]
    rw [RingHom.comp_assoc,p.sq,RingHom.comp_assoc])
  obtain ⟨t,rfl⟩ := c'.surj t
  refine ⟨t,?_⟩
  obtain ⟨k,kf,kg⟩ := p.lift r s (se.sq.symm.trans sf.sq)
  have kz : (k.comp f) (u x) = 0 := by rw [kf,cr.van]
  have kt : IsUnit (k t) := by
    obtain ⟨a,rfl⟩ := c'.lift k kz
    apply (ht a).mpr
    exact (show a.comp i = RingHom.id M from cr.uniq (by
      rw [RingHom.comp_assoc,ei,← RingHom.comp_assoc,kf]; rfl)).trans
      (cs.uniq (by rw [RingHom.comp_assoc,ej,← RingHom.comp_assoc,kg]; rfl))
  intro K _ o op
  obtain ⟨w,rfl⟩ := op.lift k kt
  refine ⟨w,kf,kg,?_,kz,?_⟩
  · exact Surjective.of_comp (g := fun x => o (f x))
      (show Surjective ((w.comp o).comp f) from kf.symm ▸ cr.surj)
  · intro T _ a h
    obtain ⟨b,hb⟩ := c'.lift (a.comp o) h
    have eq := (ht b).mp (show IsUnit ((b.comp q') t) by rw [hb]; exact op.unit.map a)
    refine ⟨b.comp i, op.uniq (p.uniq ?_ ?_)⟩
    · rw [RingHom.comp_assoc _ w,RingHom.comp_assoc,kf]
      rw [RingHom.comp_assoc,ei,← RingHom.comp_assoc,hb]
    · rw [eq,RingHom.comp_assoc _ w,RingHom.comp_assoc,kg]
      rw [RingHom.comp_assoc,ej,← RingHom.comp_assoc,hb]

variable {R : Type} [CommRing R] {p : ℕ} (H : Hush R p)
  {X Y : PolynomialModel R p}

private lemma compare {x : X.A} {q : X.A →+* B} (c : Closed x q) (hx : H.Hushed X x)
    {L P : PolynomialModel R p} (u : L ⟶ X) (v : P ⟶ X)
    (eu : u.rh.Etale) (ev : v.rh.Etale)
    {r : L.A →+* M} {s : P.A →+* M} {d : B →+* M}
    (se : RSq q u.rh d r) (sf : RSq q v.rh d s) :
    H.Kill L ↔ H.Kill P := by
  obtain ⟨D,f,g,pb⟩ := exists_PB (f := u) (.of_smooth (et_sm eu)) v
  obtain ⟨t,ht⟩ := common c se sf (se.flip.etale eu) pb
  have o := open_jaway D t
  obtain ⟨w,rfl,rfl,cw⟩ := ht _ o
  refine (H.excise_iff (hx.pull u (et_sm eu)) (D.jaway t ≫ f)
    (et_tr (pb.flip.etale ev) o.etale) (lift_unique (c.pull se) cw)).symm.trans ?_
  rw [show f.rh (u.rh x) = g.rh (v.rh x) from RingHom.congr_fun pb.sq x] at cw
  exact H.excise_iff (hx.pull v (et_sm ev)) (D.jaway t ≫ g)
    (et_tr (pb.etale eu) o.etale) (lift_unique (c.pull sf) cw)

private lemma square (f : A →+* B) (g : A →+* C) :
    ∃ (D : Type) (_ : CommRing D)
      (i : B →+* D) (j : C →+* D), RSq f g i j := by
  let := f.toAlgebra
  let := g.toAlgebra
  exact ⟨_,_,_,_, RSq.tensor A B C⟩

/-- Pullbacks of smooth extensions vanish. -/
def Dead (e : X ⟶ Y) : Prop :=
  ∀ {S T : PolynomialModel R p} (f : S ⟶ Y) (i : T ⟶ S) (j : T ⟶ X), f.rh.Smooth →
    PB f e i j → H.Kill T

/-- Lift the reduction, pull back and compare. -/
private lemma fold_etale (e : X ⟶ Y) {x : X.A} {q : X.A →+* B} (c : Closed x q)
    (sur : Surjective (q.comp e.rh))
    (hx : H.Hushed X x) (pb : H.Dead e)
    {L : PolynomialModel R p} (u : L ⟶ X) (et : u.rh.Etale) : H.Kill L := by
  obtain ⟨T,_,r,d,se⟩ := square u.rh q
  obtain ⟨S,_,a,b,ea,s⟩ := Display.lift_etale sur (se.etale et)
  let f := nextMap Y a (et_sm ea)
  obtain ⟨P,i,v,t⟩ := exists_PB (f := f) (.of_smooth (et_sm ea)) e
  obtain ⟨w,wi,wv⟩ := t.lift b (d.comp q) s.sq
  have sf : RSq q v.rh d w := t.flip.cancel (show RSq (q.comp e.rh) f.rh d (w.comp i.rh) by
    rw [wi]; exact s.flip) wv.symm
  exact (H.compare c hx u v et (t.etale ea) se.flip sf).mpr (pb f i v (et_sm ea) t)

theorem fold (e : X ⟶ Y) {x : X.A} {q : X.A →+* B} (c : Closed x q)
    (sur : Surjective (q.comp e.rh))
    (hx : H.Hushed X x)
    (pb : H.Dead e) :
    H.Quiet X := by
  apply H.quiet_of_etale
  intro n L u et
  have s := Display.polynomial_square (ι := Fin n) e.rh
  let g := lifted (proj Y n) (proj X n ≫ e) _ s.sq
  have sq : PB (proj Y n) e g (proj X n) := s
  obtain ⟨T,_,d,q',sq'⟩ := square q (proj X n).rh
  exact H.fold_etale g (c.pull sq') ((sq.flip.trans sq').surj sur)
    (hx.pull _ (proj_smooth X n))
    (fun f i j sm t => pb (f ≫ proj Y n) i (j ≫ proj X n)
      ((proj_smooth Y n).comp sm) (sq.trans t))
    u et

private lemma side_surj {x y : A} {f : A →+* B} {t : B}
    (s : Side x y f t) {q : B →+* C} (c : Closed t q) :
    Surjective (q.comp f) := by
  let g := q.comp f
  have h : g.rangeRestrict x * 0 = g.rangeRestrict y := by
    ext
    exact (show g x * (0:C) = g y by rw [← c.van]; exact s.mapped q)
  obtain ⟨v,vf,vt⟩ := s.lift _ _ h
  have e : g.range.subtype.comp v = q :=
    s.uniq (by rw [RingHom.comp_assoc,vf]; rfl) (by
      rw [RingHom.comp_apply,vt,map_zero,c.van])
  intro z
  obtain ⟨b,rfl⟩ := c.surj z
  change q b ∈ g.range
  rw [← e]
  exact (v b).property

private lemma dead_cut {x y} (s : Cut X x y) (h : H.Quiet X) (k : H.Quiet s.F) :
    H.Dead s.l := by
  intro S T f i j sm pb
  obtain ⟨U,v,w,r⟩ := exists_PB (f := f) (.of_smooth sm) s.r
  have ku := k.pull w (r.property RingHom.Smooth.isStableUnderBaseChange sm)
  let s' := Cut.make (s.gc.map f.rh) (s.left.sq pb.flip) (s.right.sq r.flip)
    (open_jaway T _)
  exact (H.cut_iff s' ku.kill (ku _ s'.j (et_sm s'.jr.etale))).mpr (h _ f sm)

/-- In a rational cut, if the base and second side are quiet, so is
the first side. -/
lemma quiet_cut {x y} (s : Cut X x y) (h : H.Quiet X) (k : H.Quiet s.F) :
    H.Quiet s.L := by
  obtain ⟨B,_,q,c⟩ := exists_closed s.t
  refine H.fold s.l c (side_surj s.left c) ?_ (H.dead_cut s h k)
  intro D f sm u
  obtain ⟨g,pb⟩ := s.il.pb f (j := 𝟙 D) (Open.of_unit u)
  exact k _ (g ≫ s.j) ((et_sm s.jr.etale).comp
    (pb.flip.property RingHom.Smooth.isStableUnderBaseChange sm))

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.Generation.Hush
