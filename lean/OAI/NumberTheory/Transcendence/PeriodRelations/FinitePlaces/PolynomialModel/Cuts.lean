module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.Squares
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.Points

/-!
# Cut calculus

Existence of charts, overlap and pullback. A cut requires its coordinates
to generate after inverting p, which ensures generic smoothness of the
charts. If they already generate it gives the Zariski cover.
Also: cutting at a post.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel

open CategoryTheory Function

variable {p : ℕ}

section

variable {A B H : Type} [CommRing A] [CommRing B] [CommRing H]
  {x y : A} {f : A →+* B} {t : B}

lemma GC.symm (h : GC p x y) : GC p y x := IsCoprime.symm h

lemma GC.of_coprime (h : IsCoprime x y) : GC p x y := h.map _

lemma GC.go (h : GC p x y) (a : A →+* H) (hp : IsUnit (p : H)) :
    IsCoprime (a x) (a y) := by
  obtain ⟨b,rfl⟩ := (GI.loc p A hp).surjective a
  exact h.map b

lemma GC.map (h : GC p x y) (f : A →+* B) : GC p (f x) (f y) :=
  h.go ((algebraMap B (Loc p B)).comp f) (unit_loc ..)

lemma GC.p_pow (x : A) (n : ℕ) : GC p x ((p : A)^n) := by
  unfold GC
  rw [map_pow,map_natCast]
  obtain ⟨z,e⟩ := isUnit_iff_exists_inv.mp ((unit_loc p A).pow n)
  exact ⟨0,z,by rw [zero_mul,zero_add,mul_comm,e]⟩

namespace Side

lemma mapped (s : Side x y f t) (b : B →+* H) :
    (b.comp f) x * b t = (b.comp f) y :=
  (map_mul b _ _).symm.trans (congrArg b s.eqn)

lemma unit (s : Side x y f t) (h : IsCoprime x y) : IsUnit (f x) :=
  (h.map f).isUnit_of_dvd ⟨t,s.eqn.symm⟩

lemma unique_of_unit (s : Side x y f t) {b c : B →+* H} (e : b.comp f = c.comp f)
    (h : IsUnit ((c.comp f) x)) : b = c :=
  s.uniq e (h.mul_left_cancel (by rw [s.mapped,← e,s.mapped]))

lemma lift_of_unit (s : Side x y f t) (a : A →+* H) (h : IsUnit (a x)) :
    ∃ b : B →+* H, b.comp f = a := by
  obtain ⟨z,ez⟩ : a x ∣ a y := h.dvd
  obtain ⟨b,e,-⟩ := s.lift a z ez.symm
  exact ⟨b,e⟩

lemma isOpen (s : Side x y f t) (h : IsCoprime x y) : Open x f where
  unit := s.unit h
  lift := s.lift_of_unit
  uniq {_} {_} {_} {c} e := s.unique_of_unit e ((s.unit h).map c)

lemma gunit (s : Side x y f t) (h : GC p x y) (hp : IsUnit (p : H))
    (b : B →+* H) : IsUnit ((b.comp f) x) :=
  (h.go _ hp).isUnit_of_dvd ⟨_,(s.mapped b).symm⟩

lemma unique (s : Side x y f t) (h : GC p x y) (hp : IsUnit (p : H))
    {b c : B →+* H} (e : b.comp f = c.comp f) : b = c :=
  s.unique_of_unit e (s.gunit h hp c)

lemma ge (s : Side x y f t) (h : GC p x y) : GE p f := by
  refine ⟨?_,fun _ _ hp _ _ _ _ e _ ↦ s.unique h hp e⟩
  intro T _ hp I hI a b e
  have hp' := unit_map (Ideal.Quotient.mk I) hp
  have u : IsUnit (a x) := by
    rw [← (show IsNilpotent I from ⟨2,hI⟩).isUnit_quotient_mk_iff,
      ← RingHom.comp_apply, e]
    exact s.gunit h hp' b
  obtain ⟨c,rfl⟩ := s.lift_of_unit a u
  exact ⟨c,rfl,s.unique h hp' e⟩

variable {C : Type} [CommRing C] {a : A →+* C} {i : B →+* H} {j : C →+* H}

lemma sq (s : Side x y f t) (h : RSq f a i j) : Side (a x) (a y) j (i t) where
  eqn := by
    change (j.comp a) x * i t = (j.comp a) y
    rw [← h.sq]
    exact s.mapped i
  lift c z e := by
    obtain ⟨b,eb,rfl⟩ := s.lift (c.comp a) z e
    obtain ⟨l,rfl,rfl⟩ := h.lift b c eb
    exact ⟨l,rfl,rfl⟩
  uniq e e' := h.uniq (s.uniq (by
    rw [RingHom.comp_assoc,RingHom.comp_assoc,h.sq,← RingHom.comp_assoc,e,
      RingHom.comp_assoc]) e') e

lemma rsq (s : Side x y f t) (h : Side (a x) (a y) j (i t)) (e : i.comp f = j.comp a) :
    RSq f a i j where
  sq := e
  lift b c eb := by
    obtain ⟨l,rfl,el⟩ := h.lift c (b t) (by
      change (c.comp a) x * b t = (c.comp a) y
      rw [← eb]
      exact s.mapped b)
    exact ⟨l,s.uniq (by rw [eb,RingHom.comp_assoc,RingHom.comp_assoc,e]) el,rfl⟩
  uniq e e' := h.uniq e' (RingHom.congr_fun e _)

open Polynomial

lemma chart (x y : A) :
    let q := Polynomial.C x * X - Polynomial.C y
    Side x y (algebraMap A (AdjoinRoot q)) (AdjoinRoot.root q) := by
  dsimp
  refine ⟨?_, ?_, AdjoinRoot.ringHom_ext⟩
  · have e := AdjoinRoot.eval₂_root (Polynomial.C x * X - Polynomial.C y)
    rw [eval₂_sub,eval₂_mul,eval₂_C,eval₂_X,eval₂_C,sub_eq_zero] at e
    exact e
  · intro T _ a z e
    refine ⟨AdjoinRoot.lift a z (by simp [e]),RingHom.ext ?_,?_⟩
    · intro
      simp
    · simp

end Side

lemma Open.side (h : Open x f) (co : IsCoprime x y) : ∃ t, Side x y f t := by
  obtain ⟨t,e⟩ : f x ∣ f y := h.unit.dvd
  refine ⟨t,e.symm,?_,fun e' _ ↦ h.uniq e'⟩
  intro T _ a z eq
  have u := (co.map a).isUnit_of_dvd ⟨z,eq.symm⟩
  obtain ⟨b,rfl⟩ := h.lift a u
  refine ⟨b,rfl,u.mul_left_cancel ?_⟩
  rw [eq,RingHom.comp_apply,RingHom.comp_apply,e,map_mul]

/-- On overlap of the two sides, localize the second side too. -/
lemma Side.otherOpen {C : Type} [CommRing C] {g : A →+* C} {u : C}
    {i : B →+* H} {j : C →+* H} (s : Side x y f t) (r : Side y x g u)
    (op : Open t i) (eq : i.comp f = j.comp g) (e : i t * j u = 1) :
    Open u j where
  unit := (IsUnit.mul_iff.mp (e.symm ▸ isUnit_one)).2
  lift c hc := by
    obtain ⟨z,ez⟩ := isUnit_iff_exists_inv.mp hc
    obtain ⟨b,eb,rfl⟩ := s.lift (c.comp g) z (by rw [← r.mapped c,mul_assoc,ez,mul_one])
    obtain ⟨l,rfl⟩ := op.lift b ((IsUnit.mul_iff.mp (ez.symm ▸ isUnit_one)).2)
    refine ⟨l,r.uniq (by rw [← eb,RingHom.comp_assoc,RingHom.comp_assoc,eq]) ?_⟩
    exact left_inv_eq_right_inv ((mul_comm _ _).trans (by
      simpa using congrArg l e)) ((mul_comm _ _).trans ez)
  uniq {_} {_} {b c} h := by
    refine op.uniq (s.uniq (by
      rw [RingHom.comp_assoc,RingHom.comp_assoc,eq,← RingHom.comp_assoc,h,
        RingHom.comp_assoc]) ?_)
    have eb : (b.comp i) t * (c.comp j) u = 1 := by
      rw [← h]
      simpa using congrArg b e
    exact left_inv_eq_right_inv eb ((mul_comm _ _).trans (by simpa using congrArg c e))
end

variable {R : Type} [CommRing R] {D E : PolynomialModel R p} {x y : D.A}

open Polynomial in
lemma exists_side (h : GC p x y) :
    ∃ (L : PolynomialModel R p) (l : L ⟶ D) (t : L.A), Side x y l.rh t := by
  let q := C x * X - C y
  have s := Side.chart x y
  exact ⟨over D (AdjoinRoot q) (s.ge h).1, hom (IsScalarTower.toAlgHom R D.A (AdjoinRoot q)), _, s⟩

section

variable {L F M : PolynomialModel R p} {l : L ⟶ D} {r : F ⟶ D} {t : L.A} {u : F.A}
  {i : M ⟶ L}

lemma Side.fill (s : Side x y l.rh t) (w : Side y x r.rh u) (h : Open t i.rh) :
    ∃ j : M ⟶ F, i ≫ l = j ≫ r ∧ i.rh t * j.rh u = 1 := by
  obtain ⟨z,ez⟩ := isUnit_iff_exists_inv.mp h.unit
  obtain ⟨j,e,rfl⟩ := w.lift (i.rh.comp l.rh) z (by
    rw [← s.mapped i.rh,mul_assoc,ez,mul_one])
  exact ⟨lifted r (i ≫ l) j e, hom_ext_ring e.symm, ez⟩

/-- For given two sides and left overlap chart. -/
@[implicit_reducible] def Cut.make (h : GC p x y) (s : Side x y l.rh t)
    (w : Side y x r.rh u) (op : Open t i.rh) : Cut D x y :=
  let j := (s.fill w op).choose
  have e := (s.fill w op).choose_spec
  ⟨h,L,F,M,l,r,t,u,s,w,i,j,op,s.otherOpen w op (congrArg Hom.rh e.1) e.2,e.2,e.1⟩

end

lemma exists_cut (h : GC p x y) : Nonempty (Cut D x y) := by
  obtain ⟨L,l,t,s⟩ := exists_side (D := D) h
  obtain ⟨F,r,u,w⟩ := exists_side (D := D) h.symm
  exact ⟨Cut.make h s w (open_jaway L t)⟩

namespace Cut
variable (s : Cut D x y)

@[implicit_reducible] def flip : Cut D y x :=
  ⟨s.gc.symm,s.F,s.L,s.M,s.r,s.l,s.u,s.t,s.right,s.left,s.j,s.i,s.jr,s.il,
    (mul_comm ..).trans s.inv,s.sq.symm⟩

lemma lge : GE p s.l.rh := s.left.ge s.gc
lemma rge : GE p s.r.rh := s.right.ge s.gc.symm

lemma lopen (co : IsCoprime x y) : Open x s.l.rh := s.left.isOpen co
lemma ropen (co : IsCoprime x y) : Open y s.r.rh := s.flip.lopen co.symm

lemma iopen (co : IsCoprime x y) : Open (s.l.rh y) s.i.rh :=
  s.left.eqn ▸ s.il.mul_unit (s.left.unit co)
lemma jopen (co : IsCoprime x y) : Open (s.r.rh x) s.j.rh := s.flip.iopen co.symm

lemma mopen (co : IsCoprime x y) : Open (x*y) (s.i ≫ s.l).rh :=
  (s.lopen co).trans (s.iopen co)

lemma pb (co : IsCoprime x y) : PB s.l s.r s.i s.j :=
  (s.lopen co).rsq (s.jopen co) (congrArg Hom.rh s.sq)

lemma pullSide {L L' : PolynomialModel R p} {l : L ⟶ D} {l' : L' ⟶ E} {t : L.A} {t' : L'.A}
    (f : E ⟶ D) (w : Side x y l.rh t) (w' : Side (f.rh x) (f.rh y) l'.rh t') :
    ∃ b : L' ⟶ L, PB l f b l' ∧ b.rh t = t' := by
  obtain ⟨b,e,rfl⟩ := w.lift (l'.rh.comp f.rh) t' w'.eqn
  exact ⟨lifted l (l' ≫ f) b e,w.rsq w' e,rfl⟩

/-- Pulling back the cut along a base arrow. -/
lemma pbHom (f : E ⟶ D) (s' : Cut E (f.rh x) (f.rh y)) :
    ∃ k : s'.Hom s, k.base = f ∧
      PB s.l f k.left s'.l ∧ PB s.r f k.right s'.r ∧
      PB s.i k.left k.mid s'.i ∧ PB s.j k.right k.mid s'.j ∧
      k.left.rh s.t = s'.t ∧ k.right.rh s.u = s'.u := by
  obtain ⟨b,pb,eb⟩ := pullSide f s.left s'.left
  obtain ⟨c,pc,ec⟩ := pullSide f s.right s'.right
  obtain ⟨d,pd⟩ := s.il.pb b (eb.symm ▸ s'.il)
  have e : d ≫ s.j = s'.j ≫ c := by
    apply hom_ext_ring
    apply s.right.uniq
    · have w : (d ≫ s.j) ≫ s.r = (s'.j ≫ c) ≫ s.r := by
        rw [Category.assoc,← s.sq,← Category.assoc,pd.w,Category.assoc,Category.assoc,
            pb.w,pc.w,← Category.assoc,s'.sq,Category.assoc]
      exact congrArg Hom.rh w
    · refine left_inv_eq_right_inv (a := s'.i.rh s'.t) ?_ ?_
      · rw [mul_comm,← eb,← RingHom.comp_apply,← comp_rh,← pd.w]
        simpa using congrArg d.rh s.inv
      · simp only [comp_rh,RingHom.comp_apply,ec,s'.inv]
  refine ⟨⟨f,b,c,d,pb.w.symm,pc.w.symm,pd.w.symm,e.symm⟩,rfl,pb,pc,pd,?_,eb,ec⟩
  exact s.jr.rsq (ec.symm ▸ s'.jr) (congrArg Hom.rh e)

section

variable {T : Type} [CommRing T]

lemma lift_mid (b : s.L.A →+* T) (c : s.F.A →+* T)
    (e : b.comp s.l.rh = c.comp s.r.rh) (h : b s.t * c s.u = 1) :
    ∃ d : s.M.A →+* T, d.comp s.i.rh = b ∧ d.comp s.j.rh = c := by
  obtain ⟨d,rfl⟩ := s.il.lift b (isUnit_iff_exists_inv.mpr ⟨_,h⟩)
  refine ⟨d,rfl,s.right.uniq ?_ (left_inv_eq_right_inv ?_ h)⟩
  · rw [← e,RingHom.comp_assoc,RingHom.comp_assoc,← comp_rh,← comp_rh,s.sq]
  · rw [mul_comm]
    simpa using congrArg d s.inv

lemma inv_auto (b : s.L.A →+* T) (c : s.F.A →+* T)
    (e : b.comp s.l.rh = c.comp s.r.rh) (hp : IsUnit (p : T)) :
    b s.t * c s.u = 1 := by
  apply (s.left.gunit s.gc hp b).mul_left_cancel
  rw [← mul_assoc,s.left.mapped,mul_one,e,s.right.mapped]

end

end Cut

namespace Post

variable (P : Post R p)

/-- Lift ring hom to post-point provided over the given point. -/
lemma of_ring {f : E ⟶ D} (a : P.Pt D) (b : E.A →+* P.B)
    (e : b.comp f.rh = a.toRingHom) :
    ∃ c : P.Pt E, c.toRingHom = b ∧ c.comp f.algh = a := by
  have h : b.comp (algebraMap R E.A) = algebraMap R P.B := by
    rw [← f.comm, ← RingHom.comp_assoc,e]
    exact RingHom.ext a.commutes
  exact ⟨⟨b,RingHom.congr_fun h⟩,rfl,AlgHom.ext (RingHom.congr_fun e)⟩

lemma divides_of_unit {a b : P.B} (h : IsUnit (P.j a)) : a ∣ b ∨ b ∣ a := by
  obtain ⟨z,e⟩ : P.j a ∣ P.j b := h.dvd
  rcases P.test z with ⟨c,rfl⟩ | ⟨c,ec⟩
  · exact .inl ⟨c,P.injective (by rw [map_mul,e])⟩
  · exact .inr ⟨c,P.injective (by rw [map_mul,e,mul_assoc,mul_comm z,ec,mul_one])⟩

lemma divides {a b : P.B} (h : IsCoprime (P.j a) (P.j b)) : a ∣ b ∨ b ∣ a := by
  obtain ⟨m,n,e⟩ := h
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one e with u|u
  · exact P.divides_of_unit (IsUnit.mul_iff.mp u).2
  · exact (P.divides_of_unit (IsUnit.mul_iff.mp u).2).symm

variable (s : Cut D x y)

lemma cut_left (a : P.Pt D) (h : a x ∣ a y) :
    ∃ b : P.Pt s.L, b.comp s.l.algh = a := by
  obtain ⟨z,e⟩ := h
  obtain ⟨b,eb,-⟩ := s.left.lift a.toRingHom z e.symm
  obtain ⟨b',-,e'⟩ := P.of_ring a b eb
  exact ⟨b',e'⟩

lemma cut_cover (a : P.Pt D) :
    (∃ b : P.Pt s.L, b.comp s.l.algh = a) ∨ (∃ c : P.Pt s.F, c.comp s.r.algh = a) := by
  rcases P.divides (s.gc.go (P.j.comp a.toRingHom) (unit_loc ..)) with h|h
  · exact .inl (P.cut_left s a h)
  · exact .inr (P.cut_left s.flip a h)

lemma cut_l_inj : Injective (fun b : P.Pt s.L ↦ b.comp s.l.algh) := by
  intro b c e
  have e' : P.j.comp b.toRingHom = P.j.comp c.toRingHom :=
    s.left.unique s.gc (unit_loc ..) (congrArg (fun a : P.Pt D ↦ P.j.comp a.toRingHom) e)
  exact AlgHom.ext fun _ ↦ P.injective (RingHom.congr_fun e' _)

lemma cut_r_inj : Injective (fun c : P.Pt s.F ↦ c.comp s.r.algh) := P.cut_l_inj s.flip

lemma cut_i_inj : Injective (fun d : P.Pt s.M ↦ d.comp s.i.algh) := by
  intro b c e
  have e' : b.toRingHom = c.toRingHom := s.il.uniq (congrArg AlgHom.toRingHom e)
  exact AlgHom.ext (RingHom.congr_fun e')

lemma cut_overlap (b : P.Pt s.L) (c : P.Pt s.F) (e : b.comp s.l.algh = c.comp s.r.algh) :
    ∃ d : P.Pt s.M, d.comp s.i.algh = b ∧ d.comp s.j.algh = c := by
  obtain ⟨d,db,dc⟩ := s.lift_mid b.toRingHom c.toRingHom (congrArg AlgHom.toRingHom e) (by
    refine P.injective ?_
    rw [map_mul,map_one]
    exact s.inv_auto (P.j.comp b.toRingHom) (P.j.comp c.toRingHom)
      (congrArg (fun a : P.Pt D ↦ P.j.comp a.toRingHom) e) (unit_loc ..))
  obtain ⟨d',rfl,ed⟩ := P.of_ring b d db
  exact ⟨d',ed,AlgHom.ext (RingHom.congr_fun dc)⟩

end Post

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel
