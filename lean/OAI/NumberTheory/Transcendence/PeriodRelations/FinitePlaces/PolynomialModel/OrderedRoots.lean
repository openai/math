module

import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.Squares
public import OAI.NumberTheory.Transcendence.MixedTate.BG.Ordered


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel

open Polynomial Function MixedTate.BG

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {p n : ℕ}
variable {q : R[X]} {f : R →+* S}

lemma ofDeg.map (h : ofDeg q n) (f : R →+* S) : ofDeg (q.map f) n where
  top := by rw [coeff_map,h.top,map_one]
  van h' := by rw [coeff_map,h.van h',map_zero]

lemma ofDeg.of_monic (h : q.Monic) : ofDeg q q.natDegree :=
  ⟨h,coeff_eq_zero_of_natDegree_lt⟩

lemma ofDeg.natDegree_le (h : ofDeg q n) : q.natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ ↦ h.van

lemma ofDeg.natDegree [Nontrivial R] (h : ofDeg q n) : q.natDegree = n :=
  le_antisymm h.natDegree_le (le_natDegree_of_ne_zero (by rw [h.top]; exact one_ne_zero))

lemma ofDeg.monic (h : ofDeg q n) : q.Monic := by
  change q.coeff q.natDegree = 1
  nontriviality R
  rw [h.natDegree,h.top]

lemma GSep.go (h : GSep p q) (f : R →+* S) (hp : IsUnit (p : S)) :
    (q.map f).Separable := by
  obtain ⟨b,rfl⟩ := (GI.loc p R hp).surjective f
  rw [← map_map]
  exact h.map

lemma GSep.map (h : GSep p q) (f : R →+* S) : GSep p (q.map f) := by
  unfold GSep
  rw [map_map]
  exact h.go _ (unit_loc ..)

lemma GSep.of_separable (h : q.Separable) : GSep p q := h.map

namespace Orders

variable {x : Fin n → S}

lemma split (o : Orders q f x) : q.map f = linear x := o.fac

lemma split_map (o : Orders q f x) (i : S →+* T) :
    q.map (i.comp f) = linear (i ∘ x) := by rw [← map_map,o.split,linear_map]

lemma root (o : Orders q f x) (i : Fin n) : (q.map f).IsRoot (x i) :=
  o.split.symm ▸ linear_root x i

variable {U : Type} [CommRing U] {g : R →+* U} {i : S →+* T} {j : U →+* T}

lemma sq (o : Orders q f x) (s : RSq f g i j) : Orders (q.map g) j (i ∘ x) where
  fac := by rw [map_map, ← s.sq]; exact o.split_map i
  lift c z e := by
    rw [map_map] at e
    obtain ⟨b,eb,rfl⟩ := o.lift _ z e
    obtain ⟨l,rfl,rfl⟩ := s.lift b c eb
    exact ⟨l,rfl,rfl⟩
  uniq e e' := s.uniq (o.uniq (by
    rw [RingHom.comp_assoc,RingHom.comp_assoc,s.sq, ← RingHom.comp_assoc,e,
      RingHom.comp_assoc]) e') e

lemma rsq (o : Orders q f x) (k : Orders (q.map g) j (i ∘ x)) (e : i.comp f = j.comp g) :
    RSq f g i j where
  sq := e
  lift b c eb := by
    obtain ⟨l,rfl,el⟩ := k.lift c (b ∘ x) (by rw [map_map,← eb]; exact o.split_map _)
    exact ⟨l,o.uniq (by rw [eb,RingHom.comp_assoc,RingHom.comp_assoc,e]) el,rfl⟩
  uniq e e' := k.uniq e' (funext fun r ↦ RingHom.congr_fun e (x r))

lemma equiv {y : Fin n → T} {h : R →+* T} (o : Orders q f x) (k : Orders q h y) :
    ∃ e : S ≃+* T, e.toRingHom.comp f = h ∧ e ∘ x = y := by
  obtain ⟨u,uf,ux⟩ := o.lift _ _ k.fac
  obtain ⟨v,vh,vy⟩ := k.lift _ _ o.fac
  have e : v.comp u = RingHom.id _ :=
    o.uniq (by rw [RingHom.comp_assoc,uf,vh];rfl)
      (show v ∘ u ∘ x = x by rw [ux,vy])
  have e' : u.comp v = RingHom.id _ :=
    k.uniq (by rw [RingHom.comp_assoc,vh,uf];rfl)
      (show u ∘ v ∘ y = y by rw [vy,ux])
  exact ⟨RingEquiv.ofBijective u (bijective_iff_has_inverse.mpr
    ⟨v,RingHom.congr_fun e,RingHom.congr_fun e'⟩),uf,ux⟩

private theorem peel {r : (AdjoinRoot q)[X]}
    (e : q.map (AdjoinRoot.of q) = (X - C (AdjoinRoot.root q)) * r)
    {u : R →+* T} {y : Fin (n+1) → T} (h : q.map u = linear y) :
    ∃ v : AdjoinRoot q →+* T, v.comp (AdjoinRoot.of q) = u ∧
      v (AdjoinRoot.root q) = y 0 ∧ r.map v = linear (y ∘ Fin.succ) := by
  have z : q.eval₂ u (y 0) = 0 := by rw [← eval_map, h]; exact linear_root y 0
  let v := AdjoinRoot.lift u (y 0) z
  have c : v.comp (AdjoinRoot.of q) = u := AdjoinRoot.lift_comp_of ..
  have b : v (AdjoinRoot.root q) = y 0 := AdjoinRoot.lift_root ..
  refine ⟨v, c, b, (monic_X_sub_C (y 0)).isRegular.1 ?_⟩
  have w := congrArg (Polynomial.map v) e.symm
  rwa [map_map, c, h, linear_succ, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, b] at w

private theorem succ
    {r : (AdjoinRoot q)[X]} (e : q.map (AdjoinRoot.of q) = (X - C (AdjoinRoot.root q)) * r)
    {f : AdjoinRoot q →+* S} (o : Orders r f x) :
    Orders q (f.comp (AdjoinRoot.of q)) (Fin.cons (f (AdjoinRoot.root q)) x) where
  fac := by
    change _ = linear _
    rw [← map_map, e, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C,
      o.split, linear_succ, Fin.cons_zero]
    rw [show (Fin.cons (f (AdjoinRoot.root q)) x : Fin (n+1) → S) ∘ Fin.succ = x from
      funext (fun _ => Fin.cons_succ ..)]
  lift u y h := by
    obtain ⟨v, c, b, l⟩ := peel e (y := y) h
    obtain ⟨w, c', a⟩ := o.lift _ _ l
    refine ⟨w, by rw [← RingHom.comp_assoc, c', c], ?_⟩
    funext k
    cases k using Fin.cases
    · rw [comp_apply, Fin.cons_zero, ← RingHom.comp_apply, c', b]
    · rename_i k
      rw [comp_apply, Fin.cons_succ]
      exact congrFun a k
  uniq c a := by
    apply o.uniq
    · apply AdjoinRoot.ringHom_ext
      · rw [RingHom.comp_assoc, RingHom.comp_assoc, c]
      · simpa only [RingHom.comp_apply, comp_apply, Fin.cons_zero] using congrFun a 0
    · funext k
      simpa only [comp_apply, Fin.cons_succ] using congrFun a k.succ

end Orders

private theorem existsOrdersAux [Nontrivial R] (m : q.Monic) (d : q.natDegree = n) :
    ∃ (S : Type) (_ : CommRing S) (f : R →+* S) (x : Fin n → S),
      Based f n.factorial ∧ Orders q f x := by
  induction n generalizing R with
  | zero =>
    refine ⟨R, inferInstance, RingHom.id R, Fin.elim0,
      based_id R, ?_, fun u _ _ => ⟨u, rfl, funext fun k ↦ k.elim0⟩, fun h _ => h⟩
    simp [m.natDegree_eq_zero.mp d]
  | succ n ih =>
    have : Nontrivial (AdjoinRoot q) := ((based_root m).inj (by omega)).nontrivial
    obtain ⟨r, e⟩ := dvd_iff_isRoot.mpr (AdjoinRoot.isRoot_root q)
    have a := monic_X_sub_C (AdjoinRoot.root q)
    have b : r.Monic := a.of_mul_monic_left (by rw [← e]; exact m.map _)
    have l := m.natDegree_map (AdjoinRoot.of q)
    rw [e, a.natDegree_mul b, natDegree_X_sub_C] at l
    obtain ⟨S, _, g, x, t, o⟩ := ih b (by omega)
    exact ⟨_, inferInstance, _, _, (d ▸ based_root m : Based _ (n+1)).trans t, o.succ e⟩

theorem existsOrders (h : ofDeg q n) :
    ∃ (S : Type) (_ : CommRing S) (f : R →+* S) (x : Fin n → S),
      Based f n.factorial ∧ Orders q f x := by
  rcases subsingleton_or_nontrivial R with hR|hR
  · refine ⟨R, inferInstance, RingHom.id R, fun _ ↦ 0, ?_, Subsingleton.elim .., ?_, fun h _ ↦ h⟩
    · exact (based_alg (R := R) (S := R)).mpr ⟨.ofEquivFun (.ofSubsingleton _ _)⟩
    · intro T _ u y _
      have : Subsingleton T := u.codomain_trivial
      exact ⟨u,rfl,Subsingleton.elim ..⟩
  exact existsOrdersAux h.monic h.natDegree

namespace Orders

variable {x : Fin n → S}

lemma based (o : Orders q f x) (h : ofDeg q n) : Based f n.factorial := by
  obtain ⟨U, _, g, y, b, k⟩ := existsOrders h
  obtain ⟨e,ee,-⟩ := k.equiv o
  let := f.toAlgebra
  let := g.toAlgebra
  let e' : U ≃ₐ[R] S := { e with commutes' := RingHom.congr_fun ee }
  obtain ⟨b⟩ : Nonempty (Module.Basis _ R U) := b
  exact ⟨b.map e'.toLinearEquiv⟩

lemma basis [Algebra R S] (o : Orders q (algebraMap R S) x) (h : ofDeg q n) :
    Nonempty (Module.Basis (Equiv.Perm (Fin n)) R S) := by
  obtain ⟨b⟩ := based_alg.mp (o.based h)
  exact ⟨b.reindex (Fintype.equivOfCardEq (by simp [Fintype.card_perm]))⟩

lemma injective (o : Orders q f x) (h : ofDeg q n) : Injective f :=
  (o.based h).inj n.factorial_pos

lemma finite (o : Orders q f x) (h : ofDeg q n) : f.Finite := by
  let := f.toAlgebra
  obtain ⟨b⟩ := Orders.basis (S := S) o h
  exact Module.Finite.of_basis b

lemma fp (o : Orders q f x) (h : ofDeg q n) : f.FinitePresentation := by
  let := f.toAlgebra
  obtain ⟨b⟩ := Orders.basis (S := S) o h
  have hf := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  have hfp := Module.finitePresentation_of_projective R S
  exact Algebra.FinitePresentation.of_finitePresentation R S

lemma etale (o : Orders q f x) (h : ofDeg q n) (s : q.Separable) :
    f.Etale := by
  rcases subsingleton_or_nontrivial R with hR|hR
  · have := f.codomain_trivial
    exact .of_bijective ⟨fun _ _ _ ↦ Subsingleton.elim ..,fun _ ↦ ⟨0,Subsingleton.elim ..⟩⟩
  obtain ⟨U,_,g,y,k⟩ := exists_ordered h.monic s h.natDegree
  have k' : Orders q g y := by
    refine ⟨k.split,?_,fun e e' ↦ k.uniq e (congrFun e')⟩
    intro V _ b z e
    obtain ⟨c,ec,ez⟩ := k.lift b z e
    exact ⟨c,ec,funext ez⟩
  obtain ⟨e,ee,-⟩ := k'.equiv o
  rw [← ee]
  exact RingHom.Etale.respectsIso.1 _ e k.et

open scoped TensorProduct in
lemma ge (o : Orders q f x) (h : ofDeg q n) (s : GSep p q) : GE p f := by
  let := f.toAlgebra
  have sq := RSq.tensor R S (Loc p R)
  have gi := (GI.loc p R).sq sq.flip
  apply GE.cancelLoc _ gi
  change GE p ((algebraMap S _).comp (algebraMap R S))
  rw [sq.sq]
  exact (GI.loc p R).ge.trans (.of_etale ((o.sq sq).etale (h.map _) s))

lemma unit_diff (o : Orders q f x) (s : q.Separable) {i j : Fin n} (ne : i ≠ j) :
    IsUnit (x i - x j) :=
  linear_diff (o.split ▸ s.map) ne

lemma perm (o : Orders q f x) (e : Equiv.Perm (Fin n)) :
    ∃ b : S →+* S, b.comp f = f ∧ b ∘ x = x ∘ e :=
  o.lift _ _ (o.split.trans (linear_perm x e).symm)

lemma freeSplit [Algebra R S] (o : Orders q (algebraMap R S) x) (h : ofDeg q n)
    (s : q.Separable) (σ : Equiv.Perm (Fin n) → S →+* S)
    (base : ∀ e, (σ e).comp (algebraMap R S) = algebraMap R S)
    (eq : ∀ e, σ e ∘ x = x ∘ e) : FreeSplit R σ := by
  obtain ⟨b⟩ := o.basis h
  refine freeSplit_of_interp b σ base fun i j ne ↦ ?_
  obtain ⟨k,hk⟩ : ∃ k, i k ≠ j k := not_forall.mp fun z ↦ ne (Equiv.ext z)
  refine ⟨x k,?_⟩
  change IsUnit ((σ i ∘ x) k - (σ j ∘ x) k)
  rw [eq,eq]
  exact o.unit_diff s hk

/-- Splitting over a base where the polynomial splits. -/
lemma bijective_pi [Algebra R S] (o : Orders q (algebraMap R S) x) (h : ofDeg q n)
    (s : q.Separable) (b : S →ₐ[R] (Equiv.Perm (Fin n) → R))
    (eq : ∀ e i, b (x i) e = b (x (e i)) 1) :
    Bijective b := by
  have sur : Surjective b := surj_of_interpolating b fun i j ne ↦ by
    obtain ⟨k,hk⟩ : ∃ k, i k ≠ j k := not_forall.mp fun z ↦ ne (Equiv.ext z)
    refine ⟨x k,?_⟩
    rw [eq i,eq j]
    simpa using (o.unit_diff s hk).map ((Pi.evalRingHom _ (1 : Equiv.Perm (Fin n))).comp
      b.toRingHom)
  obtain ⟨a⟩ := o.basis h
  have := Module.Free.of_basis a
  have := Module.Finite.of_basis a
  have inj := Module.End.injective_of_surjective R S
    (f := a.equivFun.symm.toLinearMap.comp b.toLinearMap) (a.equivFun.symm.surjective.comp sur)
  exact ⟨fun _ _ e ↦ inj (congrArg a.equivFun.symm e), sur⟩

end Orders

open CategoryTheory

variable {D : PolynomialModel R p} {q : D.A[X]}

lemma exists_splitter (h : ofDeg q n) (s : GSep p q) : Nonempty (Splitter D q n) := by
  obtain ⟨A,_,f,x,-,o⟩ := existsOrders h
  let := f.toAlgebra
  let := (f.comp (algebraMap R D.A)).toAlgebra
  have : IsScalarTower R D.A A := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.FinitePresentation D.A A := o.fp h
  let E := over D A (o.ge h s).1
  let a : E ⟶ D := hom (IsScalarTower.toAlgHom R D.A A)
  choose b bf bx using o.perm
  exact ⟨h,s,E,a,x,o,(fun e ↦ lifted a a _ (bf e)),
    fun e ↦ hom_ext_ring (bf e), bx⟩

namespace Splitter

variable (w : Splitter D q n)

lemma finite : w.f.rh.Finite := w.orders.finite w.deg

lemma ge : GE p w.f.rh := w.orders.ge w.deg w.sep

lemma injective : Injective w.f.rh := w.orders.injective w.deg

lemma perm_one : w.perm 1 = 𝟙 _ :=
  hom_ext_ring (w.orders.uniq (congrArg Hom.rh (w.over _)) (w.eqn _))

lemma perm_mul (i j : Equiv.Perm (Fin n)) :
    w.perm (i * j) = w.perm i ≫ w.perm j := by
  have e : w.perm (i * j) ≫ w.f = (w.perm i ≫ w.perm j) ≫ w.f := by simp [w.over]
  refine hom_ext_ring (w.orders.uniq (congrArg Hom.rh e) ?_)
  rw [w.eqn]
  change _ = (w.perm i).rh ∘ (w.perm j).rh ∘ w.z
  rw [w.eqn,← Function.comp_assoc,w.eqn]
  rfl

lemma pb {D' : PolynomialModel R p} (f : D' ⟶ D) (w' : Splitter D' (q.map f.rh) n) :
    ∃ b : w'.E ⟶ w.E, PB w.f f b w'.f ∧ b.rh ∘ w.z = w'.z ∧
      ∀ e, b ≫ w.perm e = w'.perm e ≫ b := by
  obtain ⟨b,eb,ex⟩ := w.orders.lift (w'.f.rh.comp f.rh) w'.z (by
    rw [← map_map]; exact w'.orders.fac)
  let a := lifted w.f (w'.f ≫ f) b eb
  have pa : PB w.f f a w'.f := w.orders.rsq (ex.symm ▸ w'.orders) eb
  refine ⟨a,pa,ex,fun e ↦ ?_⟩
  have sq : (a ≫ w.perm e) ≫ w.f = (w'.perm e ≫ a) ≫ w.f := by
    rw [Category.assoc,w.over,Category.assoc,pa.w,← Category.assoc,w'.over]
  refine hom_ext_ring (w.orders.uniq (congrArg Hom.rh sq) ?_)
  change b ∘ (w.perm e).rh ∘ w.z = (w'.perm e).rh ∘ b ∘ w.z
  rw [w.eqn,← Function.comp_assoc,ex,w'.eqn]

end Splitter

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel
