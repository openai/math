module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.AdicEvaluation
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Torsor
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower.Exact

/-!
# Adic transfer over a torsor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
open _root_.CategoryTheory AlgebraicGeometry.Langlands.EtaleTheory AG Space

namespace Move
open Site

variable {X Y : Spc} {ℓ : ℕ} {A B C : Adic ℓ etale X}

private lemma lift {f : A.Hom B} (hf : f.Injective) (g : C.Hom B)
    (h : ∀ n p x, (g.app n).pt p x ∈ Set.range ((f.app n).pt p)) :
    ∃ r : C.Hom A, f.comp r = g := by
  choose r e using fun n => (hf n).lift (g.app n) (h n)
  have eq (n p x) : (f.app n).pt p ((r n).pt p x) = (g.app n).pt p x :=
    congrArg (fun a => a.pt p x) (e n)
  refine ⟨⟨r,?_⟩, Adic.Hom.ext (funext e)⟩
  intro n
  ext p x
  apply hf n p
  simp only [Sh.Hom.comp_pt, AddMonoidHom.comp_apply, ← f.comm_pt, eq]
  exact g.comm_pt ..

variable (ℓ) {π : Y ⟶ X}
local notation "𝟏" => Adic.unit ℓ etale
local notation "D" => Adic.image (𝟏 Y) π 0

def enter (π : Y ⟶ X) : (𝟏 X).Hom ((𝟏 Y).image π 0) :=
  (𝟏 X).adjoint π (𝟏 Y).id

lemma enter_ev : (over (enter ℓ π)).comp (ev (𝟏 Y) π) = unit ℓ etale π :=
  congrArg (Move.mk π) ((𝟏 X).review_adjoint π _)

lemma act_enter (g : Y ⟶ Y) (w : g ≫ π = π) :
    (act ℓ etale π g w).comp (enter ℓ π) = enter ℓ π := by
  apply ev_inj
  rw [enter_ev]
  change ((over (enter ℓ π)).comp (over (act ℓ etale π g w))).comp _ = _
  rw [assoc, act_ev, ← assoc, enter_ev, unit_comp, w]

local notation "evs" n:arg q:arg => Sh.reviews (Adic.obj (𝟏 Y) n) π q

lemma enter_reviews (n q x) (s : q.Lifts π) :
    (evs n q) (((enter ℓ π).app n).pt q x) s = x := by
  rcases s with ⟨t,rfl⟩
  exact stalk_congr (enter_ev ℓ) n t (ea := rfl) (eb := rfl) x

lemma act_reviews (g : Y ⟶ Y) (w : g ≫ π = π) (n q x)
    (s v : q.Lifts π) (e : s.val.map g = v.val) :
    (evs n q) (((act ℓ etale π g w).app n).pt q x) s = (evs n q) x v := by
  rcases s with ⟨t,rfl⟩
  rcases v with ⟨u,h⟩
  change _ = u at e
  subst u
  exact stalk_congr (act_ev ℓ etale π g w) n t (ea := rfl) (eb := h) x

variable {G : Type} {r : G → (Y ⟶ Y)}

lemma exists_lift (f : FiberLaw π r) (q : etale.Pt X) :
    Nonempty (q.Lifts π) := by
  obtain ⟨y,h⟩ := f.lift (K := q.probe.carrier) q.x
  exact ⟨q.fromLift π ⟨y,h⟩⟩


lemma transitive (f : FiberLaw π r) (q : etale.Pt X) (s v : q.Lifts π) :
    ∃ g, s.val.map (r g) = v.val := by
  obtain ⟨⟨y,hy⟩,rfl⟩ := (q.bijective_fromLift π).2 s
  obtain ⟨⟨z,hz⟩,rfl⟩ := (q.bijective_fromLift π).2 v
  obtain ⟨g,h,-⟩ := f.transport (K := q.probe.carrier) y z (hy.trans hz.symm)
  exact ⟨g, congrArg (Pt.mk q.probe) h⟩

lemma enter_injective (f : FiberLaw π r) : (enter ℓ π).Injective := by
  intro n q x y e
  obtain ⟨s⟩ := exists_lift f q
  rw [← enter_reviews ℓ n q x s, e, enter_reviews]

variable (w : ∀ g, r g ≫ π = π) [IntegralBC] [IsScheme X]
local notation "A'" g:arg => act ℓ etale π (r g) (w g)

lemma hit (f : FiberLaw π r) (h : FiniteMap π) (n q)
    (x : ((D).obj n).pt q) (hx : ∀ g, ((A' g).app n).pt q x = x) :
    x ∈ Set.range (((enter ℓ π).app n).pt q) := by
  obtain ⟨s⟩ := exists_lift f q
  refine ⟨(evs n q) x s, (IntegralBC.reviews_finite h ((𝟏 Y).obj n) q).1 ?_⟩
  funext v
  rw [enter_reviews]
  obtain ⟨g,e⟩ := transitive f q s v
  rw [← act_reviews ℓ _ (w g) n _ _ _ v e, hx]


omit [IntegralBC] [IsScheme X] in
private def atPt (n q) (x : (A.obj n).pt q) : A.Hom B →+ (B.obj n).pt q :=
  ⟨⟨fun a => (a.app n).pt q x, rfl⟩, fun _ _ => rfl⟩

variable [Group G] [Fintype G] (mul : ∀ g h, r (g*h) = r g ≫ r h)


omit [IntegralBC] [IsScheme X] in
private lemma transfer_aux (a : G → B.Hom B) (m : ∀ g k, (a g).comp (a k) = a (g*k))
    {i : A.Hom B} (hi : i.Injective) (s : ∀ g, (a g).comp i = i)
    (t : ∀ n q x, (∀ g, ((a g).app n).pt q x = x) → x ∈ Set.range ((i.app n).pt q)) :
    ∃ v : B.Hom A, i.comp v = ∑ g, a g ∧ v.comp i = Fintype.card G • A.id := by
  obtain ⟨v,e⟩ := lift hi (∑ g, a g) (by
    intro n q x
    apply t
    intro g
    let z := atPt ℓ (A := B) (B := B) n q x
    change ((a g).app n).pt q (z (∑ g, a g)) = z (∑ g, a g)
    rw [map_sum,map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun k => congrArg z (m g k)))
  refine ⟨v,e,?_⟩
  ext n q x
  apply hi n q
  let y := (i.app n).pt q x
  change atPt ℓ n q y (i.comp v) =
    (i.app n).pt q (atPt ℓ n q x (Fintype.card G • A.id))
  rw [e,map_sum,map_nsmul,map_nsmul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun g _ => congrArg (atPt ℓ n q x) (s g)


include mul in
lemma transfer (f : FiberLaw π r) (h : FiniteMap π) :
    ∃ t : (D).Hom (𝟏 X),
      (enter ℓ π).comp t = ∑ g, A' g ∧
      t.comp (enter ℓ π) = Fintype.card G • (𝟏 X).id := by
  refine transfer_aux ℓ (fun g => A' g) ?_ (enter_injective ℓ f)
    (fun g => act_enter ℓ _ (w g)) (hit ℓ w f h)
  intro g k
  rw [← act_comp]
  exact (show ∀ g g' : Y ⟶ Y, g = g' → ∀ w w',
      act ℓ etale π g w = act ℓ etale π g' w'
    from by rintro _ _ rfl _ _; rfl)
    _ _ (mul g k).symm _ _


end Move

section
variable {K : Type*} [Field K] {V W V' W' : Type*}
  [AddCommGroup V] [AddCommGroup W] [AddCommGroup V'] [AddCommGroup W']
  [Module K V] [Module K W] [Module K V'] [Module K W']
  {I : Type*} [Fintype I]

def Transfer (p : V →ₗ[K] W) (a : I → W →ₗ[K] W) : Prop :=
  ∃ t : W →ₗ[K] V, p.comp t = ∑ i, a i ∧ t.comp p = Fintype.card I • LinearMap.id

variable {p : V →ₗ[K] W} {a : I → W →ₗ[K] W}

lemma Transfer.change (h : Transfer p a) (e : V ≃ₗ[K] V') (f : W ≃ₗ[K] W')
    {q : V' →ₗ[K] W'} {b : I → W' →ₗ[K] W'}
    (hp : ∀ x, f (p x) = q (e x)) (ha : ∀ i x, f (a i x) = b i (f x)) :
    Transfer q b := by
  obtain ⟨t, ht, ht'⟩ := h
  refine ⟨e.toLinearMap.comp (t.comp f.symm.toLinearMap), ?_, ?_⟩
  · ext y
    obtain ⟨x,rfl⟩ := f.surjective y
    change q (e (t (f.symm _))) = _
    rw [f.symm_apply_apply, ← hp, ← LinearMap.comp_apply, ht, LinearMap.sum_apply, map_sum]
    simp_rw [ha]
    rw [LinearMap.sum_apply]
  · ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    change e (t (f.symm (q _))) = _
    rw [← hp,f.symm_apply_apply, ← LinearMap.comp_apply, ht']
    exact map_nsmul e _ _


lemma Transfer.baseChange (h : Transfer p a) (L : Type*) [Field L] [Algebra K L] :
    Transfer (p.baseChange L) (fun i => (a i).baseChange L) := by
  obtain ⟨t,ht,ht'⟩ := h
  refine ⟨t.baseChange L, ?_, ?_⟩
  · rw [← LinearMap.baseChange_comp,ht]
    exact map_sum (LinearMap.baseChangeHom K L W W) a Finset.univ
  · rw [← LinearMap.baseChange_comp,ht', ← LinearMap.baseChange_id]
    exact map_nsmul (LinearMap.baseChangeHom K L V V) _ _

lemma Transfer.injective [Nonempty I] [CharZero K] (h : Transfer p a) :
    Function.Injective p := by
  obtain ⟨t,-,ht⟩ := h
  intro x y e
  replace e : t.comp p x = t.comp p y := congrArg t e
  rw [ht] at e
  change Fintype.card I • x = Fintype.card I • y at e
  rw [← Nat.cast_smul_eq_nsmul K, ← Nat.cast_smul_eq_nsmul K] at e
  exact smul_right_injective _ (by exact_mod_cast Fintype.card_ne_zero) e

end


namespace Move

variable {X Y : Spc} {ℓ : ℕ} [Fact ℓ.Prime] {A B : Adic ℓ etale X} (m : ℕ)

private def qadd : A.Hom B →+ ((A.H m).Q →ₗ[ℚ_[ℓ]] (B.H m).Q) :=
  { toFun a := (a.H m).Q
    map_zero' := by rw [Adic.Hom.zero_H, Tower.Hom.zero_Q]
    map_add' _ _ := by rw [Adic.Hom.add_H, Tower.Hom.add_Q] }

private lemma transfer_q_aux {I : Type} [Fintype I] (i : A.Hom B) (r : I → B.Hom B)
    (h : ∃ t : B.Hom A, i.comp t = ∑ g, r g ∧ t.comp i = Fintype.card I • A.id) :
    Transfer (i.H m).Q (fun g => ((r g).H m).Q) := by
  obtain ⟨t,ht,ht'⟩ := h
  refine ⟨(t.H m).Q, ?_, ?_⟩
  · rw [← Tower.Hom.comp_Q, ← Adic.Hom.comp_H, ht]
    exact map_sum (qadd m) r Finset.univ
  · rw [← Tower.Hom.comp_Q, ← Adic.Hom.comp_H, ht',
      ← Tower.id_Q, ← Adic.id_H]
    exact map_nsmul (qadd m) _ _

variable (ℓ) [IsScheme X] [IntegralBC] {π : Y ⟶ X}
local notation "𝟏" => Adic.unit ℓ etale

omit [Fact ℓ.Prime] [IsScheme X] [IntegralBC] in
lemma unit_H (u : Y ⟶ X) : (unit ℓ etale u).H m = (𝟏 X).pullH u m := H_cart _ _ _

lemma evQ (h : FiniteMap π) :
    Function.Bijective ((ev (𝟏 Y) π).H m).Q := by
  apply Tower.Hom.Bijective.Q
  apply Adic.AcyclicAdjoint.H
  intro n
  refine ⟨?_, IntegralBC.higher h.integralMap _⟩

  let D := (𝟏 Y).image π 0
  have e : D.adjoint π ((𝟏 Y).review π) = D.id := D.adjoint_of_review π D.id
  change ((D.adjoint π ((𝟏 Y).review π)).app n).Bijective
  rw [e]
  exact fun _ => Function.bijective_id

set_option backward.isDefEq.respectTransparency.types false in
lemma transfer_q {G : Type} [Group G] [Fintype G] (r : G → (Y ⟶ Y))
    (w : ∀ g, r g ≫ π = π) (mul : ∀ g k, r (g*k) = r g ≫ r k)
    (f : FiberLaw π r) (h : FiniteMap π) :
    Transfer ((𝟏 X).pullH π m).Q (fun g => ((𝟏 Y).pullH (r g) m).Q) := by
  refine (transfer_q_aux m _ _ (transfer ℓ w mul f h)).change (.refl _ _)
    (.ofBijective _ (evQ ℓ m h)) ?_ ?_
  · intro x
    have e := congrArg (fun a => (a.H m).Q) (enter_ev (π := π) ℓ)
    simp only [H_comp, H_over, unit_H, Tower.Hom.comp_Q] at e
    exact DFunLike.congr_fun e x
  · intro g x
    have e := congrArg (fun a => (a.H m).Q) (act_ev ℓ etale π _ (w g))
    simp only [H_comp, H_over, unit_H, Tower.Hom.comp_Q] at e
    exact DFunLike.congr_fun e x

end Move
end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
