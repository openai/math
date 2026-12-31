module

public import OAI.NumberTheory.Langlands.Hyper.Transverse
public import OAI.NumberTheory.Langlands.Hyper.Poly

/-!
# Connecting classes in exterior coefficients

Proof of the abstract polynomial retraction, via column splitting.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] [CharZero k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C}
  {L : Type} [AddCommGroup L] [Module k L] {T : Trial k C L}
  {Q F : Type} [AddCommGroup Q] [Module k Q] [AddCommGroup F] [Module k F]
  {P : Family k Q F L}
  {A B : Type} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {a : Signed k A} {b : Signed k B}
  (r : Attach a.dga P.gr) {W : Submodule k L}

abbrev scalar (k : Type) [Field k] : Signed k k where
  toGrade := .pure k k 0
  homog_one := Grade.homog_pure
  mult t x y := by simp
  comm _ _ := by simp [Grade.bend,mul_comm]

def Signed.ofScalar {A : Type*} [Ring A] [Algebra k A] (a : Signed k A) : (scalar k).Hom a where
  toAlgHom := Algebra.ofId ..
  degree := Grade.degree_zero_iff.mpr fun t x => by
    change a.scale _ (algebraMap k A _) = algebraMap k A ((Grade.pure ..).scale _ _)
    simp [Algebra.algebraMap_eq_smul_one]

namespace Sys

variable (M : Sys k C)

/-- Exterior coefficient algebra, with generators placed in degree one.
We take the graded universal property as definition of exterior algebra here.
-/
abbrev wedgeTower : Tower (scalar k).dga C where
  gen := { toSys := M, gr := fun _ => .pure _ _ 1,
           degree := fun _ => Grade.degree_zero_iff.mpr
             (fun _ _ => by rw [Grade.pure_scale,Grade.pure_scale,map_smul]) }
  rel _ := ⟨0,Grade.degree_zero,fun _ => rfl⟩
  move _ := .id _
  move_id _ _ := rfl
  move_comp _ _ _ := rfl
  compatible _ _ := rfl

abbrev wedge := M.wedgeTower.V

def wedgeGen : Cycle (M.single 0) M.wedge.coeff 1 :=
  .mk (fun X => Free.gen (scalar k) (.pure k (M.obj X) 1))
    (fun u x => M.wedgeTower.res_gen u x)
    (fun X t x => by
      rw [M.homog_single,zpow_zero,one_smul]
      exact (Free.degree_gen _ _).pres Grade.homog_pure t)
    (fun X x => by
      rw [M.d_single,LinearMap.zero_apply,map_zero]
      refine ((M.wedgeTower.rel X).d_gen x).trans ?_
      exact map_zero (Free.base _ _))

variable {M} {V : CDGA k C} (e : Cycle (M.single 0) V.coeff 1)

omit [CharZero k] in
lemma degree_one (X) :
    (Grade.pure k (M.obj X) 1).Degree (V.str X).toGrade 0 (e.app X) :=
  Grade.degree_zero_iff.mpr fun t x => by
    change (V.coeff.dg X).scale _ _ = _
    rw [e.degree,M.homog_single,zpow_zero,one_smul,Grade.pure_scale,map_smul]

def scalarMap (D : Type*) [Ring D] [Algebra k D] (d : DGA k D) :
    (scalar k).dga.Hom d where
  toHom := d.ofScalar
  commute' c := by
    change d.d (algebraMap k D c) = algebraMap k D 0
    rw [Algebra.algebraMap_eq_smul_one,map_smul,d.d_one,smul_zero,map_zero]

def wedgeMap (X) : (M.wedge.str X).Hom (V.str X) :=
  (M.wedgeTower.rel X).lift (scalarMap _ _) _ (degree_one e X) fun x => by
    change (V.coeff.dg X).d _ = algebraMap k _ 0
    rw [e.comm]
    simp

lemma wedgeMap_gen (X x) : wedgeMap e X (Free.gen _ _ x) = e.app X x := by
  rw [wedgeMap,Attach.lift_gen]

lemma wedgeMap_base (X x) : wedgeMap e X (Free.base _ _ x) = algebraMap k _ x := by
  rw [wedgeMap,Attach.lift_base]; rfl

def wedgeLift : M.wedge.Hom V where
  app := wedgeMap e
  natural {X Y} u x := by
    induction x using Free.induction (scalar k) (.pure k (M.obj Y) 1) with
    | base =>
      rw [wedgeMap_base,M.wedgeTower.res_base,wedgeMap_base]
      exact (V.res u).commutes _
    | gen =>
      rw [wedgeMap_gen,M.wedgeTower.res_gen,wedgeMap_gen]
      exact e.natural u _
    | add _ _ hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
    | mul _ _ hx hy => rw [map_mul,map_mul,map_mul,map_mul,hx,hy]

variable (M)

def put : HOne J M →ₗ[k] RingH J M.wedge :=
  RingH.ofH.toLinearMap ∘ₗ H.post M.wedgeGen ∘ₗ Submodule.subtype _

lemma homog_put (x : HOne J M) : (RingH.signed J _).Homog 2 (M.put x) :=
  (H.degree_post _).homog x.prop

variable {M}

lemma wedgeLift_put (x : HOne J M) :
    RingH.post (wedgeLift e) (M.put x) = RingH.ofH (H.post e x.val) := by
  change RingH.post _ (RingH.ofH (H.post M.wedgeGen x.val)) = _
  rw [RingH.post_ofH,H.post_post]
  exact congrArg _ (LinearMap.congr_fun (H.post_congr rfl (wedgeMap_gen e)) _)

end Sys

namespace Trial.Good

variable (t : T.Good J) (L) (k)

abbrev standard : Family k L k L where
  gr := .pure _ _ 1
  args := .pure _ _ 1
  b := (LinearMap.lsmul k L).flip
  balance c x f := by
    change f • ((c:k) ^ (1:ℤ) • x) = ((c:k) ^ (1:ℤ) • f) • x
    rw [smul_eq_mul,mul_smul,smul_comm]

abbrev slot : (standard k L).Slot 1 := ⟨.id,fun _ _ => rfl⟩

variable {k} {L}

lemma eval_wedge [SplitResult] (h : T.Detected J W) (hb : b.From 0)
    (y : L →ₗ[k] B) (hy : ∀ x, b.Homog 2 (y x)) (hw : ∀ x ∈ W, y x = 0) :
    ∃ f : (RingH.signed J T.A.wedge).Hom b, ∀ l, f (T.A.put (t.boundary l)) = y l := by
  let p := standard k L
  let s := slot k L
  have hd : p.gr.Degree b.toGrade 1 (-y) := by
    intro c x
    change b.scale _ (-y x) = _ • - y ((c:k) ^ (1:ℤ) • x)
    rw [map_neg,hy,map_smul,smul_neg,show (2:ℤ) = 1+1 from rfl,
      zpow_add₀ c.ne_zero,mul_smul]
  let d : Attach b.dga p.gr := ⟨-y,hd,fun _ => rfl⟩
  have hz : ∀ l ∈ p.ker W, d.d l = 0 := by
    intro l hl
    have : (1:k) • l ∈ W := hl 1
    rw [one_smul] at this
    change -y l = _
    rw [hw _ this,neg_zero]
  obtain ⟨g,hg⟩ := p.extend_eval d h hb (Grade.from_pure _) (.id _) hz
  refine ⟨g.comp (RingH.post (Sys.wedgeLift (s.entry T d))), fun l => ?_⟩
  rw [Signed.Hom.comp_apply,Sys.wedgeLift_put,← Family.Slot.mark_apply]
  have he : ∀ φ, p.b l φ = s.t φ • l := fun _ => rfl
  rw [s.mark_eq d t he Grade.homog_pure,map_neg,hg]
  exact neg_neg _

variable (solve : T.Solve W)

include solve in
def quotientBoundary : (L ⧸ W) →ₗ[k] HOne J T.A :=
  W.liftQ t.boundary (fun x hx => t.boundary_zero solve ⟨x,hx⟩)

include solve in
/-- Polynomial map via reduced connecting classes. -/
def poly : (Poly.signed (scalar k) (L ⧸ W)).Hom (RingH.signed J T.A.wedge) :=
  Poly.lift (Signed.ofScalar _) (T.A.put ∘ₗ t.quotientBoundary solve)
    (fun _ => T.A.homog_put _)

lemma poly_C (c) :
    t.poly solve (Poly.C (scalar k) _ c) = algebraMap k _ c :=
  (Poly.lift_C _ _ _ _)

lemma poly_X (l) :
    t.poly solve (Poly.X (scalar k) (W.mkQ l)) = T.A.put (t.boundary l) :=
  (Poly.lift_X _ _ _ _)

variable [SplitResult] (h : T.Detected J W)
include h

/-- Polynomial retraction. -/
theorem polynomial :
    ∃ f : (RingH.signed J T.A.wedge).Hom (Poly.signed (scalar k) (L ⧸ W)),
      Function.LeftInverse f (t.poly solve) := by
  obtain ⟨f,hf⟩ := t.eval_wedge h (Poly.from_zero (scalar k) (L ⧸ W) (Grade.from_pure _))
    (Poly.X _ ∘ₗ W.mkQ) (fun _ => Poly.homog _ _)
    (fun x hx => by rw [LinearMap.comp_apply,
      show W.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero W).mpr hx,map_zero])
  refine ⟨f, fun x => ?_⟩
  induction x using Free.induction (scalar k) (.pure k (L ⧸ W) 2) with
  | base x =>
    change f (t.poly solve (Poly.C _ _ x)) = Poly.C _ _ x
    rw [poly_C]
    exact (f.commutes x).trans ((Poly.C (scalar k) _).commutes x).symm
  | gen x =>
    obtain ⟨x,rfl⟩ := W.mkQ_surjective x
    change f (t.poly solve (Poly.X _ _)) = _
    rw [poly_X,hf]
    rfl
  | add _ _ hx hy => rw [map_add,map_add,hx,hy]
  | mul _ _ hx hy => rw [map_mul,map_mul,hx,hy]

omit [CharZero k] [SplitResult] h in
lemma mkQ_ne {x : L} (hx : x ∉ W) : W.mkQ x ≠ 0 :=
  mt (Submodule.Quotient.mk_eq_zero W).mp hx

include solve
lemma mul_ne {x y} (hx : x ∉ W) (hy : y ∉ W) :
    T.A.put (t.boundary x) * T.A.put (t.boundary y) ≠ 0 := by
  obtain ⟨_,hf⟩ := t.polynomial solve h
  rw [← t.poly_X solve,← t.poly_X solve,← map_mul]
  exact fun e => Poly.mul_ne_zero (scalar k) (.id _ _) (mkQ_ne hx) (mkQ_ne hy)
    (hf.injective (e.trans (map_zero _).symm))

lemma zero_iff (x) : t.boundary x = 0 ↔ x ∈ W := by
  refine ⟨fun e => ?_, fun hx => t.boundary_zero solve ⟨x,hx⟩⟩
  by_contra hx
  exact t.mul_ne solve h hx hx (by rw [e,map_zero,mul_zero])

lemma quotientBoundary_injective : Function.Injective (t.quotientBoundary solve) :=
  (injective_iff_map_eq_zero _).mpr fun x => by
    obtain ⟨x,rfl⟩ := W.mkQ_surjective x
    exact fun hx => (Submodule.Quotient.mk_eq_zero W).mpr ((t.zero_iff solve h x).mp hx)

end Trial.Good
end OAI.NumberTheory.Langlands.Hyper
