module

public import OAI.NumberTheory.Langlands.Hyper.Post
public import OAI.NumberTheory.Langlands.Hyper.Sub
public import OAI.NumberTheory.Langlands.Hyper.Mark

/-!
# Internal gradings

Eigenspace in H = H of piece, without assumptions of finite grade support.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C} {L : Sys k C}
  {V W : Coeff k C}

/-- An internal grading. -/
structure Internal (V : Coeff k C) where
  gr (X) : Grade k (V.obj X)
  res {X Y} (u : X ⟶ Y) : (gr Y).Degree (gr X) 0 (V.res u)
  spin (X s) : (gr X).Degree (gr X) 0 ((V.dg X).scale s)
  d (X) : (gr X).Degree (gr X) 0 (V.dg X).d

namespace Internal

variable (a : Internal V)

/-- Internal grade piece as a subcomplex. -/
abbrev piece (i : ℤ) : Subcomplex V where
  s X := (a.gr X).piece i
  res u _ hx := (a.res u).pres hx
  scale X s _ hx := (a.spin X s).pres hx
  d X _ hx := (a.d X).pres hx

def act (t : kˣ) : Cycle V V 0 :=
  .mk (fun X => (a.gr X).scale t)
    (fun u x => ((a.res u).eq t x).symm)
    (fun X => Grade.degree_zero_iff.mpr fun s x => ((a.spin X s).eq t x).symm)
    (fun X x => ((a.d X).eq t x).symm)

lemma act_app (t X) : (a.act t).app X = (a.gr X).scale t := rfl

/-- Internal eigencondition on H. -/
def Weight (i) := Hyper.Weight (fun t => H.post (J := J) (L := L) (a.act t)) i

/-- Degree equals internal weight (condition works also for mixtures). -/
def Diag (x : H J L V) : Prop :=
  ∀ t, H.post (a.act t) x = (H.gr J L V).scale t x

lemma diag_iff {i x} (hx : (H.gr J L V).Homog i x) : a.Diag x ↔ a.Weight i x :=
  forall_congr' fun _ => by rw [hx]

/-- Map of internally graded coefficients. -/
def Pres (b : Internal W) {m} (f : Cycle V W m) : Prop :=
  ∀ X, (a.gr X).Degree (b.gr X) 0 (f.app X)

variable {a} {b : Internal W} {m : ℤ} {f : Cycle V W m}

lemma Pres.comm (hf : a.Pres b f) (t) (x : H J L V) :
    H.post (b.act t) (H.post f x) = H.post f (H.post (a.act t) x) := by
  rw [H.post_post,H.post_post]
  refine LinearMap.congr_fun (H.post_congr (add_comm ..) ?_) _
  exact fun X x => (hf X).eq t x

lemma Pres.weight (hf : a.Pres b f) {i} {x : H J L V} (hx : a.Weight i x) :
    b.Weight i (H.post f x) :=
  fun _ => by rw [hf.comm,hx,map_smul]

lemma Pres.diag {f : Cycle V W 0} (hf : a.Pres b f) {x : H J L V} (hx : a.Diag x) :
    b.Diag (H.post f x) :=
  fun _ => by rw [hf.comm,hx,(H.degree_post f).eq]

variable [CharZero k] (a)

def proj (i : ℤ) : Cycle V V 0 :=
  .mk (fun X => (a.gr X).proj i)
    (fun u x => ((a.res u).proj_zero i x).symm)
    (fun X => Grade.degree_zero_iff.mpr fun s x => ((a.spin X s).proj_zero i x).symm)
    (fun X x => ((a.d X).proj_zero i x).symm)

def project (i) :=
  (a.piece i).lift (a.proj i) fun X => (a.gr X).homog_proj i

lemma project_incl (i) (x : H J L (a.piece i).coeff) :
    H.post (a.project i) (H.post (a.piece i).incl x) = x := by
  rw [H.post_post]
  refine Eq.trans ?_ (H.post_id _)
  refine LinearMap.congr_fun (H.post_congr rfl ?_) _
  intro X y
  exact Subtype.ext ((a.gr X).mem_piece.mp y.prop).proj_self

lemma injective_incl (i) :
    Function.Injective (H.post (J := J) (L := L) (a.piece i).incl) :=
  Function.LeftInverse.injective (a.project_incl _)

lemma incl_project (i) (x : H J L V) :
    H.post (a.piece i).incl (H.post (a.project i) x) = H.post (a.proj i) x := by
  rw [H.post_post]
  rfl

lemma weight_incl (i) (x : H J L (a.piece i).coeff) :
    a.Weight i (H.post (a.piece i).incl x) := by
  intro t
  rw [H.post_post,← LinearMap.smul_apply,← H.post_smul]
  refine LinearMap.congr_fun (H.post_congr rfl ?_) _
  intro X y
  exact y.prop t

def mark (c : ℤ → k) : Cycle V V 0 :=
  .mk (fun X => (a.gr X).mark c)
    (fun u x => ((a.res u).mark c x).symm)
    (fun X => Grade.degree_zero_iff.mpr fun s x => ((a.spin X s).mark c x).symm)
    (fun X x => ((a.d X).mark c x).symm)

variable {a}

/-- On the complementary summands, `act 2 - 2^i` has an inverse, so detecting
the eigenspace needs no finiteness property of cohomology. -/
lemma Weight.proj {i} {x : H J L V} (hx : a.Weight i x) : H.post (a.proj i) x = x := by
  let t : kˣ := Units.mk0 2 (by norm_num)
  let c (j : ℤ) := ((t:k)^j - (t:k)^i)⁻¹
  have he : a.proj i + (a.mark c).pre (a.act t) =
      Cycle.id V + (t:k)^i • a.mark c := by
    refine Cycle.ext fun X y => ?_
    induction y using (a.gr X).induction with
    | add _ _ hx hy => rw [map_add,map_add,hx,hy]
    | homog j y hy =>
      change (a.gr X).proj i y + (a.gr X).mark c ((a.gr X).scale t y) =
        y + (t:k)^i • (a.gr X).mark c y
      rw [hy.proj_eq,hy,map_smul]
      split
      · subst j; rfl
      · next hij =>
          have : (t:k)^j - (t:k)^i ≠ 0 :=
            sub_ne_zero.mpr (Grade.pow_injective.ne (Ne.symm hij))
          rw [zero_add,← sub_eq_iff_eq_add,← sub_smul,hy.mark]
          exact smul_inv_smul₀ this y
  have hd := congrArg (fun f => H.post f x) he
  rw [H.post_add,H.post_add,LinearMap.add_apply,LinearMap.add_apply,H.post_smul,
    LinearMap.smul_apply,H.post_id] at hd
  change _ + H.post ((a.mark c).comp (a.act t)) x = _ at hd
  rwa [← H.post_post (a.mark c) (a.act t),hx,map_smul,add_left_inj] at hd

lemma weight_iff {i} {x : H J L V} :
    a.Weight i x ↔ ∃ y, H.post (a.piece i).incl y = x :=
  ⟨fun hx => ⟨_, (a.incl_project i x).trans hx.proj⟩,
    by rintro ⟨y,rfl⟩; exact a.weight_incl i y⟩

/-- Degree-matched image of a piece in cohomology. -/
theorem diag_piece_iff {i} {x : H J L V} :
    (a.Diag x ∧ (H.gr J L V).Homog i x) ↔
      ∃ y, (H.gr J L (a.piece i).coeff).Homog i y ∧ H.post (a.piece i).incl y = x := by
  constructor
  · rintro ⟨hd,hx⟩
    refine ⟨_, (H.degree_post (a.project i)).pres hx, ?_⟩
    rw [incl_project, ((a.diag_iff hx).mp hd).proj]
  · rintro ⟨y,hy,rfl⟩
    have hx := (H.degree_post (a.piece i).incl).pres hy
    exact ⟨(a.diag_iff hx).mpr (a.weight_incl i y),hx⟩

variable {D : Type 1} [SmallCategory D] {K : GrothendieckTopology D} {F : D ⥤ C}

abbrev pull (F : D ⥤ C) (a : Internal V) : Internal (V.pull F) where
  gr X := a.gr (F.obj X)
  res u := a.res (F.map u)
  spin _ := a.spin _
  d _ := a.d _

variable (h : Lifts F K J)

omit [CharZero k] in
lemma Weight.pull {x : H J L V} {i} (hx : a.Weight i x) :
    (a.pull F).Weight i (H.pull h x) := by
  intro t
  exact (H.pull_post h (a.act t) x).symm.trans (by rw [hx,map_smul])

omit [CharZero k] in
lemma Diag.pull {x : H J L V} (hx : a.Diag x) :
    (a.pull F).Diag (H.pull h x) := by
  intro t
  exact (H.pull_post h (a.act t) x).symm.trans (by rw [hx,(H.degree_pull h).eq])

end Internal

variable {S : CDGA k C}

/-- Internal grading preserving multiplication. -/
structure InternalAlg (S : CDGA k C) extends Internal S.coeff where
  one (t X) : (gr X).scale t 1 = 1
  mul (t X x y) : (gr X).scale t (x*y) = (gr X).scale t x * (gr X).scale t y

namespace InternalAlg

variable (a : InternalAlg S)

def actAlg (t : kˣ) : S.Hom S where
  app X :=
    { toAlgHom := AlgHom.ofLinearMap _ (a.one t X) (a.mul t X)
      degree := (a.act t).degree X
      commute' := (a.act t).comm X }
  natural u x := (a.act t).natural u x

variable [CharZero k]

/-- Condition for RingH. -/
abbrev Diag (x : RingH J S) : Prop :=
  ∀ t, RingH.post (a.actAlg t) x = (RingH.signed J S).scale t x

lemma diag_ofH {x : AbsH J S.coeff} :
    a.Diag (RingH.ofH x) ↔ a.toInternal.Diag x := Iff.rfl

variable (J)

/-- Diagonal of hypercohomology. -/
def diagonal : Subalgebra k (RingH J S) where
  carrier := {x | a.Diag x}
  zero_mem' _ := by simp
  one_mem' _ := by simp
  algebraMap_mem' r t := by simp [Algebra.algebraMap_eq_smul_one]
  add_mem' hx hy t := by rw [map_add,map_add,hx t,hy t]
  mul_mem' hx hy t := by rw [map_mul,(RingH.signed J S).mult,hx t,hy t]

lemma stable s : ∀ x ∈ a.diagonal J, (RingH.signed J S).scale s x ∈ a.diagonal J :=
  fun _ hx t => by
    rw [← Signed.Hom.scale,hx t,← Grade.scale_mul,← Grade.scale_mul,mul_comm]

/-- Thus truly a direct sum of graded pieces; `diag_piece_iff` describes
each as the degree-matched piece of H with single internal grade coefficients. -/
abbrev signed : Signed k (a.diagonal J) :=
  (RingH.signed J S).sub _ (a.stable J)

abbrev incl : (a.signed J).Hom (RingH.signed J S) :=
  (RingH.signed J S).incl ..

end InternalAlg
end OAI.NumberTheory.Langlands.Hyper
