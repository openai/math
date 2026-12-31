module

public import OAI.NumberTheory.Langlands.CohomDance
public import OAI.NumberTheory.Langlands.CGrade.Fixed

/-!
# Last degree sections with coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open PTensor Hyper

/-- A group acting on a model arena. -/
structure Round (Γ : Type) [Group Γ] where
  ring : Arena
  pull : Γ → ring.Hom ring
  one : pull 1 = Arena.SHom.id ring
  mul (g h) : pull (g*h) = (pull h).comp (pull g)

namespace Round

variable {Γ : Type} [Group Γ]
  (R : Round Γ) (E : Twist Γ)

abbrev act (g : Γ) := map (E.act g) (R.pull g).L
abbrev gr := R.ring.gr.twist E

/-- Invariants. -/
abbrev fixed := CGrade.fixed (R.act E)

/-- Graded invariants. -/
abbrev piece := (R.gr E).fixedPiece (R.act E)

lemma pres (g) : (R.gr E).Pres (R.gr E) (R.act E g) :=
  (R.pull g).pres.twist _

lemma act_one : R.act E 1 = .id _ _ := by
  unfold act
  rw [E.one,R.one]
  exact map_id ..

lemma act_mul (g h) : R.act E (g*h) = (R.act E h).comp (R.act E g) := by
  unfold act
  rw [E.mul,R.mul]
  exact map_comp ..

lemma injective (g) : Function.Injective (R.act E g) := by
  refine Function.LeftInverse.injective (g := R.act E g⁻¹) fun x => ?_
  rw [← ContinuousLinearMap.comp_apply, ← act_mul,mul_inv_cancel,act_one]
  rfl

lemma mem_fixed (x) :
    x ∈ R.fixed E ↔
      ∀ g l, (R.pull g) (leftSlice (l.comp (E.act g)) x) = leftSlice l x :=
  ⟨fun hx g _ => (leftSlice_map ..).symm.trans (congrArg _ (hx g)),
   fun hx g => leftSlice_ext fun l => (leftSlice_map ..).trans (hx g l)⟩

lemma homog_slice {i} (x : R.piece E i) (l) :
    R.ring.gr.Homog i (leftSlice l x.val) :=
  CGrade.homog_twist_iff.mp x.prop.1 l

lemma pull_slice {i} (x : R.piece E i) (g l) :
    R.pull g (leftSlice (l.comp (E.act g)) x.val) = leftSlice l x.val :=
  (R.mem_fixed E x.val).mp x.prop.2 g l

variable {Δ : Type} [Group Δ] (S : Round Δ) (F : Twist Δ)

/-- A map of representations, possibly changing group. -/
structure Along (i : Δ → Γ) (f : R.ring →L[ℂ] S.ring) : Prop where
  pres : R.ring.gr.Pres S.ring.gr f
  eqv (g x) : S.pull g (f x) = f (R.pull (i g) x)

namespace Along
variable {R S E F} {i : Δ → Γ} {f} (h : R.Along S i f)
  {u : E →L[ℂ] F} (e : ∀ g, (F.act g).comp u = u.comp (E.act (i g)))

include h e

lemma fixed {x} (hx : x ∈ R.fixed E) : map u f x ∈ S.fixed F := by
  rw [R.mem_fixed] at hx
  rw [S.mem_fixed]
  intro g l
  rw [leftSlice_map,leftSlice_map,h.eqv]
  have p : (l.comp (F.act g)).comp u = (l.comp u).comp (E.act (i g)) :=
    congrArg (fun v => l.comp v) (e g)
  rw [p,hx]

def mapPiece (n) : R.piece E n →L[ℂ] S.piece F n :=
  (map u f).restrict fun _ hx => ⟨(h.pres.twist u) hx.1,h.fixed e hx.2⟩

lemma mapPiece_slice (n x l) :
    leftSlice l (h.mapPiece e n x).val = f (leftSlice (l.comp u) x.val) :=
  leftSlice_map ..

end Along

def samePiece {R S : Round Γ} {f} (h : R.Along S id f) (n) :
    R.piece E n →L[ℂ] S.piece E n := h.mapPiece (u := .id _ _) (fun _ => rfl) n

lemma samePiece_slice {R S : Round Γ} {f} (h : R.Along S id f) (n x l) :
    leftSlice l (samePiece E h n x).val = f (leftSlice l x.val) :=
  h.mapPiece_slice ..

open CategoryTheory FundamentalCurve.Sites

variable {k : Type} [Field k] {D : Display k} [IsSite D] {r : Deck D Γ}
  {V : Coeff ℂ r.quot.Test} {a : Internal V}

/-- Identification of last terms on each fiber. -/
structure Key (u : a.Upper) where
  sec X : R.ring →ₗ[ℂ] V.obj X
  res {X Y} (v : X ⟶ Y) (x) : V.res v (sec Y x) = sec X (R.pull (r.tag v) x)
  high {X i x} : R.ring.gr.Homog i x → sec X x ∈ (u.last i).s X
  inj (X) : Function.Injective (sec X)
  lift {X i x} : x ∈ (u.last i).s X → ∃ y, R.ring.gr.Homog i y ∧ sec X y = x

namespace Key

variable {R} {u : a.Upper} (w : R.Key u)

def secE (X) : E ⊗π[ℂ] R.ring →ₗ[ℂ] (r.tags.coeff E V).obj X :=
  TwistBy.post (w.sec X) ∘ₗ (TwistBy.twistEquiv E _).toLinearMap

omit [IsSite D] in section

lemma high_iff (X i x) :
    x ∈ ((r.tags.upper E u).last i).s X ↔ ∀ l, x l ∈ (u.last i).s X :=
  ((TwistBy.homog E _ _ _).and (TwistBy.homog E _ _ _)).trans forall_and.symm

lemma sec_high (X) {i x} (hx : (R.gr E).Homog i x) :
    w.secE E X x ∈ ((r.tags.upper E u).last i).s X :=
  (high_iff ..).mpr fun l => w.high (CGrade.homog_twist_iff.mp hx l)

lemma surj (X i x) (hx : x ∈ ((r.tags.upper E u).last i).s X) :
    ∃ y, (R.gr E).Homog i y ∧ w.secE E X y = x := by
  obtain ⟨f,hf⟩ := (w.sec X).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (w.inj X))
  let y := (TwistBy.twistEquiv E _).symm (f.comp x)
  have p (l) : R.ring.gr.Homog i (leftSlice l y) ∧ w.sec X (leftSlice l y) = x l := by
    obtain ⟨t,ht,h⟩ := w.lift ((high_iff ..).mp hx l)
    rw [TwistBy.twistEquiv_symm, LinearMap.comp_apply, ← h,← LinearMap.comp_apply,hf]
    exact ⟨ht,rfl⟩
  exact ⟨y,CGrade.homog_twist_iff.mpr fun l => (p l).1,
         LinearMap.ext fun l => (p l).2⟩

lemma res_sec {X Y} (v : X ⟶ Y) (x) :
    (r.tags.coeff E V).res v (w.secE E Y x) =
      w.secE E X (R.act E (r.tag v) x) :=
  LinearMap.ext fun l => (w.res v (leftSlice (l.comp (E.act (r.tag v))) x)).trans
    (congrArg _ (leftSlice_map ..).symm)

variable (i : ℤ)

def chart : Chart ((r.tags.upper E u).last i).coeff i ((R.gr E).piece i) where
  τ _ _ v x := ⟨_,R.pres E (r.tag v) x.prop⟩
  inj v _ _ h := Subtype.ext (R.injective E (r.tag v) (congrArg Subtype.val h))
  val X := (w.secE E X).restrict fun _ => w.sec_high E X
  natural v x := Subtype.ext (w.res_sec E v x.val)
  bij X := by
    constructor
    · intro x y h
      exact Subtype.ext (leftSlice_ext fun l =>
        w.inj X (DFunLike.congr_fun (congrArg Subtype.val h) l))
    · intro x
      obtain ⟨y,hy,e⟩ := w.surj E X i x.val x.prop
      exact ⟨⟨y,hy⟩,Subtype.ext e⟩
  pure := fun X => (r.tags.upper E u).pure_last X i
  zero := fun X => (r.tags.upper E u).zero_last X i

end

variable (i : ℤ)

def embedding (R : Round Γ) : R.piece E i →ₗ[ℂ] (R.gr E).piece i :=
  Submodule.inclusion (fun _ hx => hx.1)

lemma settled (g : Whole D.J) :
    (w.chart E i).Settled r.quot.J (embedding E i R) where
  witness := r.witness g
  inj := Submodule.inclusion_injective _
  fixed v x := Subtype.ext (x.prop.2 (r.tag v))
  solid d := by
    let act (t) (x : (R.gr E).piece i) : (R.gr E).piece i := ⟨_,R.pres E t x.prop⟩
    obtain ⟨x,hx,h⟩ := r.solid g act (fun x => Subtype.ext
      (DFunLike.congr_fun (R.act_one E) x.val)) d
    exact ⟨⟨x.val,x.prop,fun t => congrArg Subtype.val (hx t)⟩,h⟩

variable (g : Whole D.J)

def param :=
  (r.tags.upper E u).param (w.settled E i g)

def cycle (x : R.piece E i) : Cycle ((scalars _ _).single 0) (r.tags.coeff E V) i :=
  Cycle.ofGlobal (fun X => w.secE E X x.val)
    (fun v => (w.res_sec E v _).trans (congrArg _ (x.prop.2 _)))
    (fun X => (w.sec_high E X x.prop.1).2)
    (fun X => (r.tags.upper E u).d_last (w.sec_high E X x.prop.1).1
      (w.sec_high E X x.prop.1).2)

omit [IsSite D] in
lemma cycle_app (x X t l) :
    (w.cycle E i x).app X t l = t.down • w.sec X (leftSlice l x.val) := rfl

lemma param_eq (x) :
    w.param E i g x = H.cls r.quot.J (w.cycle E i x) := by
  change H.post _ (H.cls _ _) = _
  rw [H.post_cls]
  exact H.roof_congr (zero_add _) (fun _ _ => rfl)

lemma top (x) :
    x ∈ (r.tags.upper E u).top r.quot.J i ↔ ∃ y, w.param E i g y = x :=
  Internal.Upper.top_param _ (w.settled E i g)

end Key
end Round
end OAI.NumberTheory.Langlands.HeckeLFunctions
