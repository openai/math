module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Subst
public import Mathlib.Data.Nat.Prime.Defs

/-!
# Retained strictness and the middle stage

Paper 2, fc:span:middle.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open Shadow TimeGroup

variable {G : Ground} {A : Arena G} {k W : Type} [Field k] {P : Pool W}
  {d : Model k P}

/-- Points over finite places. -/
structure Circles (A : Arena G) where
  over : Nat.Primes → A.Pt → Prop
  action {p x} : over p x → ∀ z : G.Z, over p (z • x)

variable {L M N : Type}

variable (s : Scores A M) (c : Circles A) (S : Set Nat.Primes)

/-- Retained rule for operators. Standard uses `hard := True`,
the middle stage `hard := False`. -/
structure Allowed (hard : Prop) (f : M) : Prop where
  rat : s.rat f
  retained {p x} : p ∈ S → c.over p x → 0 ≤ s.depth x f
  bounded : hard → ∀ p, ∃ h : ℝ, ∀ x, c.over p x → h ≤ s.depth x f

namespace Allowed

variable {s c S} {hard : Prop} {f : M}

theorem strictAt (h : Allowed s c S hard f) {p x} (m : p ∈ S) (i : c.over p x) :
    s.StrictAt x f := ⟨h.rat,h.retained m i⟩

theorem of_strict (h : s.Strict f) : Allowed s c S hard f :=
  ⟨h.rat,fun _ _ => h.ok _,fun _ _ => ⟨0, fun _ _ => by rw [EReal.coe_zero]; exact h.ok _⟩⟩
theorem mono (h : Allowed s c S hard f) {T} (le : T ⊆ S) : Allowed s c T hard f :=
  ⟨h.rat,fun m => h.retained (le m),h.bounded⟩

theorem combo {t : Scores A N} {u : Scores A L} {comb} {g : N} (w : s.Combo t u comb)
    (h : Allowed s c S hard f) (j : Allowed t c S hard g) :
    Allowed u c S hard (comb f g) := by
  refine ⟨w.rat h.rat j.rat,fun m i =>
    (w.strictAt (h.strictAt m i) (j.strictAt m i)).ok, fun hard p => ?_⟩
  obtain ⟨a,ha⟩ := h.bounded hard p
  obtain ⟨b,hb⟩ := j.bounded hard p
  refine ⟨a+b,fun x i => ?_⟩
  rw [EReal.coe_add]
  exact (add_le_add (ha _ i) (hb _ i)).trans (w.depth _ h.rat j.rat)

theorem pres {t : Scores A N} {r ι} (w : s.Pres t r ι) :
    Allowed t c S hard (ι f) ↔ Allowed s c S hard f := by
  constructor
  · intro h
    have r := w.rat_iff.mp h.rat
    refine ⟨r,fun m i => by rw [← w.depth _ r]; exact h.retained m i, ?_⟩
    simpa only [w.depth _ r] using h.bounded
  · intro h
    refine ⟨w.rat h.rat,fun m i => by rw [w.depth _ h.rat]; exact h.retained m i, ?_⟩
    simpa only [w.depth _ h.rat] using h.bounded

variable [AddCommGroup M] [s.Laws]

theorem of_clear (h : s.Clear f) : Allowed s c S hard f := of_strict h.strict

theorem add (h : Allowed s c S hard f) {g} (j : Allowed s c S hard g) :
    Allowed s c S hard (f+g) := by
  refine ⟨s.rat_add h.rat j.rat,fun m i => ((h.strictAt m i).add (j.strictAt m i)).ok,
    fun hard p => ?_⟩
  obtain ⟨a,ha⟩ := h.bounded hard p
  obtain ⟨b,hb⟩ := j.bounded hard p
  refine ⟨min a b,fun x i => ?_⟩
  exact (le_min (EReal.coe_le_coe (min_le_left ..) |>.trans (ha _ i))
      ((EReal.coe_le_coe (min_le_right ..)).trans (hb _ i))).trans (s.depth_add _ h.rat j.rat)

theorem tr (h : Allowed s c S hard f) (z : G.Z) : Allowed s c S hard (s.tr z f) := by
  refine ⟨s.rat_tr z h.rat,fun m i => (h.strictAt m (c.action i z)).tr.ok,
    fun hard p => ?_⟩
  obtain ⟨a,ha⟩ := h.bounded hard p
  refine ⟨scale z * a,fun x i => ?_⟩
  rw [EReal.coe_mul,s.depth_tr x z h.rat]
  exact mul_le_mul_of_nonneg_left (ha _ (c.action i z))
    (by exact_mod_cast (scale_pos z).le)

end Allowed

/-- Inputs for the middle stage. -/
structure SpanData (A : Arena G) (d : Model k P) where
  sc : Scores A d.R
  [play : sc.Play d]
  circles : Circles A
  palette : Palette (fun _ : G.Z => d)

attribute [instance] SpanData.play


/-- Substitution equality, by checking poses and identifications pointwise. -/
theorem subst_ext {M N : Type} {m : M → Model k P} {n : N → Model k P}
    {B : Stage m} {C : Stage n} {f g : B.Subst C}
    (h : ∀ i, (⟨f.index i,f.ident i⟩ : Σ j, (n j).Identification (m i)) =
      ⟨g.index i,g.ident i⟩) : f = g := by
  obtain ⟨f,F,_⟩ := f; obtain ⟨g,G,_⟩ := g
  have e : f = g := funext fun i => congrArg Sigma.fst (h i)
  subst g
  have e : F = G := funext fun i => eq_of_heq (Sigma.mk.inj (h i)).2
  cases e; rfl

namespace SpanData

variable (D : SpanData A d) (S : Set Nat.Primes)

abbrev OK : d.R → Prop := Allowed D.sc D.circles S False

structure Bg (w) (f : G.Z → d.R) : Prop where
  ok : D.OK S (f 1)
  mem : f 1 ∈ d.onWord w
  eq (z) : f z = D.sc.tr z (f 1)

def ring (w : Finset P.I) : Subalgebra k (G.Z → d.R) where
  carrier := {f | D.Bg S w f}
  add_mem' := by
    rintro f g (h : D.Bg S w f) (j : D.Bg S w g)
    refine ⟨h.ok.add j.ok, (d.onWord w).add_mem h.mem j.mem, fun z => ?_⟩
    rw [Pi.add_apply,h.eq z,j.eq z, ← D.sc.tr_add z h.ok.rat j.ok.rat]
    rfl
  mul_mem' := by
    rintro f g (h : D.Bg S w f) (j : D.Bg S w g)
    refine ⟨(Allowed.combo D.sc.mul h.ok j.ok : D.OK S (f 1 * g 1)), (d.onWord w).mul_mem h.mem j.mem, fun z => ?_⟩
    rw [Pi.mul_apply,h.eq z,j.eq z, ← D.sc.mul.tr z h.ok.rat j.ok.rat]
    rfl
  algebraMap_mem' x :=
    ⟨.of_clear (D.sc.clear_algebraMap x), (d.onWord w).algebraMap_mem x,
      fun z => (D.sc.tr_clear z (D.sc.clear_algebraMap x)).symm⟩

/-- Middle stage, `fc:span:middle`. -/
def stage : Stage (fun _ : G.Z => d) where
  toPalette := D.palette
  bg := D.ring S
  mono := by
    intro v w i f h
    change D.Bg .. at h
    exact ⟨h.ok,d.mono i h.mem,h.eq⟩
  valid := by
    intro w f h z
    change D.Bg .. at h
    rw [h.eq z]
    exact D.sc.tr_word z h.ok.rat h.mem
  move := by
    intro w f p h
    change D.Bg .. at h
    refine ⟨(Allowed.pres (D.sc.pres_move p)).mpr h.ok,d.move_mem p h.mem,fun z => ?_⟩
    change d.move p (f z) = _
    rw [h.eq z]
    exact ((D.sc.pres_move p).tr z h.ok.rat).symm

theorem bg (w f) : f ∈ (D.stage S).bg w ↔ D.Bg S w f := Iff.rfl

abbrev read : (D.stage S).Chart →ₐ[k] d.R := (D.stage S).read 1

theorem ok (x) : D.OK S (D.read S x) := by
  obtain ⟨_,hx⟩ := x.cover
  exact ((D.bg ..).mp (Stage.Obs.bg hx)).ok

theorem read_at (x) (z) :
    (D.stage S).read z x = D.sc.tr z (D.read S x) := by
  obtain ⟨_,hx⟩ := x.cover
  exact ((D.bg ..).mp (Stage.Obs.bg hx)).eq z

theorem injective : Function.Injective (D.read S) := by
  intro x y h
  exact Stage.Chart.ext fun z => by rw [read_at, read_at _ _ y z,h]

theorem family_bg {w x} (h : D.OK S x) (mem : x ∈ d.onWord w) :
    (fun z => D.sc.tr z x) ∈ (D.stage S).bg w := by
  rw [D.bg]
  exact ⟨by simpa [D.sc.tr_one h.rat], by simpa [D.sc.tr_one h.rat],
    fun _ => by rw [D.sc.tr_one h.rat]⟩

variable {S} {T U : Set Nat.Primes}

/-- Motion after deleting. -/
def motion (h : S ⊆ T) (u : G.Z) : (D.stage S).Subst (D.stage T) where
  index z := u * z
  ident _ := .refl d
  bg := by
    intro w f p
    rw [D.bg] at p ⊢
    change D.Bg S w (fun z => f (u*z))
    constructor
    · rw [mul_one,p.eq u]; exact (p.ok.tr u).mono h
    · rw [mul_one,p.eq u]; exact D.sc.tr_word _ p.ok.rat p.mem
    · intro z; rw [mul_one,p.eq (u*z),p.eq u,D.sc.tr_mul _ _ p.ok.rat]

theorem motion_read (h : S ⊆ T) (u p x) : D.read S ((D.motion h u).map p x) =
    d.move ((D.motion h u).wireMove p) (D.sc.tr u (D.read T x)) := by
  rw [← read_at]
  exact congrArg (fun z => d.move ((D.motion h u).wireMove p) ((D.stage T).read z x)) (mul_one u)

theorem motion_one :
    D.motion (S := S) (by rfl) 1 = Stage.Subst.refl _ := by
  refine subst_ext fun z => ?_
  exact congrArg (fun x => (⟨x,.refl d⟩ : Σ _ : G.Z, d.Identification d)) (one_mul z)

theorem motion_trans (h : S ⊆ T) (i : T ⊆ U) (u v) :
    (D.motion h u).trans (D.motion i v) = D.motion (h.trans i) (v*u) := by
  refine subst_ext fun z => ?_
  exact congrArg (fun x => (⟨x,.refl d⟩ : Σ _ : G.Z, d.Identification d)) (mul_assoc v u z).symm

end SpanData
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
