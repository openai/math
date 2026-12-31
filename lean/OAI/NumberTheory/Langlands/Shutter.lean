module

public import OAI.NumberTheory.Langlands.LatticeModifications.RegisterMark
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.DefectTheorem.DefectAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Read
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.Price.CompareBasic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Lightbox.Platform
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.DefectMesh
public import OAI.NumberTheory.Langlands.Taper
import OAI.NumberTheory.Langlands.Probe.Angles
public import OAI.NumberTheory.Langlands.LatticeModifications.Direction.Dye
import OAI.NumberTheory.Langlands.Euler.Chain
import OAI.NumberTheory.Langlands.Euler.Grid

/-!
# The hinge

A wager with a complementary fee rule. At an interior price
at which fee translations have small displacement, yields a
particular cost estimate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open _root_.CategoryTheory DG LatticeModifications Collapse Lab

def Currency {D : TriCat.{0}} (P : Price D) (r : D → ℂ) (k : ℝ) :=
  IsCharge r ∧ 0 ≤ k ∧ ∀ X, ‖r X‖ ≤ k * P.mass X

/-- On passing to a display (up to phase errors) financing the nominal value, the wage can
be squeezed through a fee-arrow repair financing face value. -/
def Hinge {C : DGCat.{0}} [Stable C] (P : Price C.triCat) (m : Mark C)
    (wage face nominal : C.Obj → ℂ) :=
  ∀ ⦃D : TriCat.{0}⦄ {p : Price D} {F : C.Obj ⥤ D}, @TriCat.Exact C.triCat D F → P.Sends p F 0.005 →
    ∀ {r : D → ℂ} {K}, Currency p r K → (∀ X, r (F.obj X) = nominal X) →
      ∀ {G M R : D} {X} (i : G ⟶ F.obj X) (j : F.obj X ⟶ M)
        (k : M ⟶ F.obj (m.obj X)) (l : F.obj (m.obj X) ⟶ R),
        j ≫ k = F.map (m.arrow X) → r M = face X →
        ∀ {φ δ}, p.cost (i ≫ j) ≤ δ → p.cost (i ≫ j ≫ k ≫ l) ≤ δ →

          p.mass (p.lower (φ - 0.10) G) ≤ δ → p.mass (p.upper (φ + 0.10) G) ≤ δ →
          ‖wage X‖ ≤ 10^12 * K * δ

section

variable {C : DGCat.{0}} [Stable C] {E : Type} [AddCommMonoid E]

structure Wager (M : E → Mark C) (e f : E)
    (wage face nominal : C.Obj → ℂ) : Prop where
  law : Mark.Law M
  kill X : (M (e + f)).arrow X = 0
  charge : IsCharge (C := C.triCat) (face - wage)
  obverse X : (M e).arrow X = 0 → wage X = face X
  reverse X : (M f).arrow X = 0 → wage X = face X - nominal X

theorem Wager.hinge [DefectTheorem] [Price.InitialAPI]
    {M : E → Mark C} {e f : E} {w a b}
    (h : Wager M e f w a b) {P : Price C.triCat}
    (t : P.Sends P (M e).h 0.005) (s : P.Sends P (M f).h 0.005) :
    Hinge P (M e) w a b := by
  intro D p F ex d r K c n G Y R X i j k l z m φ δ u v x y
  have d := DefectTheorem.estimate (A := h.law.action) (Q := a - w) t ex d
    c.1 c.2.1 c.2.2
    (fun X x => sub_eq_zero.mpr (h.obverse X x).symm)
    (.inl ⟨_,s,h.kill _,fun _ _ _ _ _ _ t => h.charge t,
      fun X x => by rw [Pi.sub_apply, h.reverse X x,n,sub_sub_cancel]⟩)
    i j k l z u v x y
  simpa [m,sub_right_comm] using d

end

variable {ι : Type} {L : Lab ι} {d : Direction L}

def cash (T : Till d) (a : d.desk.Poly) (X : T.home.C.Obj) :=
  MvPolynomial.eval 0 (Euler.diff a (T.home.P.χ X))

private theorem paid {T : Till d}
    {n : ℕ} {e} {a} {s} (v : T.Valid n) (y : d.desk.Sound s)
    (f : d.desk.Formula s [e] a) (X) (x : T.sp e X) :
    T.register.pay s X = cash T a X := by
  rw [Register.pay,v.register.laws.formula y (v.register.reads y) f
    (by simp) X ⟨x,trivial⟩]
  rfl

/-- A complementary pair rated at a positive integer. Regard as
a single mark with face-value warrant. -/
structure Joint (T : Till d) (n : ℕ) (e : d.desk.E) (s : d.desk.Script)
    (a b : d.desk.Poly) : Prop where
  valid : T.Valid n
  pair : ∃ f, Wager T.mark e f (T.register.pay s) (cash T a) (cash T b) ∧
    ∀ X, Nonempty ((T.mark (e + f)).obj X ≅ X)

namespace Joint

variable {T : Till d} {n : ℕ} {e f : d.desk.E}
    {a b : d.desk.Poly} {s : d.desk.Script}

theorem of_wager (v : T.Valid n) (y : d.desk.Sound s)
    (l : d.desk.Formula s [e] a) (r : d.desk.Formula s [f] (a-b))
    {k : ℕ} (p : 0 < k)
    (h : ∀ X, (T.mark (k • (e + f))).arrow X = 0)
    (j : ∀ X, Nonempty ((T.mark (k • (e + f))).obj X ≅ X)) :
    Joint T n (k • e) s a b := by
  rw [smul_add] at h j
  refine ⟨v,_,⟨v.law,h,?_,fun X x => paid v y l X ⟨_,p,x⟩, ?_⟩, j⟩
  · intro X Y Z t
    have g : T.home.P.χ Y = T.home.P.χ X + T.home.P.χ Z := v.register.laws.add t
    simp only [Pi.sub_apply,v.register.charge_pay y t,cash,g,map_add]
    exact add_sub_add_comm ..
  · intro X k
    rw [paid v y r X ⟨_,p,k⟩]
    simp [cash,map_sub]

theorem hinge [Price.InitialAPI] [DefectTheorem]
    (h : Joint T n e s a b)
    {z} (hz : z ∈ d.cone.tube)
    {k : ℝ} (p : 0 < k) (l : 4*n*k ≤ 0.005)
    (r : d.cone.Fits (d.desk.v e) (k • im z)) :
    Hinge (T.home.P.price z) (T.mark e) (T.register.pay s) (cash T a) (cash T b) := by
  obtain ⟨f,w,x⟩ := h.pair
  have v := h.valid.bench
  have m := h.valid.moves e
  refine w.hinge ((m.strict v hz p r).sends.mono l) ?_
  have g := (v.ride_real hz p r).2.disp
  have z' : z + rc (d.desk.v e) ∈ d.cone.tube := by simpa [mem_tube] using hz
  have t := m.display v z'
  rw [add_sub_cancel_right] at t
  rw [add_comm] at x
  let i (X) := (x X).some.symm ≪≫ (w.law.add f e X).choose
  refine (Price.Strict.sends ?_).mono l
  exact ⟨fun _ X a => t.high_iff.mp ((T.home.P.price _).high_iso (g.high a) (i X)),
    fun _ X a => t.low_iff.mp ((T.home.P.price _).low_iso (g.low a) (i X))⟩

theorem join (v : T.Valid n) (y : d.desk.Sound s)
    (l : d.desk.Formula s [e] a) (r : d.desk.Formula s [f] (a-b))
    (plus : ∃ m : ℕ, 0 < m ∧ e+f = m • d.desk.top)
    (o : ∃ k : ℕ, 0 < k ∧ ∀ X, (T.mark (k • d.desk.top)).arrow X = 0)
    (flat : ∀ k : ℕ, ∀ X, Nonempty (X ≅ (T.mark (k • d.desk.top)).obj X)) :
    ∃ k : ℕ, 0 < k ∧ Joint T n (((n+1)*k) • e) s a b := by
  obtain ⟨m,q,g⟩ := plus
  obtain ⟨k,p,j⟩ := o
  refine ⟨k,p,of_wager v y l r (by positivity) (fun X => ?_) (fun X => ?_)⟩
  · rw [g,smul_smul, Nat.mul_right_comm]
    obtain ⟨i,eq⟩ := Nat.exists_eq_add_of_le (show 1 ≤ (n+1)*m by exact Nat.mul_pos (by omega) q)
    rw [eq,add_mul,one_mul,add_smul]
    obtain ⟨t,h⟩ := v.law.add (k • d.desk.top) ((i*k) • d.desk.top) X
    rw [← cancel_mono t.hom,h,j,Limits.zero_comp, Limits.zero_comp]
  · rw [g,smul_smul]
    exact ⟨(flat _ _).some.symm⟩

end Joint
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

end

/-!
# On the mesh
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Lightbox

open _root_.CategoryTheory DG LatticeModifications Collapse Probe Lab

def noon (c : ℝ) : Unit → ℂ := fun _ => c * Complex.I

variable {d : Unit → ℕ} {c : ℝ}

open Repair

/-- Affordable radius. -/
structure Shutter (d : Unit → ℕ) (z : Unit → ℂ) (cost : ℝ → ℝ) where
  R : Row
  C : ℝ
  hi : top d ≤ R ()
  pos : 0 < C
  budget : Budget d (-R) 0 R z cost C

theorem shutter [DefectMeshTheorem] (p : 0 < c) (d) (cost) :
    Nonempty (Shutter d (noon c) cost) := by
  let t := (d ()+1:ℝ)/0.002
  have h : 0 < t := by unfold t; positivity
  obtain ⟨j,j₀⟩ := exists_int_gt (max (top d:ℝ) (t*c))
  let R : Row := fun _ => j
  have l : top d ≤ j := by exact_mod_cast (le_max_left _ _).trans j₀.le
  have b := (le_max_right _ _).trans j₀.le
  have n : 0 ≤ R := fun _ => (by unfold top at l; omega : (0 : ℤ) ≤ j)
  have cp : 0 < (noon c ()).im := by simpa [noon]

  have a (x : ℝ) (le : x ≤ t⁻¹) : d () * x ≤ 0.002 := calc
    _ ≤ d () * t⁻¹ := by gcongr
    _ ≤ 0.002 := by rw [← div_eq_mul_inv,div_le_iff₀ h]; dsimp [t]; field_simp; linarith
  obtain ⟨C,pos,w⟩ := DefectMeshTheorem.budget (d := d) (z := noon c) cost
    (neg_nonpos.mpr n) n (by
      simp [left]
      exact a _ (angle_far' cp h (by simpa [noon,realInt,R] using b))) (by
      simp [right]
      exact a _ (angle_far cp h (by simpa [noon,realInt,R] using b)))
  exact ⟨⟨_,_,l,pos,w⟩⟩

namespace Shutter

variable {A B C : DGCat.{0}} {z : Unit → ℂ} {cost : ℝ → ℝ}
    (s : Shutter d z cost)

abbrev arc : Set Row :=
  Set.Icc (-s.R) (fun _ => s.R () + top d)

lemma finite : Finite s.arc := by
  let f : s.arc → Set.Icc (-s.R ()) (s.R () + top d) :=
    fun i => ⟨i.val (),i.2.1 (),i.2.2 ()⟩
  exact Finite.of_injective f (fun _ _ e => Subtype.ext (funext fun _ => congrArg Subtype.val e))

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj Strict.h
set_option backward.isDefEq.lazyProjDelta false

lemma stairs {X X' : Diag (Mill d) C} {g : X ⟶ X'} {Y}
    (l : (survey d).Ladder ((raw d C).map g) Y) :
    Stairs (-s.R) 0 s.R g Y := by
  obtain ⟨_,_,_,_,_,_,w,a,b,c,e⟩ := l
  have h := s.hi
  have m (x) (t : x ∈ box d 0) : (survey d).mid (node d x) := by
    obtain ⟨l,r⟩ := t ()
    exact ⟨x,l,by simp at r; unfold top; omega,rfl⟩
  exact ⟨_,_,_,_,_,_,w,
    fun x t => a _ ⟨x,by have j := (t ()).2; simp at j; unfold top at h; omega,rfl⟩,
    fun x t => b _ (m x t), fun x t => c _ (m x t),
    fun x t => e _ ⟨x,h.trans (t ()).1,rfl⟩⟩

abbrev span (d) := max 1 (count d)

variable [Stable C] [Stable B]
    {P : Price C.triCat}
    {H : B.Obj ⥤ Diag (Mill d) C} {J : B.Obj ⥤ Raw d C}
    {m : Mark B} (h : Auditor m H J)
    (ex : @TriCat.Exact B.triCat ((Rod d) ⇉ C).triCat J)

/-- Small taper on flat and small mass on debtor. -/
def Hush (P : Price C.triCat) (X Y : Raw d C) (φ δ : ℝ) :=
  ∀ x ∈ s.arc, (P.fare (X.ob (node d x))).taper φ ≤ δ ∧
    P.mass (Y.ob (node d x)) ≤ δ

include h ex

lemma quiet {b y} (l : m.Loan y b)
    {φ δ} (p : 0 < δ) (c : s.Hush P (J.obj b) (J.obj y) φ δ) :
    Quiet (-s.R) s.R P (J.obj b) φ (span d * δ) := by
  have g := s.hi
  unfold top at g
  have k : δ ≤ span d * δ := le_mul_of_one_le_left p.le (le_max_left ..)
  refine ⟨fun x t => (P.lower_le_taper ..).trans ((c x ?_).1.trans k),
    fun x t => (P.upper_le_taper ..).trans ((c x ?_).1.trans k),?_⟩
  · refine ⟨fun _ => (t ()).1,fun _ => ?_⟩
    have h := (t ()).2
    simp at h
    change x () ≤ _
    dsimp [top]; omega
  · have l := (t ()).1
    exact ⟨fun _ => by change -s.R () ≤ x (); omega,
      fun _ => (t ()).2.trans (by dsimp [top]; omega)⟩
  · intro x t
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) p.le)
    exact loan P J ex l x (h.erase b x)
      (fun i j k => (c i ⟨fun _ => (t.1 ()).trans j,
        fun _ => k.trans (by dsimp only; gcongr; exact t.2.le ())⟩).2)

variable [Stable A]

abbrev maxBill (K : ℝ) := 10^12 * K * s.C * span d

/-- Use the hinge on an audited display. If the flattened quote
at zero box determines the face value, and the full quote
determines nominal, obtain the desired bound. -/
theorem audit {p : Price (cat ℤ d C).triCat}
    (mesh : MeshAccuracy d (tests ℤ d C) P p z 0.001 cost)
    {f : A.Obj ⥤ B.Obj} {m' : Mark A} (back : m'.Backs m f)
    {w a n : A.Obj → ℂ} {T : Price A.triCat}
    (v : Hinge T m' w a n)
    (u : @TriCat.Exact A.triCat (cat ℤ d C).triCat (f ⋙ H))
    (g : T.Sends p (f ⋙ H) 0.005)
    {r K} (c : Currency p r K) (pay : ∀ X, r (H.obj (f.obj X)) = n X)
    {X Y} (flat : ∀ M : Diag (Mill d) C,
      (∀ x ∈ box d 0, Nonempty (M.ob (corner d x) ≅ (J.obj (f.obj X)).ob (node d x))) →
      r M = a X)
    (l : m.Loan Y (f.obj X)) {φ δ} (p₀ : 0 < δ)
    (quiet : s.Hush P (J.obj (f.obj X)) (J.obj Y) φ δ) :
    ‖w X‖ ≤ s.maxBill K * δ := by
  obtain ⟨_,M,_,i,j,k,o,b,e,e',lo,hi,t⟩ :=
    s.budget mesh (s.stairs (h.by back X)) (s.quiet h ex l p₀ quiet)
  rw [maxBill, mul_assoc, mul_assoc (_ * K)]
  exact v u g c pay i j k o b (flat M t) e e' lo hi

end Shutter
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Lightbox

end

/-!
# Applying the dye on the mesh

The same finite charge weights apply whether the mesh axis includes
the fee or is flattened to ordinary widths.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Direction

open Lab MvPolynomial

variable {σ : Type} {L : Lab σ}

abbrev Pan (σ : Type) (n : ℕ) := Unit ⊕ σ → Fin (n+1)

/-- Mesh stencil probes at pan (j,x). Pitch width r; the ordinary
coordinate probe levels cancel out the width part. -/
@[expose] def level {n} (r : σ → ℚ) (i : Pan σ n) (a : σ) : ℚ :=
  (i (.inr a)).val - (i (.inl ())).val * r a

variable (d : Direction L) (n : ℕ) (N : DyePowder σ)

private def node (M : ℚ) : Unit ⊕ σ → Fin (n+1) → ℂ :=
  Sum.elim (fun _ j => (j.val : ℂ) * -(M:ℂ)) (fun _ j => j.val)

def DyePowder.weights (M : ℚ) : (Pan σ n → ℂ) →ₗ[ℂ] ℂ :=
  (aeval 0).toLinearMap.comp
    ((Euler.diff N).comp (Euler.interp (fun _ => n) (node n M)))

theorem DyePowder.weights_eval [Finite σ] {M : ℚ} (hM : M ≠ 0)
    (r : σ → ℚ) (v : d.desk.ι → ℝ)
    (p : d.desk.Poly) (hp : p.totalDegree ≤ n) :
    weights n N M (fun i => eval
      ((i (.inl ())).val • (d.old.lin (rc (qr r)) - (M:ℂ) • rc v) +
        d.old.lin (rc (qr (level r i)))) p)
      = eval 0 (Euler.diff (d.dye v N) p) := by
  have inj : ∀ i : Unit ⊕ σ, Function.Injective (node n M i)
    | .inr _ => Euler.finCast_injective _
    | .inl _ => fun _ _ h => Euler.finCast_injective _ (mul_right_cancel₀
        (neg_ne_zero.mpr (Rat.cast_ne_zero.mpr hM)) h)
  let P := Euler.pull 0 (d.dyeMatrix v) p
  have tv (i : Pan σ n) :
      eval ((i (.inl ())).val • (d.old.lin (rc (qr r)) - (M:ℂ) • rc v) +
        d.old.lin (rc (qr (level r i)))) p =
      eval (fun a => node n M a (i a)) P := by
    rw [show P = _ from rfl, Euler.eval_pull, zero_add]
    congr 1

    have h : (i (.inl ())).val • rc (qr r) + rc (qr (level r i)) =
        fun a => ((i (.inr a)).val : ℂ) := by
      ext a
      simp [rc,qr,level,nsmul_eq_mul]
    rw [smul_sub,sub_eq_add_neg,add_comm (_ • _),add_assoc,← map_nsmul,← map_add,h]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← neg_smul, ← mul_neg]
    rfl
  simp_rw [tv]
  rw [weights, LinearMap.comp_apply, LinearMap.comp_apply,
    Euler.interp_eval inj (Euler.mem_subbox_of_totalDegree ((Euler.totalDegree_pull_le ..).trans hp))]
  rw [AlgHom.toLinearMap_apply, aeval_eq_eval,Euler.diff_pull,Euler.eval_pull,map_zero,zero_add]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Direction

end
