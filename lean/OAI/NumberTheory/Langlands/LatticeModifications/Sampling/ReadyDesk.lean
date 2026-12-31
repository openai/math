module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Tint
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Spar

/-! # Cleared bank -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}

/-- A bank of charts and lifts covering the selected region. -/
def Covered (B : Set (Face H)) : Prop :=
  ∀ y ∈ s.set, ∃ p ∈ B, ptMap Y.spIncl y ∈ p.range

/-- Clearance for a bank. -/
structure Desk (P : Y.Spar) (Z : Set (Y.space F.ring)) (B : Set (Face H))
    (N : Cone d) : Prop where
  finite : B.Finite
  cover : Covered B
  sealable : ClosedImm (s.inc ≫ Y.spIncl)
  clings : Y.Clings Z s
  guard : ∀ p ∈ B, ∀ q ∈ B, p.Fence q P.toSpan (tint Z q.x) N


lemma desk_exists [ChartedAPI R.k] (P : Y.Spar) {n : ℤ} (proper : H.Proper n)
    (hy : Charted Y.space)
    (fin : B.Finite) (cov : Covered B) (closed : ClosedImm (s.inc ≫ Y.spIncl))
    (cl : Y.Clings Z s) : ∃ N, Desk P Z B N := by
  have := fin.to_subtype
  open Filter in
    have h := eventually_all.mpr fun p : B => eventually_all.mpr fun q : B =>
      Face.eventually_fence p q P.toSpan proper closed.defines hy P.charted _
        (clear_tint closed.defines cl q.val.x)
  obtain ⟨b,hb⟩ := h.exists
  exact ⟨_,fin,cov,closed,cl,fun p hp q hq => hb ⟨p,hp⟩ ⟨q,hq⟩⟩

lemma primeMap_red (F : FieldOver R.toGround) :
    primeMap F.red ⊥ = IsLocalRing.closedPoint _ := by
  ext a
  change F.residue a = 0 ↔ ¬ IsUnit (a : unitBall F.K)
  rw [F.residue_eq_zero,unitBall.isUnit_iff]
  exact (lt_iff_le_and_ne).trans (and_iff_right a.property)

namespace Desk
variable (k : Desk P Z B N)
include k

lemma root {y : Y.space F.ring} (hy : y ∈ Z) {x}
    (e : Y.space.map F.red y = Y.spIncl.app x) : point x ⊥ ∈ s.set :=
  tint_root k.sealable.defines k.clings hy e

lemma here {y : Y.space F.ring} (hy : y ∈ Z) : ∃ p ∈ B, ∃ f, p.point f = y := by
  obtain ⟨x,hx⟩ := tint_field k.sealable.defines k.clings hy
  obtain ⟨p,hp,e⟩ := k.cover _ ((mem_red_iff _).mp x.property ⊥)
  rw [ptMap_point,hx,point_map,primeMap_red] at e
  exact ⟨p,hp,p.lifts F.ball_vClosed y e⟩

lemma twin {p q : Face H} (hp : p ∈ B) (hq : q ∈ B)
    {f : p.A ⟶ F.ring} {g : q.A ⟶ F.ring} (hg : q.point g ∈ Z)
    {a} (h : P.Connects (p.point f) (q.point g) a) :
    p.Twin q N f g F.lustre.shade := by
  obtain ⟨w,hs,ht,-⟩ := h
  exact k.guard _ hp _ hq w _ _ _ hs ht (tint_here _ _ hg) F.ball_vClosed

end Desk

namespace Face

def sight (p : Face H) (f : p.A ⟶ F.ring) (i : Fin d) : ℝ :=
  F.lustre.n (p.values f i)

variable {p q : Face H} {f : p.A ⟶ F.ring} {g : q.A ⟶ F.ring} {t : Fin d → ℝ} {j : ℕ}

lemma Twin.pass (h : p.Twin q N f g F.lustre.shade) (ht : N.Level j t)
    (hx : ∀ i, p.sight f i ≤ Real.exp (-t i)) :
    ∀ i, q.sight g i ≤ Real.exp (-t i) :=
  h.choose_spec.1.pass ht hx

lemma Twin.tight (h : p.Twin q N f g F.lustre.shade) (ht : N.Level d t)
    (hx : ∀ i, p.sight f i = Real.exp (-t i)) :
    ∀ i, q.sight g i = Real.exp (-t i) :=
  fun i => h.choose_spec.1.exact_val ht _ i.isLt.le (fun j => (hx j).le) (hx i)

lemma Twin.lead {g : p.A ⟶ F.ring}
    (h : p.Twin p N f g F.lustre.shade)
    (eq : f ≫ F.red = g ≫ F.red)
    (ht : N.Level d t)
    (hx : ∀ i, p.sight f i ≤ Real.exp (-t i)) (i : Fin d) :
    F.lustre.n (p.values g i - p.values f i) < Real.exp (-t i) := by
  obtain ⟨r,tr,di⟩ := h
  have k : F.lustre.shade.dark 0 ≤ RingHom.ker F.red.hom := by
    intro a e
    rw [F.lustre.dark,neg_zero,Real.exp_zero] at e
    exact F.residue_eq_zero.mpr e
  have e : F.residue r = 1 := di F.red k (p.wire.same_map f g _ eq)
  have l : F.lustre.n (r - 1) < 1 :=
    F.residue_eq_zero.mp (show F.residue (r - 1) = 0 by rw [map_sub,e,map_one,sub_self])
  exact tr.lead l ht hx _ i.isLt.le

end Face
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
