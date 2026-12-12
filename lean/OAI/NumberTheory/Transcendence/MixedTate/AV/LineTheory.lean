module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Theta
public import OAI.NumberTheory.Transcendence.MixedTate.AV.LineExt

/-!
# Lines on abelian varieties: interface

Hermitian form, pullback by multiplication, and extensions attached
to the translated-line discrepancy.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {k : Type} [Field k] {A B : AGp (Sp k)}

namespace LineExt

variable {M : A.alg.X.Line}

/-- Lie coordinates on the extension in which each period v lifts
to a period with last coordinate θ v. -/
structure Chart (E : A.LineExt M) {q : (Sp k).pt ℂ} (θ : A.Lie q →ₗ[ℝ] ℂ) where
  e : E.G.Lie q ≃ₗ[ℂ] A.Lie q × ℂ
  proj (v) : (e v).1 = E.p.d q v
  tor (v) : e (E.i.d q v) = (0,E.coord.lie q v ())
  period (v : A.Lie q) (hv : v ∈ A.lattice q) :
    e.symm (v, θ v) ∈ E.G.lattice q

variable {E : A.LineExt M} {q : (Sp k).pt ℂ} {θ : A.Lie q →ₗ[ℝ] ℂ}

@[implicit_reducible]
def Chart.semiLift (C : E.Chart θ) : SemiLift E.coord A θ :=
  ⟨E.G,E.i,E.p,E.extension,C.e,C.proj,C.tor,C.period⟩

lemma Chart.periodQ (C : E.Chart θ) (v : A.Lie q) (hv : v ∈ A.latticeQ q) :
    C.e.symm (v, θ v) ∈ E.G.latticeQ q :=
  C.semiLift.periodQ v hv

end LineExt

def periodShift {q : (Sp k).pt ℂ} (L : A.alg.X.Line) (u : A.Lie q) :
    A.Lie q →ₗ[ℝ] ℂ where
  toFun v := - A.herm q L v u
  map_add' := by intros; simp [add_comm]
  map_smul' := by intros; simp

@[simp] lemma periodShift_apply {q : (Sp k).pt ℂ} (L : A.alg.X.Line) (u v : A.Lie q) :
    periodShift L u v = - A.herm q L v u := rfl

class LineTheory : Prop where
  herm_iso {k : Type} [Field k] {A : AGp (Sp k)}
    (h : A.AbVar) (s : (Sp k).pt ℂ) {L M : A.alg.X.Line} (e : L.Isomorphic M) :
    A.herm s L = A.herm s M

  herm_mul {k : Type} [Field k] {A : AGp (Sp k)}
    (h : A.AbVar) (s : (Sp k).pt ℂ) (L M : A.alg.X.Line) :
    A.herm s (L*M) = A.herm s L + A.herm s M

  herm_pull {k : Type} [Field k] {A B : AGp (Sp k)}
    (hA : A.AbVar) (hB : B.AbVar) (f : A ⟶ B) {s : (Sp k).pt ℂ}
    (L : B.alg.X.Line) (v w : A.Lie s) :
    A.herm s (f.alg.hom.lineMap L) v w = B.herm s L (f.d s v) (f.d s w)

  iso_of_herm_zero {k : Type} [Field k] {A : AGp (Sp k)}
    (h : A.AbVar) {s : (Sp k).pt ℂ} {L : A.alg.X.Line}
    (he : (A.negHom.hom.lineMap L).Isomorphic L) (hz : A.herm s L = 0) :
    (L^2).Isomorphic 1

  square {k : Type} [Field k] {A : AGp (Sp k)}
    (h : A.AbVar) (s : (Sp k).pt ℂ) {L : A.alg.X.Line}
    (he : (A.negHom.hom.lineMap L).Isomorphic L) (n : ℕ) :
    ((n • 𝟙 A).alg.hom.lineMap L).Isomorphic (L ^ (n ^ 2))

  exists_lineExt {k : Type} [Field k] {A : AGp (Sp k)}
    (h : A.AbVar) (s : (Sp k).pt ℂ) (L : A.alg.X.Line) (a : A.ratPt) :
    Nonempty (A.LineExt (A.discrepancy L a))

  exists_chart {k : Type} [Field k] {A : AGp (Sp k)}
    (h : A.AbVar) {s : (Sp k).pt ℂ} {L : A.alg.X.Line} {a : A.ratPt}
    (E : A.LineExt (A.discrepancy L a)) (u : A.Lie s)
    (hu : A.exp s u = A.ratMap s a) :
    Nonempty (E.Chart (periodShift L u))

namespace LineTheory

variable [LineTheory] (h : A.AbVar)

include h

lemma curv_iso (s : (Sp k).pt ℂ) {L M : A.alg.X.Line} (e : L.Isomorphic M) :
    A.curv s L = A.curv s M := by
  ext
  rw [curv_eq,curv_eq,herm_iso h _ e]

lemma curv_mul (s : (Sp k).pt ℂ) (L M : A.alg.X.Line) :
    A.curv s (L*M) = A.curv s L + A.curv s M := by
  ext
  simp [curv_eq,herm_mul h,add_div]

lemma curv_pull (hB : B.AbVar) (f : A ⟶ B) {s : (Sp k).pt ℂ}
    (L : B.alg.X.Line) (v w : A.Lie s) :
    A.curv s (f.alg.hom.lineMap L) v w = B.curv s L (f.d s v) (f.d s w) := by
  rw [curv_eq,curv_eq,herm_pull h hB]

lemma iso_of_curv_zero {s : (Sp k).pt ℂ} {L : A.alg.X.Line}
    (he : (A.negHom.hom.lineMap L).Isomorphic L) (hz : A.curv s L = 0) :
    (L^2).Isomorphic 1 :=
  iso_of_herm_zero h he ((herm_zero_iff L).mpr hz)

variable (s : (Sp k).pt ℂ) (L M : A.alg.X.Line)

lemma herm_one : A.herm s 1 = 0 := by
  have e := herm_mul h s 1 1
  rwa [one_mul,left_eq_add] at e

lemma herm_inv : A.herm s L⁻¹ = -A.herm s L := by
  rw [eq_neg_iff_add_eq_zero,← herm_mul h,inv_mul_cancel,herm_one h]

lemma herm_div : A.herm s (L/M) = A.herm s L - A.herm s M := by
  rw [div_eq_mul_inv,herm_mul h,herm_inv h,sub_eq_add_neg]

lemma herm_pow (n : ℕ) : A.herm s (L^n) = n • A.herm s L := by
  induction n <;> simp [*,pow_succ,herm_one h,herm_mul h,add_smul]

lemma herm_zpow (n : ℤ) : A.herm s (L^n) = n • A.herm s L := by
  obtain ⟨n,rfl|rfl⟩ := Int.eq_nat_or_neg n <;> simp [herm_inv h,herm_pow h]

lemma curv_one : A.curv s 1 = 0 := by
  exact (herm_zero_iff _).mp (herm_one h s)

lemma curv_inv : A.curv s L⁻¹ = -A.curv s L := by
  ext; simp [curv_eq,herm_inv h,neg_div]

lemma curv_div : A.curv s (L/M) = A.curv s L - A.curv s M := by
  ext; simp [curv_eq,herm_div h,sub_div]

lemma curv_pow (n : ℕ) : A.curv s (L^n) = n • A.curv s L := by
  induction n <;> simp [*,pow_succ,curv_one h,curv_mul h,add_smul]

lemma curv_zpow (n : ℤ) : A.curv s (L^n) = n • A.curv s L := by
  obtain ⟨n,rfl|rfl⟩ := Int.eq_nat_or_neg n <;> simp [curv_inv h,curv_pow h]

end LineTheory
end OAI.NumberTheory.Transcendence.AGp
