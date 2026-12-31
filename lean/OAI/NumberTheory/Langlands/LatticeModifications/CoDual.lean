module

public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Reverse
public import OAI.NumberTheory.Langlands.MGL.MatrixGroupBasic

/-!
# Contragredient of meromorphic steps
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Matrix

section
variable {n : ℕ} {E : Type}

namespace Gauge

variable {R S : Type} [CommRing R] [CommRing S]

/-- Contragredient, i.e. inverse transpose.
Also defined in Cable as `contra`, definitionally. -/
def coDual : Gauge n E R ≃* Gauge n E R where
  toFun x e := MGL.contragredient (x e)
  invFun x e := MGL.contragredient (x e)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := funext fun e => map_mul MGL.contragredient (x e) (y e)

lemma matrix_coDual (x : Gauge n E R) (e : E) :
    matrix (coDual x) e = (matrix x⁻¹ e)ᵀ := rfl

lemma map_coDual (φ : R →+* S) (x : Gauge n E R) :
    map φ (coDual x) = coDual (map φ x) := rfl

variable {T : Type} [NormedCommRing T] {x : Gauge n E T} {b : ℝ}

lemma Pole.coDual (h : x.Pole b) : Pole (coDual x) b :=
  ⟨fun e i j => h.2 e j i, fun e i j => h.1 e j i⟩

lemma Clean.coDual (h : x.Clean b) : Clean (coDual x) b :=
  ⟨⟨fun e => by rw [matrix_coDual, Matrix.det_transpose]; exact h.balanced.2 e,
      fun e => by
        rw [← map_inv, matrix_coDual, Matrix.det_transpose, inv_inv]
        exact h.balanced.1 e⟩, h.pole.coDual⟩

end Gauge

variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R]

namespace Coset

def coDual : Coset n E A R → Coset n E A R :=
  lift (fun x => mk A (Gauge.coDual x)) (fun x a => by
    rw [map_mul, ← Gauge.map_coDual, mk_mul_map])

lemma coDual_mk (x : Gauge n E R) :
    coDual (mk A x) = mk A (Gauge.coDual x) := rfl

end Coset

lemma Step.coDual_diag (s : Step n E) (t : Rˣ) :
    Gauge.coDual (s.diag t) = s.rev.diag t := by
  classical
  apply Gauge.matrix_injective
  funext e
  rw [Gauge.matrix_coDual, ← Step.diag_rev, Step.matrix_diag, Matrix.diagonal_transpose]

lemma Step.Modifies.coDual {s : Step n E} {t : Rˣ} {X Y : Coset n E A R}
    (h : s.Modifies t X Y) : s.rev.Modifies t X.coDual Y.coDual :=
  by obtain ⟨x,rfl,rfl⟩ := h
     exact ⟨_,rfl, by rw [Coset.coDual_mk,map_mul,Step.coDual_diag]⟩

end

namespace Step

open _root_.OAI.NumberTheory.Langlands.Witt

variable {n p : ℕ} {E : Type} [Fact p.Prime]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p]

local notation "A" => WittVector p (unitBall K)
local notation "R" => Witt.Frame p K
local notation "B" => WB p K
local notation "M" => MF p K

variable {s : Step n E} {t : Tag p K}
  {X Y : Coset n E (WittVector p (unitBall K)) (Witt.Frame p K)}
  {f f' f'' : Gauge n E (MF p K)} {g g' : s.Edge t.mer} {b c : ℝ}

open Edge

private lemma dual_toMer :
    Coset.toMer X.coDual = (Coset.toMer X).coDual := by cases X; rfl

lemma Renders.coDual (h : s.Renders t f X Y) :
    s.rev.Renders t (Gauge.coDual f) X.coDual Y.coDual :=
  ⟨by rw [dual_toMer, ← h.src]; rfl,
   by rw [dual_toMer, ← h.dst, Coset.coDual_mk,map_mul,coDual_diag]⟩

def Edge.coDual (g : s.Edge t.mer) : s.rev.Edge t.mer :=
  Edge.mk (Gauge.coDual g.src) (Gauge.coDual g.dst) (by
    rw [across_iff_diag_map MF.ofWB_injective
      (show MF.ofWB t.mer = t.merZ.val from rfl),
      Gauge.map_coDual,Gauge.map_coDual, ← coDual_diag, ← map_mul, ← map_mul,g.mer_across])

lemma Changes.coDual (h : Changes g f f') :
    Changes g.coDual (Gauge.coDual f) (Gauge.coDual f') := by
  change _ * Gauge.map MF.ofWB (Gauge.coDual g.src) = _
  rw [Gauge.map_coDual, ← map_mul,h.eqn]

lemma Adapts.coDual (h : s.Adapts t f g) : s.rev.Adapts t (Gauge.coDual f) g.coDual :=
  let ⟨_,h,hp⟩ := h.changes
  h.coDual.adapts hp.coDual

variable [CompleteSpace K]

lemma Edge.notes_coDual (g : s.Edge t.mer) (e : E) (hi : Bool) :
    notes _ _ e hi g.coDual =
      ((notes _ _ e (!hi) g⁻¹).submatrix (s.backIdx e hi) (s.backIdx e hi))ᵀ := rfl

lemma Edge.pitch_coDual (g : s.Edge t.mer) (e : E) (hi : Bool) :
    g.coDual.pitch e hi = -g.pitch e (!hi) := by
  rw [← pitch_inv, pitch, pitch, notes_coDual, Matrix.det_transpose,
    Matrix.det_submatrix_equiv_self]

lemma Twin.coDual (h : s.Twin t f f' b) :
    s.rev.Twin t (Gauge.coDual f) (Gauge.coDual f') b := by
  obtain ⟨g,hg,hb⟩ := twin_iff.mp h
  refine twin_iff.mpr ⟨_,hg.coDual, ?_, ?_⟩
  · intro e hi i j
    rw [notes_coDual]
    exact hb.inv_le ..
  · intro e hi i j
    rw [show g.coDual⁻¹ = (g⁻¹).coDual from rfl, notes_coDual, inv_inv]
    exact hb.le ..

lemma Sound.voltage_coDual (h : s.Sound t f) (hf : f.Balanced) :
    s.rev.voltage t (Gauge.coDual f) = s.voltage t f := by
  obtain ⟨g,hg⟩ := h
  rw [hg.coDual.voltage, hg.voltage, pitch_coDual, neg_eq_iff_add_eq_zero]
  exact pitch_sum_zero (hg.balanced hf) _

end Step
end OAI.NumberTheory.Langlands.LatticeModifications
