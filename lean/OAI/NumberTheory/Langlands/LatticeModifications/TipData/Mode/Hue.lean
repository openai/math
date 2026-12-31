module

public import OAI.NumberTheory.Langlands.LatticeModifications.TipData.Mode

/-!
# Divided paint at a mode

Ring-independent algebra for the determinant of each cleared
comparison. `Hue` says this factors modulo the leg's tag as the
proposed monomial times a specified unit. We include across-edge
compatibility, ensuring multiplication on the relevant block.

The last lemma controls the multiplicative change in hue along
frame changes from one painted square to another, up to a
factor of the second monomial. Hence if that monomial cancels,
we get compatibility even for divided paint.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.TipData.Mode

open Exchange
open Gauge (matrix)

variable {n : ℕ} {E : Type} {a : TipData n E}
  {A B : Type} [CommRing A] [CommRing B]
  (m : a.Mode)

structure Hue (d : Square n E A) (γ α ink z : A) : Prop where
  across : ∃ Y, m.step.Across (m.pick γ α) (m.acrylic d γ α) Y
  factor : m.pick γ α ∣ m.bead d γ α - ink * z
  unit : ∃ w, m.pick γ α ∣ z * w - 1

variable {m} {d d' : Square n E A} {γ α ink z : A}

lemma Hue.map (h : m.Hue d γ α ink z) (f : A →+* B) :
    m.Hue (d.map f) (f γ) (f α) (f ink) (f z) where
  across := by
    obtain ⟨_,k⟩ := h.across
    rw [pick_map,acrylic_map]
    exact ⟨_,k.map f⟩
  factor := by
    rw [pick_map,bead_map,← map_mul,← map_sub]
    exact map_dvd f h.factor
  unit := by
    obtain ⟨w,e⟩ := h.unit
    refine ⟨f w,?_⟩
    rw [pick_map]
    simpa using map_dvd f e

lemma Hue.special (h : m.Hue d γ α ink z) (f : A →+* B) (e : f (m.pick γ α) = 0) :
    f (m.bead d γ α) = f ink * f z ∧ IsUnit (f z) := by
  obtain ⟨w,u⟩ := h.unit
  have em := map_dvd f h.factor
  have um := map_dvd f u
  rw [e,zero_dvd_iff,map_sub,map_mul,sub_eq_zero] at em um
  rw [map_one] at um
  exact ⟨em,isUnit_iff_exists_inv.mpr ⟨_,um⟩⟩

private lemma K' {x y : Step n E}
    {P : x.Edge γ} {Q U : y.Edge α} {V : x.Edge γ}
    (h : d.Coheres d' P Q U V) :
    matrix Q.src * d.K' x γ = d'.K' x γ * matrix U.src := by
  have e : matrix Q.src * matrix d.g⁻¹ = matrix d'.g⁻¹ * matrix P.dst := by
    rw [← map_mul,← map_mul]
    congr 1
    rw [mul_inv_eq_iff_eq_mul,mul_assoc,h.g,inv_mul_cancel_left]
  rw [Square.K',Square.K',← mul_assoc,← mul_assoc,e,
    mul_assoc _ _ (x.rev.shrink γ),← P.across.2]
  simp only [mul_assoc]
  rw [← map_mul,h.a,map_mul]

variable (m)

def src {σ : Type*} (old new : σ) : σ := if m.back then new else old
def dst {σ : Type*} (old new : σ) : σ := if m.back then old else new

lemma map_src {σ : Type*} {τ : Type*} (f : σ → τ) (x y : σ) :
    f (m.src x y) = m.src (f x) (f y) := by unfold src; split <;> rfl

lemma map_dst {σ : Type*} {τ : Type*} (f : σ → τ) (x y : σ) :
    f (m.dst x y) = m.dst (f x) (f y) := by unfold dst; split <;> rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma coerces_acrylic
    {P : a.x.Edge γ} {Q U : a.y.Edge α} {V : a.x.Edge γ}
    (h : d.Coheres d' P Q U V) :
    let G := m.pick P.src Q.src
    let H := m.pick V.src U.src
    matrix (m.dst G H) * m.acrylic d γ α =
      m.acrylic d' γ α * matrix (m.src G H) := by
  cases m with
  | left => exact K' h.swap
  | right => exact h.K
  | dab =>
    simp only [pick,src,dst,back,acrylic]
    split
    · exact K' h
    · exact h.K

def blockDet (G : Gauge n E A) : A :=
  (m.step.block m.e m.high (matrix G)).det

variable {m}

lemma Hue.wash {ink' z' r : A}
    (h : m.Hue d γ α ink z) (h' : m.Hue d' γ α ink' z') (hr : ink = r * ink')
    {G H : Gauge n E A}
    (ag : ∃ X, m.step.Across (m.pick γ α) (matrix G) X)
    (ah : ∃ X, m.step.Across (m.pick γ α) (matrix H) X)
    (co : matrix (m.dst G H) * m.acrylic d γ α =
          m.acrylic d' γ α * matrix (m.src G H)) :
    m.pick γ α ∣ ink' *
      (m.dst (m.blockDet G) (m.blockDet H) * (r * z) -
        z' * m.src (m.blockDet G) (m.blockDet H)) := by
  obtain ⟨_,ad⟩ : ∃ X, m.step.Across (m.pick γ α) (matrix (m.dst G H)) X := by
    unfold dst; split <;> assumption
  obtain ⟨_,as'⟩ : ∃ X, m.step.Across (m.pick γ α) (matrix (m.src G H)) X := by
    unfold src; split <;> assumption
  obtain ⟨_,ac⟩ := h.across
  obtain ⟨_,ac'⟩ := h'.across
  let f := Ideal.Quotient.mk (Ideal.span {m.pick γ α})
  have e : f (m.pick γ α) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have k : f (m.blockDet (m.dst G H)) * f (m.bead d γ α) =
      f (m.bead d' γ α) * f (m.blockDet (m.src G H)) := by
    unfold blockDet bead
    rw [← ad.map_det_block_mul ac e,co,ac'.map_det_block_mul as' e]

  rw [(h.special f e).1,(h'.special f e).1,hr,mul_comm r,map_mul,mul_assoc (f ink'),
    map_dst m (m.blockDet),map_src m (m.blockDet)] at k
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem,
    map_mul,map_sub,mul_sub,sub_eq_zero]
  simp only [map_mul]
  rw [mul_left_comm,k,mul_assoc]

end OAI.NumberTheory.Langlands.LatticeModifications.TipData.Mode
