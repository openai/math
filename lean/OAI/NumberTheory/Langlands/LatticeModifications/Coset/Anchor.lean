module

public import OAI.NumberTheory.Langlands.LatticeModifications.Coset.Close
public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Witt
public import OAI.NumberTheory.Langlands.Witt.Frame.FrameFil
import OAI.NumberTheory.Langlands.WittVector.Unit

/-! # Countable depth anchors -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Coset

open ArithmeticGeometry.Langlands

open TopologicalSpace _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime]
  {K : Type} [NormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p]
  {n : ℕ} {E : Type}

local notation "R" => Frame p K
local notation "A" => WittVector p (unitBall K)
local notation "U" => Frame.fil p K
local notation "I" => Frame.ideal p K

section

variable [SeparableSpace K]

lemma exists_digits : ∃ d : ℤ → ℕ → R,
    ∀ s i, ∀ x ∈ U s i, ∃ a, x - d i a ∈ U s (i+1) := by
  let v := denseSeq (unitBall K)
  refine ⟨fun i a => Frame.of (Laurent.pz p _ i * Laurent.of (WittVector.teichmuller p (v a))), ?_⟩
  intro s i x hx
  obtain ⟨y,hy,he⟩ := Frame.mem_fil.mp hx
  obtain ⟨w,rfl⟩ := Laurent.fil_iff.mp hy
  let b := WittVector.constantCoeff w
  obtain ⟨a,ha⟩ := (denseRange_denseSeq _).exists_dist_lt b (pRad_pos p s)
  let c := b - v a
  let z := w - WittVector.teichmuller p (v a) - WittVector.teichmuller p c
  refine ⟨a, Frame.mem_fil.mpr ⟨Laurent.pz p _ i * Laurent.of z, ?_, ?_⟩⟩
  · rw [Laurent.fil_pz_mul]
    intro j hj
    rcases lt_or_eq_of_le (show j ≤ 0 by omega) with h|rfl
    · exact Laurent.fil_of z _ h
    rw [← Int.natCast_zero, Laurent.digit_of_nat,WittVector.digit_zero_eq]
    change WittVector.constantCoeff z = 0
    unfold z
    rw [map_sub,map_sub]
    simp [c,b]
  · have hc : Laurent.teich p c ∈ Laurent.bracket p K s :=
      Laurent.teich_mem_bracket.mpr (show ‖c‖ ≤ pRad p s by
        rw [dist_eq_norm] at ha
        exact ha.le)
    unfold z
    rw [map_sub,map_sub,mul_sub,mul_sub,map_sub,map_sub]
    rw [← sub_add, sub_sub_sub_cancel_right]
    exact add_mem he (Frame.of_mem_ideal.mpr (Ideal.mul_mem_left _ _ hc))

lemma exists_net : ∃ d : List (ℤ × ℕ) → R,
    ∀ x : R, ∀ s i, ∃ l, x - d l ∈ U s i := by
  obtain ⟨d,hd⟩ := exists_digits (p:=p) (K:=K)
  refine ⟨fun l => (l.map (Function.uncurry d)).sum, ?_⟩
  intro x s i
  obtain ⟨j,h⟩ := Frame.exists_fil x s
  rcases le_total i j with e|e
  · exact ⟨[], by simpa using Frame.fil_anti le_rfl e h⟩
  obtain ⟨a,ha⟩ : ∃ a : ℕ, i = j + a := ⟨(i-j).toNat,by omega⟩
  subst i
  clear e
  induction a with
  | zero => exact ⟨[],by simpa⟩
  | succ a ih =>
    obtain ⟨l,hl⟩ := ih
    obtain ⟨b,hb⟩ := hd _ _ _ hl
    exact ⟨(j+a,b)::l, by simpa [sub_sub,add_assoc,add_comm,Function.uncurry] using hb⟩

end

open Gauge

lemma close_one {s : ℝ} (z : Gauge n E R)
    (h : ∀ e i j, (matrix z - 1) e i j ∈ U s 1) :
    Close (I s) (mk A (1 : Gauge n E R)) (mk A z) := by
  have aux : ∀ e i j, ∃ w : A, (matrix z - 1) e i j - algebraMap A R (p * w) ∈ I s := by
    intro e i j
    obtain ⟨y,hy,he⟩ := Frame.mem_fil.mp (h e i j)
    obtain ⟨w,rfl⟩ := Laurent.fil_iff.mp hy
    refine ⟨w,?_⟩
    rw [Frame.algebraMap_eq,map_mul Laurent.of,map_natCast]
    rwa [Laurent.pz_one] at he
  choose w hw using aux
  let m (e : E) : Matrix (Fin n) (Fin n) A := 1 + .of fun i j => p * w e i j
  have unit (e) : IsUnit (m e) := by
    let f : A →+* unitBall K := WittVector.constantCoeff
    have hu : (m e).map f = 1 := by
      ext i j
      simp only [m, Matrix.map_apply, Matrix.add_apply,Matrix.of_apply,
        map_add, map_mul, map_natCast]
      simp [Matrix.one_apply]
    rw [Matrix.isUnit_iff_isUnit_det,WittVector.isUnit_iff_coeff_zero]
    change IsUnit (f _)
    rw [RingHom.map_det]
    change IsUnit ((m e).map f).det
    rw [hu,Matrix.det_one]; exact isUnit_one
  rw [close_mk]
  refine ⟨fun e => (unit e).unit,?_⟩
  rw [one_mul]
  symm
  apply congr_iff.mpr
  intro e i j
  change matrix z e i j - algebraMap A R
    ((1 : Matrix (Fin n) (Fin n) A) i j + p * w e i j) ∈ I s
  rw [map_add,← sub_sub,
    show algebraMap A R ((1 : Matrix (Fin n) (Fin n) A) i j) =
      (1 : Matrix (Fin n) (Fin n) R) i j by simp [Matrix.one_apply]]
  exact hw e i j

variable [Finite E]

lemma close_of_fil (x : Gauge n E R) (s : ℝ) :
    ∃ a : ℤ, ∀ y : Gauge n E R,
      (∀ e i j, matrix y e i j - matrix x e i j ∈ U s a) →
      Close (I s) (mk A x) (mk A y) := by
  choose t ht using fun u : E × Fin n × Fin n =>
    Frame.exists_fil (matrix x⁻¹ u.1 u.2.1 u.2.2) s
  obtain ⟨b,hb⟩ := (Set.finite_range t).bddBelow
  refine ⟨1-b, ?_⟩
  intro y h
  have z := close_one (s:=s) (x⁻¹*y)
  rw [show matrix (x⁻¹*y) - 1 = matrix x⁻¹ * (matrix y - matrix x) by
    rw [mul_sub,← map_mul,← map_mul,inv_mul_cancel,map_one]] at z
  have hz : Close (I s) (mk A (1 : Gauge n E R)) (mk A (x⁻¹*y)) := by
    apply z
    intro e i j
    rw [Pi.mul_apply,Matrix.mul_apply]
    apply sum_mem
    intro k _
    exact Frame.fil_anti le_rfl (by have := hb (Set.mem_range_self (e,i,k)); omega)
      (Frame.mul_mem_fil (ht (e,i,k)) (h e k j))

  have H : Close (I s) (mk A (x*1)) (mk A (x*(x⁻¹*y))) :=
    hz.smul (Congr.refl (I s) x)
  simpa using H

lemma exists_anchor [SeparableSpace K] :
    ∃ c : ℕ → Coset n E A R, ∀ x : Coset n E A R, ∀ s : ℝ, ∃ t, Close (I s) x (c t) := by
  classical
  obtain ⟨d,hd⟩ := exists_net (p:=p) (K:=K)
  let T := ℕ × ℤ × (E → Fin n → Fin n → List (ℤ × ℕ))
  let Good (t : T) (y : Gauge n E R) : Prop :=
    ∀ e i j, matrix y e i j - d (t.2.2 e i j) ∈ U t.1 t.2.1
  choose c hc using show ∀ t, ∃ y, (∃ x, Good t x) → Good t y by
    intro t
    by_cases h : ∃ x, Good t x
    · exact ⟨_,fun _ => h.choose_spec⟩
    · exact ⟨1,fun e => (h e).elim⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat T
  refine ⟨fun t => mk A (c (f t)), ?_⟩
  intro x s
  cases x with | mk x =>
    obtain ⟨m,hm⟩ := exists_nat_ge s
    obtain ⟨a,ha⟩ := close_of_fil x m
    choose l hl using fun e i j => hd (matrix x e i j) m a
    obtain ⟨t,ht⟩ := hf (m,a,l)
    refine ⟨t,Close.mono (ha _ ?_) (Frame.ideal_anti hm)⟩
    rw [ht]
    intro e i j
    simpa using sub_mem (hc (m,a,l) ⟨x,hl⟩ e i j) (hl e i j)

open Classical in
/-- Countable anchor centers, dense for all positive depths (if K separable). -/
def anchor : ℕ → Coset n E A R :=
  if _ : SeparableSpace K then exists_anchor.choose else fun _ => mk A 1

lemma anchor_dense [SeparableSpace K] (x : Coset n E A R) (s : ℝ) :
    ∃ t : ℕ, Close (Tags.depth p K s) x (anchor t) := by
  unfold anchor
  rw [dite_eq_left (inferInstance : SeparableSpace K)]
  exact exists_anchor.choose_spec x _

/-- Through depth s, agrees with one of the first t+1 fixed centers. -/
def Anchored (x : Coset n E A R) (s : ℝ) (t : ℕ) : Prop :=
  ∃ i ≤ t, Close (Tags.depth p K s) x (anchor i)

lemma exists_anchored [SeparableSpace K] (x : Coset n E A R) (s : ℝ) :
    ∃ t, Anchored x s t :=
  (anchor_dense x s).imp fun _ h => ⟨_,le_rfl,h⟩

lemma Anchored.mono {x : Coset n E A R} {s s' : ℝ} {t t'}
    (h : x.Anchored s t) (hs : s' ≤ s) (ht : t ≤ t') : x.Anchored s' t' := by
  obtain ⟨i,hi,hx⟩ := h
  refine ⟨i,hi.trans ht,hx.mono (Frame.ideal_anti ?_)⟩
  have : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  exact div_le_div_of_nonneg_right hs (Real.log_nonneg this)

end OAI.NumberTheory.Langlands.LatticeModifications.Coset
