module

public import OAI.NumberTheory.Langlands.Harmonic.Model
public import OAI.NumberTheory.Langlands.Arena.PolarTensor
import OAI.NumberTheory.Langlands.Harmonic.UnaryPole

/-!
# Paper 3, ring:positive
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open Arena
open scoped InnerProductSpace ComplexConjugate

variable {K : Type} [Group K] [TopologicalSpace K] (H : Harmonic K)

variable {n : ℕ}

/-- Pure product in leg order. -/
def tuft (x : Fin n → H.unary) : H.R n :=
  (List.ofFn fun i : Fin n => H.unary.leg i (x i)).prod

lemma tuft_zero (x : Fin 0 → H.unary) : H.tuft x = 1 := rfl

lemma tuft_one (x : Fin 1 → H.unary) : H.tuft x = x 0 := by
  rw [tuft,List.ofFn_succ,List.prod_cons,List.ofFn_zero,List.prod_nil,mul_one]
  rfl

lemma tuft_succ (x : Fin (n+2) → H.unary) :
    H.tuft x = box (x 0) (H.tuft fun i => x i.succ) := by
  rw [← left_right,tuft,tuft,List.ofFn_succ,List.prod_cons,map_list_prod,List.map_ofFn]
  rfl

@[elab_as_elim]
lemma tuft_induction {P : H.R n → Prop} (w)
    (closed : IsClosed {w | P w})
    (tuft : ∀ x, P (H.tuft x))
    (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ (z : ℂ) x, P x → P (z • x)) : P w := by
  induction n using powRec with
  | zero =>
    exact scalar_smul w ▸ smul (scalarEquiv w) 1 (tuft Fin.elim0)
  | one =>
    simpa only [H.tuft_one] using tuft (fun _ => w)
  | succ n ih =>
    refine H.unary.tensor_induction (H.R (n+1)) w closed (fun x y => ?_) add
    refine ih (P := fun y => P (box x y)) y (closed.preimage (box x).continuous) (fun v => ?_)
      (fun _ _ hx hy => by rw [map_add]; exact add _ _ hx hy)
      (fun _ _ hx => by rw [map_smul]; exact smul _ _ hx)
    simpa [H.tuft_succ] using tuft (Fin.cons x v)

/-- Integration in the Künneth model. -/
def integrate : (n : ℕ) → H.R n →L[ℂ] ℂ :=
  powRec scalarEquiv.toContinuousLinearMap H.q.top (fun _ => weave H.q.top)

lemma integrate_zero : H.integrate 0 = scalarEquiv.toContinuousLinearMap := rfl
lemma integrate_one : H.integrate 1 = H.q.top := rfl
lemma integrate_succ : H.integrate (n+2) = weave H.q.top (H.integrate (n+1)) := rfl

lemma integrate_box (x y) :
    H.integrate (n+2) (box x y) = H.q.top x * H.integrate (n+1) y := weave_box ..

lemma integrate_tuft (x : Fin n → H.unary) :
    H.integrate n (H.tuft x) = ∏ i, H.q.top (x i) := by
  induction n using powRec with
  | zero => rw [Fin.prod_univ_zero]; rfl
  | one => rw [Fin.prod_univ_one,H.tuft_one,H.integrate_one]
  | succ n ih => rw [H.tuft_succ,H.integrate_box,ih,Fin.prod_univ_succ (n := n+1)]

lemma integrate_focus : (H.R n).Focus (H.integrate n) (2*n) := by
  induction n using powRec with
  | zero =>
    intro d x hx hd
    rw [hx.zero (by rw [CGrade.mem_degrees,H.height_R]; omega),map_zero]
  | one =>
    rw [H.integrate_one,Nat.cast_one,mul_one]
    exact Pearl.focus H
  | succ n ih =>
    rw [H.integrate_succ,show (2:ℤ)*(n+2:ℕ) = 2+2*(n+1:ℕ) by omega]
    exact (Pearl.focus H).tensor ih

/-- Product of orientations. -/
def bouquet (n : ℕ) : H.R n := H.tuft fun _ => H.ornt

lemma bouquet_succ : H.bouquet (n+2) = box H.ornt (H.bouquet (n+1)) := tuft_succ ..

lemma bouquet_homog : (H.R n).gr.Homog (2*n) (H.bouquet n) := by
  induction n using powRec with
  | zero =>
    rw [bouquet,tuft_zero,Nat.cast_zero,mul_zero]
    exact (H.R 0).homog_one
  | one =>
    rw [bouquet,tuft_one,Nat.cast_one,mul_one]
    exact H.homog_ornt
  | succ n ih =>
    rw [bouquet_succ,show (2:ℤ)*(n+2:ℕ) = 2+2*(n+1:ℕ) by omega]
    exact homog_box H.homog_ornt ih

lemma integrate_bouquet : H.integrate n (H.bouquet n) = 1 := by
  simp [bouquet,H.integrate_tuft]

lemma reconstruct_top {x} (hx : (H.R n).gr.Homog (2*n) x) :
    H.integrate n x • H.bouquet n = x := by
  induction n using powRec with
  | zero => exact scalar_smul x
  | one =>
    rw [bouquet,tuft_one,H.integrate_one,H.smul_ornt]
    exact (H.q.eq_last hx).symm
  | succ n ih =>
    refine box_homog_cases (A := H.unary) (B := H.R (n+1)) x hx
      (isClosed_eq (by fun_prop) continuous_id)
      (fun d e x y hx hy h => ?_) (fun _ _ hx hy => by simp [add_smul,hx,hy])
    rcases lt_trichotomy d 2 with hd|rfl|hd
    · rw [hy.zero_high (by rw [H.height_R]; omega)]
      simp
    · have : e = 2*(n+1:ℕ) := by omega
      subst e
      rw [bouquet_succ,H.integrate_box,mul_smul,← map_smul,ih hy]
      change H.q.top x • box.flip y H.ornt = _
      rw [← map_smul,H.smul_ornt,← H.q.eq_last hx]
      rfl
    · rw [hx.zero_high (by rw [H.height_unary]; omega)]
      simp

/-- Lefschetz element. -/
def ellR (c : Fin n → ℝ) : H.R n := ∑ i, (c i : ℂ) • H.e i

lemma ellR_one (c : Fin 1 → ℝ) : H.ellR c = H.q.last (c 0) := by
  rw [ellR,Fin.sum_univ_one]
  exact H.smul_ornt _

lemma ellR_succ (c : Fin (n+2) → ℝ) :
    H.ellR c = left H.unary (H.R (n+1)) (H.q.last (c 0)) +
      right H.unary (H.R (n+1)) (H.ellR (fun i => c i.succ)) := by
  rw [ellR,Fin.sum_univ_succ,ellR, ← H.smul_ornt,map_sum]
  simp only [map_smul]
  rfl

abbrev CrystalR (n : ℕ) := (H.R n).Crystal (H.jR n) (H.integrate n)

/-- Characterization of the Hilbert completion by its inner product
on the dense span of pure tensors. -/
def Tufted (C : H.CrystalR n) :=
  ∀ x y, ⟪C.i (H.tuft x),C.i (H.tuft y)⟫_ℂ = ∏ i, ⟪x i,y i⟫_ℂ

private def scalarHil : Hil where
  toArena := scalar
  ip := inner ℂ (E := ℂ)
  norm_sq := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (E := ℂ)
  symm := InnerProductSpace.conj_inner_symm (𝕜 := ℂ) (E := ℂ)
  add := InnerProductSpace.add_left (𝕜 := ℂ) (E := ℂ)
  smul := InnerProductSpace.smul_left (𝕜 := ℂ) (E := ℂ)

private def tiny : H.CrystalR 0 := scalarHil.clear (H.jR 0) (H.integrate 0)

private def tinyPole : H.tiny.Polar 0 0 where
  w := .refl _ _
  ample := by simp
  reverse {d x} hx := by
    by_cases hd : d = 0
    · subst d; exact hx
    · rw [hx.zero (by rw [CGrade.mem_degrees,H.height_R]; omega)]
      simp
  bruhat x := by
    have : (H.R 0).expo 0 = 1 := by simpa using (H.R 0).expo_sq (a := 0) (mul_zero _)
    rw [neg_zero,this]
    simp
  big := .refl _ _
  big_i _ := rfl
  s := .refl _ _
  polar {d x} hx y := by
    by_cases hd : d = 0
    · subst d
      rw [show turn 0 = 1 by simp [turn],one_mul]
      have hj : H.jR 0 y = conj (scalarEquiv y) • (1:H.R 0) := by
        conv_lhs => rw [← scalar_smul y]
        rw [map_smulₛₗ,map_one]
      rw [hj,mul_smul_comm,mul_one,map_smul]
      change conj (scalarEquiv y) * scalarEquiv x = ⟪scalarEquiv y,scalarEquiv x⟫_ℂ
      rw [RCLike.inner_apply,mul_comm]
    · rw [hx.zero (by rw [CGrade.mem_degrees,H.height_R]; omega)]
      simp

private theorem exists_polar :
    ∃ C : H.CrystalR n, H.Tufted C ∧
      ∀ c : Fin n → ℝ, (∀ i, 0 < c i) → Nonempty (C.Polar n (H.ellR c)) := by
  induction n using powRec with
  | zero =>
    refine ⟨H.tiny,fun x y => ?_,fun c _ => ?_⟩
    · rw [H.tuft_zero,H.tuft_zero,Fin.prod_univ_zero]
      change ⟪(1:ℂ),1⟫_ℂ = 1
      simp
    · rw [ellR,Fin.sum_univ_zero,Nat.cast_zero]
      exact ⟨H.tinyPole⟩
  | one =>
    refine ⟨H.unaryCrystal,fun x y => ?_,fun c h => ?_⟩
    · rw [H.tuft_one,H.tuft_one,Fin.prod_univ_one]
      rfl
    · rw [ellR_one]
      exact ⟨H.unaryPole (h 0)⟩
  | succ n ih =>
    obtain ⟨D, hD, pole⟩ := ih
    obtain ⟨F,⟨r⟩⟩ := H.unaryHil.link D H.unaryJ H.q.top H.unary_supports
    change Crystal.Bridge H.unaryCrystal D F at r
    have hj : H.jR (n+2) = tensMap H.unaryJ (H.jR (n+1)) := powMap_succ _
    unfold Tufted CrystalR
    rw [hj,H.integrate_succ]
    refine ⟨F, fun x y => ?_, fun c hc => ?_⟩
    · rw [H.tuft_succ,H.tuft_succ,r.inner_box,hD,Fin.prod_univ_succ (n := n+1)]
      rfl
    · obtain ⟨q⟩ := pole (fun i => c i.succ) (fun _ => hc _)
      rw [H.ellR_succ, show ((n+2:ℕ):ℤ) = 1+(n+1:ℕ) by omega]
      exact ⟨r.tensor (H.unaryPole (hc 0)) q (Pearl.focus H)⟩

/-- Paper 3, ring:positive. The ring here is the explicit Künneth model,
identified with the geometric ring by ring:kunneth.

Integration is normalized via `integrate_bouquet` (`bouquet` is the ordered
product of the legs' orientations), homogeneous via `integrate_focus`,
and identifies the top degree with ℂ by `reconstruct_top`.
`CrystalR` includes a dense injective bounded graded ring map into a second
completion with Hilbert metric, integral and signed real structure.
Its Hilbert inner product formula on ordered external products is `Tufted`;
these have dense span by `tuft_induction`.
`Arena.Positive` gives strict positivity on primitives, topological Lefschetz
and nondegeneracy. Continuity is part of `Arena` multiplication and the
integrals. In the Hilbert completion even perfectness holds. -/
theorem polarized (n : ℕ) :
    ∃ C : H.CrystalR n, H.Tufted C ∧ C.toArena.Perfect C.vol n ∧
      ∀ c : Fin n → ℝ, (∀ i, 0 < c i) →
        (H.R n).Positive (H.jR n) (H.integrate n) n (H.ellR c) ∧
        C.toArena.Positive C.op C.vol n (C.i (H.ellR c)) := by
  obtain ⟨C, hC, p⟩ := H.exists_polar (n := n)
  refine ⟨C,hC,?_,fun c hc => ?_⟩
  · obtain ⟨q⟩ := p _ (fun _ => zero_lt_one)
    exact q.perfect H.integrate_focus
  · obtain ⟨q⟩ := p c hc
    exact ⟨q.positive,q.positive_extend⟩

end OAI.NumberTheory.Langlands.Harmonic
