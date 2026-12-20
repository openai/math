module

public import OAI.NumberTheory.ShaAV.SF.Arch.TestOp
public import OAI.NumberTheory.ShaAV.SF.Arch.Pattern
public import OAI.NumberTheory.ShaAV.SF.Arch.Params
public import OAI.NumberTheory.ShaFiniteness.Arch.Mesh
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import OAI.NumberTheory.RankCircuits.MW.StdFinite

/- Modified from ShaFiniteness.Arch.Lens; see also credits in ShaFiniteness. -/

/-!
# Localization of the frames

Pass `Jets.LocalizesV` to spectator matrices and the criterion `Paint.Sharp`.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits NSA Pas NumberField

namespace OAI.NumberTheory.ShaFiniteness

variable {u : ParamV}

namespace ActDataV

variable (D : ActDataV u)

abbrev View := InfinitePlace D.K

instance : IsTotallyComplex D.K where
  isComplex v := by
    rw [← InfinitePlace.not_isReal_iff_isComplex]
    intro h
    obtain ⟨i,hi⟩ := D.arena.imag
    replace hi := congrArg (InfinitePlace.embedding_of_isReal h) hi
    rw [map_pow, map_neg, map_one] at hi
    exact (sq_nonneg _ |>.trans_eq hi).not_gt (by norm_num)

instance : IsTotallyComplex D.script.K :=
  inferInstanceAs (IsTotallyComplex D.K)

def lens (v : D.View) : Xtor u.dim ≃+ Xtor u.dim := D.arena.lens v.embedding

end ActDataV

namespace Jets

open Classical

variable {K : Amb} [NumberField K] [IsGalois ℚ K] {B : ArenaV u K}
  {A : Type} [Fintype A] {d : ℕ} {point : A → u.Grid d} {t : Xtor u.dim}
  {ε τ R : ℝ} {M : Matrix A A K}

lemma LocalizesV.weaken (h : LocalizesV B point t ε τ R M) {τ' R' : ℝ}
    (hτ : τ' ≤ τ) (hR : R ≤ R') : LocalizesV B point t ε τ' R' M := by
  intro e
  obtain ⟨s,r,hs,h₁,h₂,F,hr,hb⟩ := h e
  refine ⟨s,r,hs,fun g => (h₁ g).trans hR, fun g => (h₂ g).trans hR,
    F,hr,fun x y => (hb x y).trans ?_⟩
  gcongr

lemma LocalizesV.inflate {S : Type} [Fintype S] [Nonempty S]
    (h : LocalizesV B point t ε τ R M) (p : Port S A) :
    LocalizesV B (point ∘ p.get) t ε τ R (p.infM M) := by
  intro e
  obtain ⟨s,r,hs,hs₁,hs₂,F,hr,hb⟩ := h e
  refine ⟨s,r,hs,hs₁,hs₂,p.infM F,?_,fun x y => ?_⟩
  · have : Nonempty A := (inferInstance : Nonempty S).map p.get
    apply le_of_mul_le_mul_right _ (show 0 < (Nat.card A : ℝ) by exact_mod_cast Nat.card_pos)
    rw [← Nat.cast_mul, p.rank_infM, Nat.cast_mul, mul_right_comm ε,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    gcongr
  · by_cases hc : p.Fiber x y
    · simpa [Port.infM,Port.vary,hc] using hb (p.get x) (p.get y)
    · simp [Port.infM,Port.vary,hc,Real.exp_nonneg]

end Jets

namespace Arch.FrameV
open Jets Paint

variable {D : ActDataV u} {d : ℕ}

/-- A label at each place, near the test point. Used to pass from
sharpness to matching measurements. -/
def Nearby (D : ActDataV u) (s : D.View → u.Grid d → u.Grid u.D) (t : Xtor u.dim) (R : ℝ) : Prop :=
  ∀ v (g : u.Grid d), dist (D.lens v ((g : Xtor u.dim)+t)) (s v g : Xtor u.dim) ≤ R

def Localized (F : FrameV D d) (t : Xtor u.dim) (w ε R : ℝ) : Prop :=
  ∃ src dst : D.View → u.Grid d → u.Grid u.D,
    Nearby D src 0 R ∧ Nearby D dst t R ∧
    Sharp F.point (fun v i j => dst v i = src v j) (wet D.script F.raw) w ε

@[internal] private def loc {S : Obj.{0}} [HIdx S] {K : Amb}
    (p : S ⟶ᵢ fixed (u.Grid d)) (t : Xtor u.dim) (w ε R : ℝ) (M : HMatrix S S K) (n : ℕˢ)
    [NumberField K] [IsGalois ℚ K] (B : ArenaV u K) : Prop :=
  ★ᵢ[S](Jets.LocalizesV B p t ε (n * (10*w)) R M)

private abbrev MapPair (d : ℕ) (u : ParamV) := (u.Grid d → u.Grid u.D) × (u.Grid d → u.Grid u.D)

open Classical in
@[internal] private def capture {S : Obj.{0}} [HIdx S]
    (p : S ⟶ᵢ fixed (u.Grid d)) (m : HMatrix S S ℂ) (t : Xtor u.dim) (w ε R : ℝ)
    (n : ℕˢ) (l : Xtor u.dim ≃+ Xtor u.dim) (s : Hy (MapPair d u)) (F : HMatrix S S ℂ) : Prop :=
  ★ᵢ[S](
    (∀ g : u.Grid d, dist (l g) (s.1 g : Xtor u.dim) ≤ R) ∧
    (∀ g : u.Grid d, dist (l (g.val + t)) (s.2 g : Xtor u.dim) ≤ R) ∧
    (F.rank : ℝ) ≤ ε * Fintype.card S ∧
    ∀ x y, ‖(if s.2 (p x) = s.1 (p y) then 0 else m x y) - F x y‖ ≤ Real.exp (-(n * (10*w))))

variable {w ε R : ℝ}

private lemma localized [NeZero d] {F : FrameV D d} {t : Xtor u.dim} (hw : 0 ≤ w)
    (h : loc F.point t w ε R F.raw.matrix D.n D.arena) :
    Localized F t w ε R := by
  classical
  have aux (v : D.View) :
      ∃ (s : MapPair d u), ∃ A,
        (∀ g : u.Grid d, dist (D.lens v g) (s.1 g : Xtor u.dim) ≤ R) ∧
        (∀ g : u.Grid d, dist (D.lens v (g.val + t)) (s.2 g : Xtor u.dim) ≤ R) ∧
        (rk A : ℝˢ) ≤ std ε * hcard D.S ∧
        Lip (blocked F.point (fun i j => s.2 i = s.1 j) (wet D.script F.raw v) - A)
          (D.n * std (- (10*w))) := by
    obtain ⟨s,A,hs⟩ : ∃ (s : Hy (MapPair d u)), ∃ A,
        capture F.point (wet D.script F.raw v) t w ε R D.n (D.lens v) s A := by
      unfold wet
      standardize with h
      obtain ⟨s,r,-,s₁,r₁,F,hF,g⟩ := h v.embedding
      exact ⟨(s,r),F,s₁,r₁,hF,g⟩
    obtain ⟨s,rfl⟩ := MW.StdFinite.surj s
    refine ⟨s,A,?_,?_,?_,?_⟩
    · intro g; by_contra H; standardize with hs; exact H (hs.1 g)
    · intro g; by_contra H; standardize with hs; exact H (hs.2.1 g)
    · standardize with hs
      rw [Nat.card_eq_fintype_card]
      exact hs.2.2.1
    · standardize with hs
      intro x y
      simp only [mul_neg,Matrix.sub_apply,Matrix.of_apply]
      split_ifs with e <;> simpa only [e,↓reduceIte] using hs.2.2.2 x y

  choose s A hs hr ht he using aux
  refine ⟨fun v => (s v).1,fun v => (s v).2,fun v g => by simpa using hs v g,hr,A,ht,?_⟩
  exact Rate.mono (c := -(10*w)) (fun v => ⟨_,he v,Paint.st_std D.script _⟩) (by linarith)

variable [NeZero d] {j k : ℕˢ} (J : ArchKitV D.arena)

lemma localized_tor {a : ℝ} (h : LocFitsV u w d a R)
    (p : HP D.S (HCoordV u d j)) (hd : d ∣ u.D) (hj : Sized D.n j a) (t : u.Γ) :
    Localized (tor J p t) (D.arena.iso t) w (torFluxV u) R := by
  apply localized h.2.1
  unfold tor
  simp only [ArchKitV.torOp, Op.inflate_ofMatrix, Op.matrix_ofMatrix]
  have hl := hj.lower
  have hp := hj.dyadic_atTop (J.tor_good d hd h.1)
  have ne := (inferInstance : Nonempty D.S)
  standardize with hl hp ne
  refine ((hp t).loc.weaken ?_ h.2.2.1).inflate p
  have hL := u.L_pos
  apply le_trans (mul_le_mul_of_nonneg_left h.2.2.2 (by positivity))
  rw [← mul_assoc]
  gcongr

lemma localized_formal {s : ℝ} (hs : 0 < s)
    (p : HP D.S (HCoordV u d j ×ᵢ HFin k)) (hd : d = u.D)
    (hj : Sized D.n j (s * u.P^Param.C / (u.D:ℝ)^2))
    (hk : Sized D.n k (s*u.L^2)) (axis : Fin u.dim) :
    Localized (formal J p axis) 0 (widthV u s) (fluxV u) (radiusV u) := by
  subst d
  apply localized (by money)
  unfold formal
  simp only [ArchKitV.formalOp, Op.inflate_ofMatrix, Op.matrix_ofMatrix]
  have hl := hj.lower
  have ht := hk.upper
  have hp := hj.dyadic_atTop J.formal_good
  have ne := (inferInstance : Nonempty D.S)
  standardize with hl ht hp ne
  refine (((hp k axis).loc ?_).weaken ?_ le_rfl).inflate p <;>
    unfold formalTauV <;> money

end Arch.FrameV
end OAI.NumberTheory.ShaFiniteness
