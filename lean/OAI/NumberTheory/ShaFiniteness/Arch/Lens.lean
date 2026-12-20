module

public import OAI.NumberTheory.ShaFiniteness.Arch.TestOp
public import OAI.NumberTheory.ShaFiniteness.Arch.Pattern
public import OAI.NumberTheory.ShaFiniteness.Arch.Params
public import OAI.NumberTheory.ShaFiniteness.Arch.Mesh
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import OAI.NumberTheory.RankCircuits.MW.StdFinite
import OAI.NumberTheory.RankCircuits.EC.Extend

/-!
# Localization of the frames

Pass `Jets.Localizes` to spectator matrices and the criterion `Paint.Sharp`.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits EC NSA Pas NumberField

namespace OAI.NumberTheory.ShaFiniteness

variable {E : Geo} {u : Param}

namespace ActData

variable (D : ActData E u)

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

local instance : Countable D.K := (Module.finBasis ℚ D.K).equivFun.injective.countable

@[no_expose] def extC (v : D.View) : AutC :=
  (extend_pair D.K.val.toRingHom v.embedding).choose

def lens (v : D.View) : Pt ≃+ Pt := E.auto (D.extC v)

lemma extC_K (v : D.View) (z : D.K) : D.extC v z = v.embedding z :=
  (extend_pair D.K.val.toRingHom v.embedding).choose_spec z

end ActData

namespace Jets


open Classical

lemma Localizes.inflate {K : Amb} {S A : Type} [Fintype S] [Fintype A] [Nonempty S]
    {d : ℕ} {point : A → Grid d} {t : Pt} {ε τ R : ℝ} {M : Matrix A A K}
    (h : Localizes E u point t ε τ R M) (p : Port S A) :
    Localizes E u (point ∘ p.get) t ε τ R (p.infM M) := by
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


namespace Arch.Frame
open Jets Paint

variable {D : ActData E u} {d : ℕ}

/-- A label at each place, near the test point. Used to pass from
sharpness to matching measurements. -/
def Nearby (D : ActData E u) (s : D.View → Grid d → Grid u.D) (t : Pt) (R : ℝ) : Prop :=
  ∀ v (g : Grid d), dist (D.lens v ((g : Pt)+t)) (s v g : Pt) ≤ R

def Localized (F : Frame D d) (t : Pt) (w ε R : ℝ) : Prop :=
  ∃ src dst : D.View → Grid d → Grid u.D,
    Nearby D src 0 R ∧ Nearby D dst t R ∧
    Sharp F.point (fun v i j => dst v i = src v j) (wet D.script F.raw) w ε

@[internal] private def loc {S : Obj.{0}} [HIdx S] {K : Amb}
    (p : S ⟶ᵢ fixed (Grid d)) (t : Pt) (w ε R : ℝ) (M : HMatrix S S K) (n : ℕˢ)
    (E : Geo) (u : Param) : Prop :=
  ★ᵢ[S](Jets.Localizes E u p t ε (n * (10*w)) R M)

private abbrev MapPair (d : ℕ) (u : Param) := (Grid d → Grid u.D) × (Grid d → Grid u.D)

open Classical in
@[internal] private def capture {S : Obj.{0}} [HIdx S]
    (p : S ⟶ᵢ fixed (Grid d)) (m : HMatrix S S ℂ) (t : Pt) (w ε R : ℝ)
    (n : ℕˢ) (l : Pt ≃+ Pt) (s : Hy (MapPair d u)) (F : HMatrix S S ℂ) : Prop :=
  ★ᵢ[S](
    (∀ g : Grid d, dist (l g) (s.1 g : Pt) ≤ R) ∧
    (∀ g : Grid d, dist (l (g.val + t)) (s.2 g : Pt) ≤ R) ∧
    (F.rank : ℝ) ≤ ε * Fintype.card S ∧
    ∀ x y, ‖(if s.2 (p x) = s.1 (p y) then 0 else m x y) - F x y‖ ≤ Real.exp (-(n * (10*w))))

variable {w ε R : ℝ}

private lemma localized [NeZero d] {F : Frame D d} {t : Pt} (hw : 0 ≤ w)
    (h : loc F.point t w ε R F.raw.matrix D.n E u) :
    Localized F t w ε R := by
  classical
  have aux (v : D.View) :
      ∃ (s : MapPair d u), ∃ A,
        (∀ g : Grid d, dist (D.lens v g) (s.1 g : Pt) ≤ R) ∧
        (∀ g : Grid d, dist (D.lens v (g.val + t)) (s.2 g : Pt) ≤ R) ∧
        (rk A : ℝˢ) ≤ std ε * hcard D.S ∧
        Lip (blocked F.point (fun i j => s.2 i = s.1 j) (wet D.script F.raw v) - A)
          (D.n * std (- (10*w))) := by
    obtain ⟨s,A,hs⟩ : ∃ (s : Hy (MapPair d u)), ∃ A,
        capture F.point (wet D.script F.raw v) t w ε R D.n (D.lens v) s A := by
      unfold wet
      standardize with h
      obtain ⟨s,r,-,s₁,r₁,F,hF,g⟩ := h (D.extC v)
      exact ⟨(s,r),F,s₁,r₁,hF,fun x y => by simpa only [D.extC_K,Matrix.map_apply] using g x y⟩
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


variable [NeZero d] {j k : ℕˢ} (J : ArchKit D.arena)

lemma localized_tor {a : ℝ} (h : LocFits u w d a ε R)
    (p : HP D.S (HCoord d j)) (hd : d ∣ u.D) (hj : Sized D.n j a) (t : u.Γ) :
    Localized (tor J p t) (D.arena.iso t) w ε R := by
  apply localized (hj.pos.le.trans h.2.2.2.1)
  unfold tor
  simp only [ArchKit.torOp, Op.inflate_ofMatrix, Op.matrix_ofMatrix]
  have hl := h.loc_one hj
  have hp := hj.dyadic
  have ne := (inferInstance : Nonempty D.S)
  standardize with hl hp ne
  exact ((J.tor_good d j hd hp t).loc _ _ _ hl).inflate p

lemma localized_formal {a b : ℝ} (h : LocFits u w d a ε R)
    (p : HP D.S (HCoord d j ×ᵢ HFin k)) (hd : d ∣ u.D) (hj : Sized D.n j a)
    (hk : Sized D.n k b) (hb : b ≤ w) :
    Localized (formal J p) 0 w ε R := by
  apply localized (hj.pos.le.trans h.2.2.2.1)
  unfold formal
  simp only [ArchKit.formalOp, Op.inflate_ofMatrix, Op.matrix_ofMatrix]
  have hl := h.loc hj (hk.upper.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (std_strictMono.monotone hb) (Op.cast_nonneg _)) zero_le_two))
  have hp := hj.dyadic
  have ne := (inferInstance : Nonempty D.S)
  standardize with hl hp ne
  exact ((J.formal_good d j hd hp k).loc _ _ _ hl).inflate p

end Arch.Frame
end OAI.NumberTheory.ShaFiniteness
