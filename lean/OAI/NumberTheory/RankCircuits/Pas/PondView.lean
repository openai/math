/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.PondLayer
public import OAI.NumberTheory.RankCircuits.Flags.View

/-! Private PP² view formulas. -/

public section
@[expose] noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth
variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC}

namespace Arena.Obj
open HX.Obj
variable (V : C.View g) {X Y : V.carrier.Flag} {hx : X.Fits g} {hy : Y.Fits g}

theorem chordSq_project : (V.project X hx).d (V.project Y hy) ^ 2 = V.read (X.chordSq Y) := by
  rw [Pt.d_sq, ← Pt.pair_self, ← Pt.pair_self, pair_project, pair_project, pair_project, Flag.chordSq_eq]
  have xa := V.small_pair hx hx
  have ya := V.small_pair hy hy
  have z := V.small_pair hx hy
  rw [two_mul, two_mul, ←V.read_add z z, ←V.read_add xa ya, ←V.read_sub (by rtrop) (by rtrop)]

theorem pondSq_project :
    (V.project X hx).tail (V.project Y hy) 0 ^ 2 = V.read (X.pondSq Y) := by
  rw [Pt.tail, Pt.shift_zero, ← project_sup, chordSq_project, Flag.pondSq_eq]

end Arena.Obj


namespace HX.Chart
open HX.Obj
variable (V : C.Chart g) {X Y : V.carrier.Flag}

theorem small_chordSq (hx : X.Fits g) (hy : Y.Fits g) : V.Small (X.chordSq Y) := by
  rw [Flag.chordSq_eq,two_mul]
  rtrop only [V.small_pair hx hy,V.small_pair hx hx,V.small_pair hy hy]

theorem small_pondSq (hx : X.Fits g) (hy : Y.Fits g) : V.Small (X.pondSq Y) := by
  rw [Flag.pondSq_eq]
  exact V.small_chordSq (hx.sup hy) hy

end HX.Chart

namespace HX.Obj.Flag
open Piece.Layer
variable {V W : C.Obj} {X : V.Flag} {Y : W.Flag}

theorem Fits.stain_eq_zero (hx : X.Fits g) (hy : Y.Fits g) {s : G.R} {t u}
    (far : ¬ bothSmall s t u)
    (m : g.v ≼ₐ[s.val] 1 := by rtrop)
    {f : V ⟶ₕ W} : X.stain f Y t u = 0 := by
  obtain ⟨_,ma,x⟩ := hx
  obtain ⟨_,mb,y⟩ := hy
  unfold bothSmall at far
  by_contra z
  trop only [ma,mb,m,far,X.stain_support f Y x y z]


variable {κD : HX.Sig G} {D : HX G κD} {V' W' : D.Obj} {X' : V'.Flag} {Y' : W'.Flag}
  {s c : G.R} {f : V ⟶ₕ W} {f' : V' ⟶ₕ W'}

theorem bleed_nonneg_stain (X : V.Flag) (f : V ⟶ₕ W) (Y : W.Flag) (t u) :
    0 ≤ X.stain f Y t u := by
  unfold stain
  split
  · exact mul_nonneg (by norm_num) (Sub.leak_nonneg ..)
  · exact le_rfl

theorem Fits.bleed_ale (hx : X.Fits g) (hy : Y.Fits g) (p : 0 ≤ c)
    (h : ∀ t u, u < t → (f.image (X.cut t)).leak (Y.cut u)
          ≤ₐ[s] c * (f'.image (X'.cut t)).leak (Y'.cut u))
    (m : g.v ≼ₐ[s.val] 1 := by rtrop) :
    X.bleed f Y ≤ₐ[s] c * X'.bleed f' Y' := by
  pond t u
  by_cases z : bothSmall s t u
  · right; refine ⟨?_,z⟩
    unfold stain
    split
    · rename_i e; rw [mul_left_comm]; trop only [h (u+t) u (by trop only [e])]
    · trop only
  · left; rw [hx.stain_eq_zero hy z m]; exact mul_nonneg p (bleed_nonneg_stain ..)

theorem Fits.pondSq_ale {Y : V.Flag} {Y' : V'.Flag}
    (hx : X.Fits g) (hy : Y.Fits g) (p : 0 ≤ c)
    (h : ∀ t u, u < t → (X.cut t).leak (Y.cut u) ≤ₐ[s] c * (X'.cut t).leak (Y'.cut u))
    (m : g.v ≼ₐ[s.val] 1 := by rtrop) :
    X.pondSq Y ≤ₐ[s] c * X'.pondSq Y' := by
  refine hx.bleed_ale hy p (fun t u e => ?_) m
  have e₁ : (Hom.id V).image (X.cut t) = X.cut t := by ext; simp [Hom.mem_image]
  have e₂ : (Hom.id V').image (X'.cut t) = X'.cut t := by ext; simp [Hom.mem_image]
  rw [e₁,e₂]
  exact h t u e

theorem Fits.chordSq_ale {Y : V.Flag} {Y' : V'.Flag}
    (hx : X.Fits g) (hy : Y.Fits g) (p : 0 ≤ c)
    (h : ∀ t u, u < t → (X.cut t).leak (Y.cut u) ≤ₐ[s] c * (X'.cut t).leak (Y'.cut u))
    (k : ∀ t u, u < t → (Y.cut t).leak (X.cut u) ≤ₐ[s] c * (Y'.cut t).leak (X'.cut u))
    (m : g.v ≼ₐ[s.val] 1 := by rtrop) :
    X.chordSq Y ≤ₐ[s] c * X'.chordSq Y' := by
  rw [chordSq,chordSq,mul_add]
  trop only [hx.pondSq_ale hy p h m,hy.pondSq_ale hx p k m]

end HX.Obj.Flag
end OAI.NumberTheory.RankCircuits
