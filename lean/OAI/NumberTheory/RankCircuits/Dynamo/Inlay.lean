/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.Testing

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

namespace Voice

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (v : Voice E V)


open Instrument Sync

/-- Ideal price of a mixed chord after opposite marker steps. -/
def glaze (t s : ℝˢ) (b : 𝕜) :=
  cold (-(thinFraction*s)) * ((1-zR)*b + zR*v.a (t+s))

namespace Attentive

variable {v} {t : ℝˢ} (w : Midwatch t) {s : ℝˢ} (e : |s| ≤ tick)
variable (p : v.Attentive) {X : V.Pt} (l : v.Lit t X)

omit [A.BoxCompact] in
private theorem extract (X Y Z : V.Pt) :
    zR * (Z.d Y ^ 2 - X.d Y ^ 2) ≤
      Z.d (X.seg Y zR) ^ 2 - X.d (X.seg Y zR) ^ 2 := by
  have m := Z.d_triangle (X.seg Y zR) Y
  rw [Pt.d_seg_end _ _ (by trop) (by trop)] at m
  rw [Pt.d_comm X (X.seg Y zR),Pt.d_seg_start _ _ (by trop) (by trop)]
  have h : Z.d Y ^ 2 ≤ (Z.d (X.seg Y zR) + (1-zR)*X.d Y)^2 :=
    pow_le_pow_left₀ (Pt.d_nonneg ..) m _
  have a := mul_le_mul_of_nonneg_left h (show 0 ≤ zR by trop)
  have b := mul_nonneg (show 0 ≤ 1-zR by trop)
    (sq_nonneg (Z.d (X.seg Y zR) - zR * X.d Y))
  cash only [a,b]


include w e p l

private theorem inlay :
    ∃ Y, Y.d (X.seg (v.curve (t+s)) zR) ≤ zR*(τ/uR^16) ∧
      v.live t Y ≤ₐ[uR] v.glaze t s (v.loss t X) := by
  obtain ⟨_,ok,P,_,h⟩ := p
  have b : |t| ≤ horizon := by trop
  have c : |t+s| ≤ horizon := by trop
  have k := v.lit_curve c
  refine ⟨_,h.bell.unison.fuse ok l.trail k.trail e,?_⟩
  have m1 := l.toggle ok h (s:=thinFraction*s) (by trop)
  let Z := P (toggle v.perm.retire (-((1-thinFraction)*s))) (v.curve (t+s))
  have m2 : v.live t Z =ₐ[uR] cold (-(thinFraction*s)) * v.a (t+s) := by
    have g : v.live (t+s) Z =ₐ[uR] cold (-(-((1-thinFraction)*s))) * v.a (t+s) :=
      k.toggle ok h (by trop)
    rw [show -(thinFraction*s) = (t-(t+s)) + -(-((1-thinFraction)*s)) by ring,
      cold_add_mod (by trop) (by trop),mul_assoc]
    unfold live
    have a := h.bell.evenTone ok (v.fired c) (r:=v.row) (t:=t+s) (by simp [Voice.f])
    have tim : v.D.Timed v.row (t+s) Z :=
      (a.after (toggle_realizes ok (by trop))).timed
    refine (v.D.loud_shift _ _ b (by trop) Z tim).trans ?_
    refine g.mul_left ?_
    have d : |t-(t+s)| ≤ 1 := by trop
    xrtrop [cold_taylor d]

  apply AlmostLE.trans (.of_le ((v.live t).convex _ Z (by trop) (by trop)))
  have a := AlmostEq.add (m1.mul_left (z:=1-zR) (by trop))
    (m2.mul_left (z:=zR) (by trop))

  apply AlmostLE.trans a.le
  apply AlmostLE.of_le
  unfold glaze; exact le_of_eq (by ring)


theorem filing :
    zR * (((v.probe t X).d (v.curve (t+s))^2 - X.d (v.curve (t+s))^2)/2)
      ≤ₐ[uR]
      δ * (v.glaze t s (v.loss t X) - v.live t (v.probe t X)) +
        (zR*(τ/uR^16))*X.d (v.probe t X) := by
  obtain ⟨Y,d,g⟩ := p.inlay w e l
  have a := extract X (v.curve (t+s)) (v.probe t X)
  have b := (v.probe t X).d_quad X Y (X.seg (v.curve (t+s)) zR)
  rw [(v.probe t X).d_comm X] at b
  have r := v.probe_gap t X Y
  rw [Y.d_comm X] at r
  have exact_bound : zR * (((v.probe t X).d (v.curve (t+s))^2 -
      X.d (v.curve (t+s))^2)/2) ≤
      δ * (v.live t Y - v.live t (v.probe t X)) + (zR*(τ/uR^16))*X.d (v.probe t X) := by
    cash only [a,b,r,d]
  apply AlmostLE.trans (.of_le exact_bound)
  apply AlmostLE.add _ (.refl _)
  apply AlmostLE.mul_left_nonneg _ (by trop) (by trop)
  trop

end Attentive
end Voice
end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
