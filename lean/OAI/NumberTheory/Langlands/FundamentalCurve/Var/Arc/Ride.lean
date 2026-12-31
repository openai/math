module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Arc.Cross

/-!
# Riding a template across two pivots
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked Rule
namespace Arc
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d : Machine D.P} {E F G : N} {A : Shape}
variable {T U : Rule m E} {X : M.Sq m.A.pos}
variable {c p : Loom D.P m.A} {w u : c.pos → Portion M}
variable {v : p.pos → Portion M} {Y : M.Sq m.A.pos}

variable (D) in
structure Ride (c : Loom D.P m.A) (w u : c.pos → Portion M) (p : Loom D.P m.A)
    (v : p.pos → Portion M) (T : Rule m E) where
  ht : D.Formula T
  W : Rule (m.take p) (E ⊗ₒ cash c)
  hw : D.Formula W
  grant : Grant (D.hold m c E) (D.scroll c w T) (D.L.batch p v).map W

lemma ride (ht : D.Formula T) (c : Loom D.P m.A) w u p v : Nonempty (D.Ride c w u p v T) := by
  obtain ⟨W,hw,h⟩ := Template.grant D.scene (D.formula_hold m c E) (scroll_formula ht c w)
    p (D.L.batch p v).map
  exact ⟨⟨ht,W,hw,h⟩⟩

variable (D) in
abbrev stub (c : Loom D.P A) (u) (E) := E ◁ₐ (D.L.batch c u).map

variable [SurfaceTheorem]

lemma Legal.pushLE (hx : D.Legal m X) (ht : D.Formula T) (f : Mor E F) :
    D.mass (T.push f) X ≤ D.mass T X := by
  obtain ⟨_,i,hi⟩ := hx.exists_at
  apply le_of_mul_le_mul_left _ hi.pos
  rw [← hi.measure hx ht,← hi.measure hx (Template.push ht _)]
  rw [rk_drop (_ ◁ₐ f) (T _ i)]
  apply le_add_of_nonneg_right
  refine le_trans ?_ (rk_mono bot_le)
  rw [Sb.rk_bot]

lemma Legal.weigh_mono (hx : D.Legal m X) (ht : D.Formula T) (hu : D.Formula U) (h : T ≤ U) :
    D.mass T X ≤ D.mass U X := by
  obtain ⟨_,i,hi⟩ := hx.exists_at
  apply le_of_mul_le_mul_left _ hi.pos
  rw [← hi.measure hx ht,← hi.measure hx hu]
  exact rk_mono (h ..)

lemma Frugal.push {η} (s : D.Frugal m X c u η) (hx : D.Legal m X)
    {V : Rule m (E ⊗ₒ cash c)} (hv : D.Formula V) (h : V ≤ D.hold m c E) :
    D.mass V X ≤ D.mass (V.push (D.stub c u E)) X + η * len N E := by
  obtain ⟨n,i,hi⟩ := hx.exists_at
  apply le_of_mul_le_mul_left _ hi.pos
  rw [← hi.measure hx hv,mul_add,← hi.measure hx (Template.push hv _),← mul_assoc]
  exact (pledge.sail_bound _ _ (h n i)).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (s i hi) ((len N).nonneg E)))

namespace Ride
variable (r : D.Ride c w u p v T)

def ride := r.W.push (D.stub c u E)

omit [SurfaceTheorem] in
lemma formula : D.Formula r.ride := Template.push r.hw _

omit [SurfaceTheorem] in
lemma le : r.W ≤ D.hold (m.take p) c E := grant_inside r.grant (D.formula_hold ..) r.hw

lemma upper (C : D.Cross m p X Y) {η} (s : D.Slick m X c p v η) :
    D.mass r.ride Y ≤ D.mass (D.scroll c w T) X * D.rate p v X + η * len N E :=
  (C.post.pushLE r.hw _).trans (C.upper r.grant (scroll_formula r.ht ..) r.hw s)

lemma lower (C : D.Cross m p X Y) {η} (s : D.Frugal (m.take p) Y c u η) :
    D.L.fare c Y * len N E - (D.L.fare c X * len N E - D.mass (D.scroll c w T) X) *
      D.rate p v X - η * len N E ≤ D.mass r.ride Y := by
  have h := C.transfer r.grant (scroll_formula r.ht ..) r.hw (D.formula_hold m c E) le_rfl
  rw [short,show (D.hold m c E).fat p = D.hold (m.take p) c E by rfl, C.post.mass_hold,
    inf_of_le_right r.le, short,C.legal.mass_hold,
    inf_of_le_right (show D.scroll c w T ≤ D.hold m c E from fun _ _ => inf_le_left)] at h
  exact sub_le_iff_le_add.mpr
    ((sub_le_comm.mp h).trans (s.push C.post r.hw r.le))

lemma overlap (C : D.Cross m p X Y) {η} (s : D.Frugal (m.take p) Y c u η)
    (f : D.Factors c w u) (hu : D.Formula U) :
    D.mass ((D.scroll c w U).fat p) Y -
        D.short U T X * D.paylen c w * D.rate p v X - η * len N E ≤
      D.mass (r.ride ⊓ (U.fat p).amplify ⊤) Y := by
  have h := (C.transfer r.grant (scroll_formula r.ht ..) r.hw (scroll_formula hu ..)
    (fun _ _ => inf_le_left)).trans
    (mul_le_mul_of_nonneg_right (C.legal.short_scroll hu r.ht c w) (C.rate_nn v))
  have hv := Template.inf (Template.extend (scroll_formula hu c w) (.take m p)) r.hw
  refine sub_le_iff_le_add.mpr ((sub_le_comm.mp h).trans
    ((s.push C.post hv (inf_le_right.trans r.le)).trans (add_le_add ?_ le_rfl)))
  refine C.post.weigh_mono (Template.push hv _) (Template.inf r.formula
    (Template.amplify (Template.extend hu _) _)) (fun _ _ => le_inf
      (Mor.push_mono _ inf_le_right) ((Mor.push_mono _ inf_le_left).trans ?_))
  exact pledge.push_weaker _ _ _ f

end Ride
end Arc
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
