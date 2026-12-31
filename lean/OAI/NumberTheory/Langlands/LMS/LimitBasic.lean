module

public import OAI.NumberTheory.Langlands.LMS.LimitAPI
public import OAI.NumberTheory.Langlands.LMS.VLimitAPI
public import OAI.NumberTheory.Langlands.LMS.LimitLift.LimitGrading

/-!
# Properties of LMS limit relations

Strong representations of operations; centeredness; grading.
See `BT.Limit` for rowwise properties.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LMS
open Filter Topology

namespace VLimit

variable {ι : Type*} {u : Ultrafilter ι}
  {C : ι → Ac} [∀ i, Tensor (C i)] [∀ i, Rows (C i)]
  {D : Ac} [Tensor D] [Rows D]
  {a b : ∀ i, Row (C i)} {A B : Row D}
  {T : LMS D}
  {R : Row.Limit u C D}

section
variable {t : Bool} {S : ∀ i, LMS (C i) t} (L : VLimit R S T)
  {ha : R.Rep a A} {hb : R.Rep b B}

theorem strong_act_ae (hb : R.Rep b B) {x z}
    (hx : (L.row ha).Strong x z) (e : A.Iso B) {y : ∀ i, S i (b i)}
    (he : ∀ᶠ i in u, ∃ f : (a i).Iso (b i), R.Mark e i f ∧ (S i).act f (x i) = y i) :
    (L.row hb).Strong y (T.act e z) :=
  LimitLift.strong_act e hx (L.rep_act_ae hb hx.rep e he)
    (he.mono fun _ ⟨f, _, h⟩ => ⟨f, h⟩)

theorem strong_act (hb : R.Rep b B) {x z}
    (hx : (L.row ha).Strong x z) (e : A.Iso B) (f : ∀ i, (a i).Iso (b i))
    (he : ∀ᶠ i in u, R.Mark e i (f i)) :
    (L.row hb).Strong (fun i => (S i).act (f i) (x i)) (T.act e z) :=
  L.strong_act_ae hb hx e (he.mono fun i hi => ⟨f i, hi, rfl⟩)

theorem strong_congr {b : ∀ i, Row (C i)} (hb : R.Rep b A) {x} {y : ∀ i, S i (b i)} {z}
    (hx : (L.row ha).Strong x z)
    (h : ∀ᶠ i in u, x i ≍ y i) : (L.row hb).Strong y z := by
  rw [← (show T.act (.refl A) z = z from T.act_refl z)]
  apply L.strong_act_ae hb hx
  have key (i) {a b} {x : S i a} {y : S i b} :
      a = b → x ≍ y → R.Mark (.refl A) i (.refl a) →
      ∃ f : a.Iso b, R.Mark (.refl A) i f ∧ (S i).act f x = y := by
    rintro rfl h hm
    exact ⟨_, hm, ((S i).act_refl x).trans (eq_of_heq h)⟩
  filter_upwards [(R.rep_iff ha).mp hb, h, R.mark_refl ha] with i hi h hm using key i hi h hm

theorem strong_sum {x y p q}
    (hx : (L.row ha).Strong x p) (hy : (L.row hb).Strong y q)
    (h : A.Same B) (g : ∀ i, (a i).Same (b i)) :
    (L.row (R.rep_sum ha hb h g)).Strong (fun i => (S i).sum (g i) (x i) (y i)) (T.sum h p q) :=
  LimitLift.strong_sum g h hx hy (L.rep_sum hx.rep hy.rep h g)

theorem strong_mul {x y p q}
    (hx : (L.row ha).Strong x p) (hy : (L.row hb).Strong y q) :
    (L.row (R.rep_mul ha hb)).Strong (fun i => (S i).mul (x i) (y i)) (T.mul p q) :=
  LimitLift.strong_mul L.rep_mul hx hy

end

variable {S : ∀ i, LMS (C i)} (L : VLimit R S T)
  {ha : R.Rep a A} {hb : R.Rep b B}

theorem tendsto_cross {x y p q}
    (hx : (L.row ha).Rep x p) (hy : (L.row hb).Strong y q) :
    Tendsto (fun i => (S i).cross (x i) (y i)) u (𝓝 (T.cross p q)) :=
  LimitLift.tendsto_cross L.rep_mul hx hy

theorem centered {x p}
    (hx : (L.row ha).Rep x p) (hc : ∀ᶠ i in u, (S i).Centered (x i)) : T.Centered p :=
  LimitLift.centered L.rep_mul hx hc

variable (ha hb) (h : A.Same B) (g : ∀ i, (a i).Same (b i)) {z : ∀ i, S i (g i).sum}
  {w : T h.sum}

theorem rep_grading (hz : (L.row (R.rep_sum ha hb h g)).Rep z w) :
    (L.row ha).Rep (fun i => (S i).proj (g i) (z i)) (T.proj h w) ∧
    (L.row hb).Rep (fun i => (S i).rest (g i) (z i)) (T.rest h w) :=
  LimitLift.grading h g
    (R.tendsto_ratio (R.rep_sum ha hb h g) ha h.left.symm)
    (R.tendsto_ratio (R.rep_sum ha hb h g) hb h.right.symm)
    (fun hx hy => L.rep_sum hx hy h g) hz

theorem rep_proj (hz : (L.row (R.rep_sum ha hb h g)).Rep z w) :
    (L.row ha).Rep (fun i => (S i).proj (g i) (z i)) (T.proj h w) :=
  (L.rep_grading ha hb h g hz).1

theorem rep_rest (hz : (L.row (R.rep_sum ha hb h g)).Rep z w) :
    (L.row hb).Rep (fun i => (S i).rest (g i) (z i)) (T.rest h w) :=
  (L.rep_grading ha hb h g hz).2

theorem strong_grading (hz : (L.row (R.rep_sum ha hb h g)).Strong z w) :
    (L.row ha).Strong (fun i => (S i).proj (g i) (z i)) (T.proj h w) ∧
    (L.row hb).Strong (fun i => (S i).rest (g i) (z i)) (T.rest h w) :=
  LimitLift.strong_grading h g
    (R.tendsto_ratio (R.rep_sum ha hb h g) ha h.left.symm)
    (R.tendsto_ratio (R.rep_sum ha hb h g) hb h.right.symm)
    (fun hx hy => L.rep_sum hx hy h g) hz

theorem strong_proj (hz : (L.row (R.rep_sum ha hb h g)).Strong z w) :
    (L.row ha).Strong (fun i => (S i).proj (g i) (z i)) (T.proj h w) :=
  (L.strong_grading ha hb h g hz).1

theorem strong_rest (hz : (L.row (R.rep_sum ha hb h g)).Strong z w) :
    (L.row hb).Strong (fun i => (S i).rest (g i) (z i)) (T.rest h w) :=
  (L.strong_grading ha hb h g hz).2

end VLimit

namespace Limit

variable {ι : Type*} {u : Ultrafilter ι}
  {D : Ac} [Tensor D] [Rows D] {A B : Row D}
  {T : LMS D}

section
variable {t : Bool} {S : ι → LMS D t} (L : Limit u S T)

theorem strong_act {x z} (hx : (L.row A).Strong x z) (e : A.Iso B) :
    (L.row B).Strong (fun i => (S i).act e (x i)) (T.act e z) :=
  LimitLift.strong_act e hx (L.rep_act hx.rep e) (.of_forall fun _ => ⟨e, rfl⟩)

theorem strong_sum {x y p q}
    (hx : (L.row A).Strong x p) (hy : (L.row B).Strong y q)
    (h : A.Same B) :
    (L.row h.sum).Strong (fun i => (S i).sum h (x i) (y i)) (T.sum h p q) :=
  LimitLift.strong_sum (fun _ => h) h hx hy (L.rep_sum hx.rep hy.rep h)

theorem strong_mul {x y p q}
    (hx : (L.row A).Strong x p) (hy : (L.row B).Strong y q) :
    (L.row (A * B)).Strong (fun i => (S i).mul (x i) (y i)) (T.mul p q) :=
  LimitLift.strong_mul L.rep_mul hx hy

end

variable {S : ι → LMS D} (L : Limit u S T)

theorem tendsto_cross {x y p q}
    (hx : (L.row A).Rep x p) (hy : (L.row B).Strong y q) :
    Tendsto (fun i => (S i).cross (x i) (y i)) u (𝓝 (T.cross p q)) :=
  LimitLift.tendsto_cross L.rep_mul hx hy

theorem centered {x p}
    (hx : (L.row A).Rep x p) (hc : ∀ᶠ i in u, (S i).Centered (x i)) : T.Centered p :=
  LimitLift.centered L.rep_mul hx hc

variable (h : A.Same B) {z : ∀ i, S i h.sum}
  {w : T h.sum}

theorem rep_grading (hz : (L.row h.sum).Rep z w) :
    (L.row A).Rep (fun i => (S i).proj h (z i)) (T.proj h w) ∧
    (L.row B).Rep (fun i => (S i).rest h (z i)) (T.rest h w) :=
  LimitLift.grading h (fun _ => h) tendsto_const_nhds tendsto_const_nhds
    (fun hx hy => L.rep_sum hx hy h) hz

theorem rep_proj (hz : (L.row h.sum).Rep z w) :
    (L.row A).Rep (fun i => (S i).proj h (z i)) (T.proj h w) :=
  (L.rep_grading h hz).1

theorem rep_rest (hz : (L.row h.sum).Rep z w) :
    (L.row B).Rep (fun i => (S i).rest h (z i)) (T.rest h w) :=
  (L.rep_grading h hz).2

theorem strong_grading (hz : (L.row h.sum).Strong z w) :
    (L.row A).Strong (fun i => (S i).proj h (z i)) (T.proj h w) ∧
    (L.row B).Strong (fun i => (S i).rest h (z i)) (T.rest h w) :=
  LimitLift.strong_grading h (fun _ => h) tendsto_const_nhds tendsto_const_nhds
    (fun hx hy => L.rep_sum hx hy h) hz

theorem strong_proj (hz : (L.row h.sum).Strong z w) :
    (L.row A).Strong (fun i => (S i).proj h (z i)) (T.proj h w) :=
  (L.strong_grading h hz).1

theorem strong_rest (hz : (L.row h.sum).Strong z w) :
    (L.row B).Strong (fun i => (S i).rest h (z i)) (T.rest h w) :=
  (L.strong_grading h hz).2

end Limit
end OAI.NumberTheory.Langlands.LMS
