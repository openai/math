module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal.Scenario
public import OAI.NumberTheory.Langlands.Row.RowIso
import OAI.NumberTheory.Langlands.AcBasic

/-! # Two-ended witnesses -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal

open Bose Tensor Filter Topology Matrix Kronecker Classical
open scoped Ac

variable {K : Type} [Field K] {T : Thermal K} {A B D E : Row Wires}

namespace Scenario

variable (a : T.Scenario)

def Pair (x : T.Raw A) (i : Index) (M : Matrix (B.Raw i.n) (A.Raw i.n) K)
    (y : T.Raw B) (c : ℝ) : Prop :=
  Link (a.p i) i.sites (a.dn x i) M (a.dn y i) c ∧
  Link (a.p i) i.sites (a.up y i) Mᵀ (a.up x i) c

/-- Witness with negligible fee. -/
def Wit (x : T.Raw A) (f : Mor A.obj B.obj) (y : T.Raw B) : Prop :=
  ∃ c : Index → ℝ, Tendsto c omega.f (𝓝 0) ∧
    ∀ᶠ i in omega.f, a.Pair x i (f.wireOver K i.n) y (i.s * c i)

def Wi (x : T.Raw A) (e : A.Iso B) (y : T.Raw B) : Prop :=
  a.Wit x e.hom y ∧ a.Wit y e.inv x

lemma support {x : T.Raw A} (hx : x.Supported) :
    ∀ᶠ i in omega.f, (a.dn x i).support ⊆ i.sites ∧ (a.up x i).support ⊆ i.sites :=
  hx.mono (fun _ h => h _)

variable {a} {x : T.Raw A} {y : T.Raw B} {z : T.Raw D}
variable {f : Mor A.obj B.obj} {e : A.Iso B}

lemma Wit.free (h : ∀ᶠ i in omega.f, a.Pair x i (f.wireOver K i.n) y 0) :
    a.Wit x f y := ⟨_,tendsto_const_nhds,by simpa⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma Wit.left (w : a.Wit x f y) (h : A.Same B) (g : Mor B.obj D.obj) (z : T.Raw D) (J : ℝ) :
    a.V x (f ≫ₐ g) z J ≤ a.V y g z J := by
  obtain ⟨c,t,r⟩ := w
  have u := tendsto_add_real (a.tends y g z J) t
  rw [EReal.coe_zero,add_zero] at u
  apply le_of_tendsto_of_tendsto (a.tends _ _ _ _) u
  filter_upwards [r,over_seq K f g] with i p e
  simp only [v,e,bg_eq h,←trim_shift]
  apply trim_mono
  exact p.1.cost_left ..

lemma Wit.right [SheetAPI] (w : a.Wit x f y) (g : Mor D.obj A.obj) (z : T.Raw D) (J : ℝ) :
    a.V z (g ≫ₐ f) y J ≤ a.V z g x J := by
  obtain ⟨c,t,r⟩ := w
  have u := tendsto_add_real (a.tends z g x J) t
  rw [EReal.coe_zero,add_zero] at u
  apply le_of_tendsto_of_tendsto (a.tends _ _ _ _) u
  filter_upwards [r,over_seq K g f] with i p e
  simp only [v,e,←trim_shift]
  apply trim_mono
  exact Link.cost_right (a.law i) (a.side i) p.2 ..

lemma Wi.left (w : a.Wi x e y) (g : Mor B.obj D.obj) (z : T.Raw D) (J : ℝ) :
    a.V x (e.hom ≫ₐ g) z J = a.V y g z J := by
  refine le_antisymm (w.1.left e.same _ _ _) ?_
  simpa using w.2.left e.same.symm (e.hom ≫ₐ g) z J

lemma Wi.right [SheetAPI] (w : a.Wi x e y) (g : Mor D.obj A.obj) (z : T.Raw D) (J : ℝ) :
    a.V z (g ≫ₐ e.hom) y J = a.V z g x J := by
  refine le_antisymm (w.1.right _ _ _) ?_
  simpa using w.2.right (g ≫ₐ e.hom) z J

lemma Wi.diagonal [SheetAPI] (w : a.Wi x e y) {x' : T.Raw A} {y' : T.Raw B}
    (w' : a.Wi x' e y') (J : ℝ) :
    a.V x (aid _) x' J = a.V y (aid _) y' J := by
  rw [← w'.right, ← w.left]
  simp

namespace Wit

lemma shift (w : a.Wit x f y) (c : ℝ) :
    a.Wit (x.shift c) f (y.shift c) := by
  obtain ⟨d,t,r⟩ := w
  exact ⟨d,t,r.mono fun _ p => ⟨p.1.shift _,p.2.shift _⟩⟩

lemma sum_left (w : a.Wit x f y) (hz : z.Supported) (h : A.Same D) (k : B.Same D) :
    a.Wit (x.sum h z) (bip.map f (aid _)) (y.sum k z) := by
  obtain ⟨d,t,r⟩ := w
  refine ⟨d,t,?_⟩
  filter_upwards [r,a.support hz, over_map K f (aid D.obj),over_aid K D.obj]
    with i p sz u v
  erw [u,v,Pair,fromBlocks_transpose,transpose_zero,transpose_one]
  exact ⟨p.1.sum_left (L := D.Raw i.n) ⟨_,i.zero_mem⟩ sz.1,p.2.sum_left (L := D.Raw i.n) ⟨_,i.zero_mem⟩ sz.2⟩

lemma sum_right (w : a.Wit x f y) (hx : x.Supported) (hy : y.Supported) (hz : z.Supported)
    (h : D.Same A) (k : D.Same B) :
    a.Wit (z.sum h x) (bip.map (aid _) f) (z.sum k y) := by
  obtain ⟨d,t,r⟩ := w
  refine ⟨d,t,?_⟩
  filter_upwards [r,a.support hx,a.support hy,a.support hz,over_map K (aid D.obj) f,over_aid K D.obj]
    with i p sx sy sz u v
  erw [u,v,Pair,fromBlocks_transpose,transpose_zero,transpose_one]
  exact ⟨p.1.sum_right ⟨_,i.zero_mem⟩ sx.1 sy.1 sz.1,
    p.2.sum_right ⟨_,i.zero_mem⟩ sy.2 sx.2 sz.2⟩

lemma mul_left (w : a.Wit x f y) (hz : z.Supported) :
    a.Wit (x.mul z) (f ⊗ₐ aid _) (y.mul z) := by
  obtain ⟨d,t,r⟩ := w
  refine ⟨d,t,?_⟩
  filter_upwards [r,a.support hz,over_tensor K f (aid D.obj),over_aid K D.obj]
    with i p sz u v
  erw [u,v,Pair,←kroneckerMap_transpose,transpose_one]
  exact ⟨p.1.tensor_left (L := D.Raw i.n) sz.1,p.2.tensor_left (L := D.Raw i.n) sz.2⟩

lemma mul_right (w : a.Wit x f y) (hz : z.Supported) :
    a.Wit (z.mul x) (aid _ ⊗ₐ f) (z.mul y) := by
  obtain ⟨d,t,r⟩ := w
  refine ⟨d,t,?_⟩
  filter_upwards [r,a.support hz,over_tensor K (aid D.obj) f,over_aid K D.obj]
    with i p sz u v
  erw [u,v,Pair,←kroneckerMap_transpose,transpose_one]
  exact ⟨p.1.tensor_right (L := D.Raw i.n) sz.1,p.2.tensor_right (L := D.Raw i.n) sz.2⟩

end Wit

variable (a)

lemma origin [SheetAPI] (f : Mor A.obj B.obj) :
    a.Wit (0 : T.Raw A) f (0 : T.Raw B) :=
  .free <| Eventually.of_forall fun i =>
    ⟨Link.origin (a.law i).toLaw (a.side i) i.zero_mem (T.integral_over _ _ _),
     Link.origin (a.law i).toLaw (a.side i) i.zero_mem (fun _ _ => T.integral_over ..)⟩

lemma wi_origin [SheetAPI] (e : A.Iso B) : a.Wi 0 e 0 := ⟨a.origin _,a.origin _⟩

lemma sane_wi [SheetAPI] (w : a.Wi x e y) (hx : a.Sane x) : a.Sane y where
  self hJ := by rw [←w.diagonal w, hx.self hJ,e.dim_eq]
  left hJ := by rw [←w.diagonal (a.wi_origin e)]; exact hx.left hJ
  right hJ := by rw [←(a.wi_origin e).diagonal w]; exact hx.right hJ

set_option backward.isDefEq.respectTransparency.types false in
lemma wi_of_send (e : A.Iso B)
    (h : ∀ᶠ i : Index in omega.f, send (e.hom.wireOver K i.n) (a.dn x i) = a.dn y i ∧
      send (e.inv.wireOver K i.n)ᵀ (a.up x i) = a.up y i) :
    a.Wi x e y := by
  constructor
  · apply Wit.free
    filter_upwards [h, over_inverse K e.toIsoA] with i k t
    refine ⟨.exact_of k.1, .exact_of ?_⟩
    rw [← k.2, ←send_mul, ←transpose_mul,t,transpose_one,send_one]
  · apply Wit.free
    filter_upwards [h, over_inverse K e.toIsoA] with i k t
    refine ⟨.exact_of ?_, .exact_of k.2⟩
    rw [← k.1, ←send_mul,t,send_one]

lemma wi_refl {x y : T.Raw A}
    (h : ∀ᶠ i in omega.f, a.dn x i = a.dn y i ∧ a.up x i = a.up y i) :
    a.Wi x (.refl _) y := by
  apply a.wi_of_send
  filter_upwards [h, over_aid K A.obj] with i hi t
  simpa [t,send_one]

lemma wi_act (x : T.Raw A) (e : A.Iso B) : a.Wi x e (x.act e) :=
  a.wi_of_send e (Eventually.of_forall fun _ => ⟨rfl,rfl⟩)

end Scenario
end OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal
