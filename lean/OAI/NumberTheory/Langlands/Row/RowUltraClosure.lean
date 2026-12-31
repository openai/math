module

public import OAI.NumberTheory.Langlands.Row.Ultra.RowUltraMark
public import OAI.NumberTheory.Langlands.Row.LimitTheory.RowLimitAPI

/-! Full limit of rows via categorical ultraproduct. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Row.Ultra
open Filter Topology
open scoped Ac

variable {I : Type*} {U : UFrame I} {C : I → Ac} [∀ i, Tensor (C i)] [∀ i, Rows (C i)]
local notation "D" => U.prodCat C


section
variable {E : Ac} {x y z x' y' z' : E}

lemma Matches.of_eq {f g : Mor x y} (h : f = g) : Matches f g := h ▸ .refl _

lemma Matches.congr₁ {F G : E → E} (op : ∀ x, Mor (F x) (G x)) (hx : x = x') :
    Matches (op x) (op x') := hx ▸ .refl _

lemma Matches.congr₂ {F G : E → E → E} (op : ∀ x y, Mor (F x y) (G x y))
    (hx : x = x') (hy : y = y') :
    Matches (op x y) (op x' y') := hx ▸ hy ▸ .refl _

lemma Matches.congr₃ {F G : E → E → E → E} (op : ∀ x y z, Mor (F x y z) (G x y z))
    (hx : x = x') (hy : y = y') (hz : z = z') :
    Matches (op x y z) (op x' y' z') := hx ▸ hy ▸ hz ▸ .refl _

end

lemma mark_refl {a} {A : Row D}
    (ha : Rep a A) :
    ∀ᶠ i in U.f, Mark (.refl A) i (.refl (a i)) := by
  refine mark_of_arrow _ _
    (fun i => aid (A.obj.atU i)) rfl ?_
  filter_upwards [ha.2] with i ea
  exact Matches.congr₁ (fun P => aid P) ea

lemma mark_sumAssoc {a b x} {A B X : Row D}
    (ha : Rep a A) (hb : Rep b B) (hx : Rep x X) (h : A.Same B)
    (h' : B.Same X) (g : ∀ i, (a i).Same (b i)) (g' : ∀ i, (b i).Same (x i)) :
    ∀ᶠ i in U.f, Mark (.sumAssoc h h') i (.sumAssoc (g i) (g' i)) := by
  refine mark_of_arrow _ _
    (fun i => (bip.assoc (A.obj.atU i) (B.obj.atU i) (X.obj.atU i)).hom) rfl ?_
  filter_upwards [ha.2, hb.2, hx.2] with i ea eb ex
  exact Matches.congr₃ (fun P Q R => (bip.assoc P Q R).hom) ea eb ex

lemma mark_sumComm {a b} {A B : Row D}
    (ha : Rep a A) (hb : Rep b B) (h : A.Same B) (g : ∀ i, (a i).Same (b i)) :
    ∀ᶠ i in U.f, Mark (.sumComm h) i (.sumComm (g i)) := by
  refine mark_of_arrow _ _
    (fun i => (bip.swap (A.obj.atU i) (B.obj.atU i)).hom) rfl ?_
  filter_upwards [ha.2, hb.2] with i ea eb
  exact Matches.congr₂ (fun P Q => (bip.swap P Q).hom) ea eb

lemma mark_mulAssoc {a b x} {A B X : Row D}
    (ha : Rep a A) (hb : Rep b B) (hx : Rep x X) :
    ∀ᶠ i in U.f, Mark (.mulAssoc A B X) i (.mulAssoc (a i) (b i) (x i)) := by
  refine mark_of_arrow _ _
    (fun i => (tAssoc (A.obj.atU i) (B.obj.atU i) (X.obj.atU i)).hom) rfl ?_
  filter_upwards [ha.2, hb.2, hx.2] with i ea eb ex
  exact Matches.congr₃ (fun P Q R => (tAssoc P Q R).hom) ea eb ex

lemma mark_mulComm {a b} {A B : Row D}
    (ha : Rep a A) (hb : Rep b B) :
    ∀ᶠ i in U.f, Mark (.mulComm A B) i (.mulComm (a i) (b i)) := by
  refine mark_of_arrow _ _
    (fun i => (tBraid (A.obj.atU i) (B.obj.atU i)).hom) rfl ?_
  filter_upwards [ha.2, hb.2] with i ea eb
  exact Matches.congr₂ (fun P Q => (tBraid P Q).hom) ea eb

lemma mark_oneMul {a} {A : Row D}
    (ha : Rep a A) :
    ∀ᶠ i in U.f, Mark (.oneMul A) i (.oneMul (a i)) := by
  refine mark_of_arrow _ _
    (fun i => (tLUnit (A.obj.atU i)).hom) rfl ?_
  filter_upwards [ha.2] with i ea
  exact Matches.congr₁ (fun P => (tLUnit P).hom) ea

lemma mark_mulOne {a} {A : Row D}
    (ha : Rep a A) :
    ∀ᶠ i in U.f, Mark (.mulOne A) i (.mulOne (a i)) := by
  refine mark_of_arrow _ _
    (fun i => (tRUnit (A.obj.atU i)).hom) rfl ?_
  filter_upwards [ha.2] with i ea
  exact Matches.congr₁ (fun P => (tRUnit P).hom) ea

lemma mark_sumMul {a b x} {A B X : Row D}
    (ha : Rep a A) (hb : Rep b B) (hx : Rep x X) (h : A.Same B)
    (g : ∀ i, (a i).Same (b i)) :
    ∀ᶠ i in U.f, Mark (.sumMul h X) i (.sumMul (g i) (x i)) := by
  refine mark_of_arrow _ _
    (fun i => ((tRight (X.obj.atU i)).bipIso (A.obj.atU i) (B.obj.atU i)).hom) rfl ?_
  filter_upwards [ha.2, hb.2, hx.2] with i ea eb ex
  exact Matches.congr₃ (fun P Q R => ((tRight R).bipIso P Q).hom) ea eb ex

lemma mark_mulSum {a b x} {A B X : Row D}
    (ha : Rep a A) (hb : Rep b B) (hx : Rep x X) (h : B.Same X)
    (g : ∀ i, (b i).Same (x i)) :
    ∀ᶠ i in U.f, Mark (.mulSum A h) i (.mulSum (a i) (g i)) := by
  refine mark_of_arrow _ _
    (fun i => ((tLeft (A.obj.atU i)).bipIso (B.obj.atU i) (X.obj.atU i)).hom) rfl ?_
  filter_upwards [ha.2, hb.2, hx.2] with i ea eb ex
  exact Matches.congr₃ (fun P Q R => ((tLeft P).bipIso Q R).hom) ea eb ex

lemma mark_shear {a} {A : Row D}
    (ha : Rep a A) :
    ∀ᶠ i in U.f, Mark (.shear (.refl A) (aid _)) i (.shear (.refl (a i)) (aid _)) := by
  refine mark_of_arrow _ _
    (fun i => (bip.shear (aid (A.obj.atU i))).hom) rfl ?_
  filter_upwards [ha.2] with i ea
  exact Matches.congr₁ (fun P => (bip.shear (aid P)).hom) ea

variable (U C)

/-- Row limit by ultraproduct. -/
def limit : Limit U.ultra C D where
  Rep := Rep
  Mark := Mark
  surj := surj
  rep_iff := HasRow.iff
  ae_same := Rep.same
  tendsto_ratio := Rep.ratio
  rep_one := HasRow.one
  rep_mul := HasRow.mul
  rep_sum := Rep.sum
  ae_mark := ae_mark
  mark_refl := mark_refl
  mark_sumAssoc := mark_sumAssoc
  mark_sumComm := mark_sumComm
  mark_mulAssoc := mark_mulAssoc
  mark_mulComm := mark_mulComm
  mark_oneMul := mark_oneMul
  mark_mulOne := mark_mulOne
  mark_sumMul := mark_sumMul
  mark_mulSum := mark_mulSum
  mark_shear := mark_shear
  mark_symm _ _ e := by
    have h := U.atU_seq e.hom e.inv
    rw [e.hom_inv] at h
    filter_upwards [h, U.atU_aid _] with i h k f hf
    exact Matches.inv hf (h.symm.trans k)
  mark_trans _ _ _ e e' := by
    filter_upwards [U.atU_seq e.hom e'.hom] with i h f hf g hg
    exact (Matches.seq hf hg).trans (Matches.of_eq h.symm)
  mark_mul _ _ _ _ e e' := by
    filter_upwards [U.atU_tensor e.hom e'.hom] with i h f hf g hg
    exact (Matches.tensor hf hg).trans (Matches.of_eq h.symm)
  mark_sum _ _ _ _ e e' _ _ := by
    have h := U.arrow_bip_map _ _ _ _ e.hom.atU e'.hom.atU
    rw [U.arrow_atU, U.arrow_atU] at h
    filter_upwards [U.atU_of_arrow h] with i hi f hf g hg
    exact (Matches.sum hf hg).trans (Matches.of_eq hi.symm)

lemma limit_rep (a : ∀ i, Row (C i)) (A : Row D) :
    (limit U C).Rep a A ↔ Rep a A := .rfl

lemma limit_mark {A B : Row D} (e : A.Iso B) (i : I) {x y : Row (C i)} (f : x.Iso y) :
    (limit U C).Mark e i f ↔ Mark e i f := .rfl

theorem full : (limit U C).Full where
  iso_ext _ _ := iso_ext
  row_of := row_of U
  iso_of := iso_of

end OAI.NumberTheory.Langlands.Row.Ultra

namespace OAI.NumberTheory.Langlands.Row

theorem limitTheory : LimitTheory where
  exists_full u C _ _ :=
    ⟨_, _, _, Ultra.limit ⟨u⟩ C, Ultra.full ⟨u⟩ C, fun _ => inferInstance⟩

end OAI.NumberTheory.Langlands.Row
