module

public import OAI.NumberTheory.Langlands.Price.DoubleCap
public import OAI.NumberTheory.Langlands.DG.SeqPointwise

/-!
# Fubini for profile convergence

Given pointwise profile cocones row-wise and column-wise and a commutative
square, convergence in the remaining direction is equivalent. No completeness needed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Filter Topology DG

variable {D : DGCat.{0}} [Stable D] {P : Price D.triCat}

lemma mapSquare {A B : Type*} [Category* A] [Category* B] (F : A ⥤ B)
    {X Y Z W : A} {f : X ⟶ Y} {a : Y ⟶ Z} {g : X ⟶ W} {b : W ⟶ Z}
    (h : f ≫ a = g ≫ b) :
    F.map f ≫ F.map a = F.map g ≫ F.map b := by
  rw [← Functor.map_comp, ← Functor.map_comp, h]

local notation "C" => DGCat.triCat (seq ⤇ D)

lemma ProfileConv.square_iso
    {X Y W Z : Diag seq D} {f : X ⟶ Y} {g : W ⟶ Z}
    (hf : P.ProfileConv f) (hg : P.ProfileConv g)
    {u : X ⟶ W} {v : Y ⟶ Z} (hu : IsIso u) (e : f ≫ v = u ≫ g) :
    IsIso v := by
  have h : P.NullProfile ((C).coneObj (f ≫ v)) := by
    rw [e]
    apply P.stable_nullProfile.mid ((C).coneObj_oct u g) _ hg.null
    exact P.stable_nullProfile.via_zero (((C).coneObj_tri u).choose_spec.iso₁_iff.mp hu)
  exact ((C).coneObj_tri v).choose_spec.iso₁
    ((P.stable_nullProfile.right ((C).coneObj_oct f v) hf.null h).zero
      (seq.stable_isConst.right ((C).coneObj_ext v) hf.isConst hg.isConst))

variable {K : Shape}

/-- Profile convergence along rows (inner sequential direction). -/
def RowProfile (P : Price D.triCat) {X Y : Diag K (seq ⤇ D)} (f : X ⟶ Y) : Prop :=
  ∀ i, P.ProfileConv (atV f i)

/-- Profile convergence along columns (outer sequential direction). -/
def ColProfile (P : Price D.triCat) {X Y : Diag seq (K ⤇ D)} (f : X ⟶ Y) : Prop :=
  ∀ j, P.ProfileConv (((vert D j).post seq).h.map f)

lemma colProfile_swap {X Y : Diag K (seq ⤇ D)} (f : X ⟶ Y) :
    P.ColProfile ((swapDiag K seq D).h.map f) ↔ P.RowProfile f :=
  forall_congr' (fun i => post_vert_swap_prop P.ProfileConv f i)

lemma rowProfile_swap {X Y : Diag seq (K ⤇ D)} (f : X ⟶ Y) :
    P.RowProfile ((swapDiag seq K D).h.map f) ↔ P.ColProfile f :=
  forall_congr' (fun j => DG.Strict.map_prop P.ProfileConv (vert_swap _ _ D j) f)

lemma ColProfile.isConst {X Y : Diag seq (K ⤇ D)} {f : X ⟶ Y}
    (hf : P.ColProfile f) : seq.IsConst Y :=
  seq.isConst_pointwise (fun j => (hf j).isConst)

lemma RowProfile.compare
    {X Y Z X' Y' Z' : Diag K (seq ⤇ D)}
    {u : X ⟶ X'} {v : Y ⟶ Y'}
    (hu : P.RowProfile u) (hv : P.RowProfile v)
    {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (t : (K ⤇ seq ⤇ D).triCat.tri f g)
    (t' : (K ⤇ seq ⤇ D).triCat.tri f' g')
    (e : f ≫ v = u ≫ f') :
    ∃ w : Z ⟶ Z', P.RowProfile w ∧ g ≫ w = v ≫ g' := by
  obtain ⟨w,d,p⟩ := t.compare t' u v e
  refine ⟨w,fun i => ?_,d⟩
  obtain ⟨_,a,ta⟩ := (K ⤇ seq ⤇ D).triCat.cone u
  obtain ⟨_,b,tb⟩ := (K ⤇ seq ⤇ D).triCat.cone v
  obtain ⟨_,c,tc⟩ := (K ⤇ seq ⤇ D).triCat.cone w
  obtain ⟨cu,nu⟩ := (profileConv_iff (ta.vertex i)).mp (hu i)
  obtain ⟨cv,nv⟩ := (profileConv_iff (tb.vertex i)).mp (hv i)
  exact (profileConv_iff (tc.vertex i)).mpr
    ⟨seq.stable_isConst.right (t'.vertex i).ext cu cv,
    p _ (P.stable_nullProfile.comap (vert _ i).exact) ta tb tc nu nv⟩

variable {X W Y Z : Diag seq (seq ⤇ D)} {f : X ⟶ Y} {g : X ⟶ W}

lemma RowProfile.isConst (hf : P.RowProfile f)
    (hx : seq.IsConst X) : seq.IsConst Y :=
  fun i => (hf i).square_iso (hf (i+1)) (hx i) (seq.naturality f i).symm

lemma RowProfile.null_columns (hf : P.RowProfile f)
    (hx : ∀ j, P.NullProfile (((vert D j).post seq).obj X)) :
    ∀ j, P.NullProfile (((vert D j).post seq).obj Y) := by
  intro n p
  apply (doubleCap_iff hf n p 0).mp
  intro w hw i j
  obtain ⟨k,d,r⟩ := hx j p w hw i
  rw [DG.Strict.post_go] at r
  exact ⟨k,j,d,le_rfl,(P.rk_comp_le_left ..).trans_lt r⟩

variable {a : Y ⟶ Z} {b : W ⟶ Z}

private lemma fubini_one
    (hf : P.RowProfile f) (hg : P.ColProfile g) (e : f ≫ a = g ≫ b)
    (hb : P.RowProfile b) : P.ColProfile a := by
  obtain ⟨_,_,t⟩ := (seq ⤇ seq ⤇ D).triCat.cone g
  obtain ⟨_,_,t'⟩ := (seq ⤇ seq ⤇ D).triCat.cone a
  obtain ⟨w,hw,-⟩ := hf.compare hb t t' e.symm
  intro j
  apply (profileConv_iff (((vert D j).post seq).exact t')).mpr
  refine ⟨(hb.isConst hg.isConst).post _,hw.null_columns (fun k => ?_) j⟩
  exact ((profileConv_iff (((vert D k).post seq).exact t)).mp (hg k)).2

/-- Fubini for profile cocones. -/
lemma profile_fubini
    (hf : P.RowProfile f) (hg : P.ColProfile g) (e : f ≫ a = g ≫ b) :
    P.ColProfile a ↔ P.RowProfile b := by
  refine ⟨fun ha => ?_, fubini_one hf hg e⟩
  exact (colProfile_swap b).mp
    (fubini_one ((rowProfile_swap g).mpr hg) ((colProfile_swap f).mpr hf)
      (mapSquare (swapDiag seq seq D).h e.symm)
      ((rowProfile_swap a).mpr ha))

lemma ColProfile.isColim {X Y : Diag seq (K ⤇ D)} {f : X ⟶ Y}
    (hf : P.ColProfile f) (dc : P.DirectComplete) : seq.IsColim f :=
  seq.isColim_pointwise (fun j => (hf j).isColim dc)

lemma exists_colProfile (dc : P.DirectComplete) {X : Diag seq (K ⤇ D)}
    (hx : ∀ j, P.FiniteProfile (((vert D j).post seq).obj X)) :
    ∃ Y, ∃ f : X ⟶ Y, P.ColProfile f := by
  obtain ⟨Y,f,h⟩ := seq.exists_colim_pointwise (X := X) (fun j => by
    obtain ⟨_,_,g⟩ := (hx j).exists_conv dc
    exact ⟨_,_,g.isColim dc⟩)
  exact ⟨Y,f,fun j => ((hx j).conv_iff dc).mpr (h j)⟩

lemma exists_rowProfile (dc : P.DirectComplete) {X : Diag K (seq ⤇ D)}
    (hx : ∀ i, P.FiniteProfile (X.ob i)) :
    ∃ Y, ∃ f : X ⟶ Y, P.RowProfile f := by
  obtain ⟨Y,f,h⟩ := seq.exists_colim_vertices X (fun i => by
    obtain ⟨_,_,g⟩ := (hx i).exists_conv dc
    exact ⟨_,_,g.isColim dc⟩)
  exact ⟨Y,f,fun i => ((hx i).conv_iff dc).mpr (h i)⟩

/-- Given row and column profile cocones and a second column-direction
cocone, there is a second row-direction cocone completing the square. -/
lemma exists_profile_fubini (dc : P.DirectComplete)
    (hf : P.RowProfile f) (hg : P.ColProfile g) (ha : P.ColProfile a) :
    ∃ b : W ⟶ Z, P.RowProfile b ∧ f ≫ a = g ≫ b := by
  obtain ⟨b,e⟩ := ((hg.isColim dc).universal _ ha.isConst).2 (f ≫ a)
  exact ⟨b,(profile_fubini hf hg e.symm).mp ha,e.symm⟩

end OAI.NumberTheory.Langlands.Price
