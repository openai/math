module

public import OAI.NumberTheory.Langlands.CutObs
import OAI.NumberTheory.Langlands.RawPP.Height.HeightZeros

/-!
# Height on cuts

All standard PP Height calculus transports. Flat cuts form a PP subsystem
in cut notation.
-/

public section

namespace OAI.NumberTheory.Langlands.RawPP.Height

open ArithmeticIntersections.Packet Cut

variable {S : PP Mat} (h : S.Height) {a b : Mat}

@[simp] theorem cut_place (e : Frame a) (p : S.pred a) :
    h.cut (place e p) = h p := by
  rw [cut, lift_place]
  intro a b e f he p
  exact h.map_eq _ _ (by rw [change_pre_bot S he]; exact bot_le)

theorem shadow_le_cut (e : Frame a) (X : Cut S) : h (shadow e X) ≤ h.cut X := by
  obtain ⟨_,_,_,rfl⟩ := X.exists_place
  rw [cut_place, shadow_place_change]
  exact h.map_le ..

@[simp] theorem cut_bot : h.cut ⊥ = 0 := by
  rw [← place_bot (.single 0), cut_place, h.bot]

@[simp] theorem cut_axis (v : Finset Key) : h.cut (axis v) = 0 := by simp [axis]

@[simp] theorem cut_unit : h.cut unit = 0 := by simp [unit]

@[simp] theorem cut_graph (e : Frame a) (f : Frame b) (u : Mor a b) :
    h.cut (Cut.graph e f u) = 0 := by simp [Cut.graph]

@[simp] theorem cut_axTo (k : Key) : h.cut (axTo k) = 0 := by simp [axTo]

@[simp] theorem cut_axFrom (v : Finset Key) (k : Key) : h.cut (axFrom v k) = 0 := by
  simp [axFrom]

theorem cut_push_le (u : Idx a → Key) (p : S.pred a) :
    h.cut (Cut.push u p) ≤ h p := by
  obtain ⟨_,_,_,rfl⟩ := Frame.exists_factor u
  rw [← place_push, cut_place]
  exact h.map_le ..

@[simp] theorem cut_prod (X Y : Cut S) :
    h.cut (X.prod Y) = h.cut X + h.cut Y := by
  obtain ⟨_,_,_,_,rfl,rfl⟩ := X.exists_joint Y
  simp [← place_prod]

theorem cut_submod (X Y : Cut S) :
    h.cut (X ⊔ Y) + h.cut (X ⊓ Y) ≤ h.cut X + h.cut Y := by
  obtain ⟨_,_,_,_,rfl,rfl⟩ := X.exists_joint Y
  simp only [← place_inf, ← place_sup, cut_place]
  exact h.submod ..

theorem cut_sup_le (X Y : Cut S) : h.cut (X ⊔ Y) ≤ h.cut X + h.cut Y :=
  le_self_add.trans (h.cut_submod ..)

theorem cut_inf_le (X Y : Cut S) : h.cut (X ⊓ Y) ≤ h.cut X + h.cut Y :=
  le_add_self.trans (h.cut_submod ..)

@[simp] theorem cut_rev (R : Cut S) : h.cut R.rev = h.cut R := by
  obtain ⟨_,_,_,_,_,rfl⟩ := R.exists_place_pair
  simp [← place_rev]

theorem cut_grade_dom (R : Cut S) : h.cut R.dom + h.cut R.mulVal ≤ h.cut R := by
  obtain ⟨_,_,_,_,_,rfl⟩ := R.exists_place_pair
  simp only [← place_dom, ← place_mulVal, cut_place]
  exact h.grade_dom ..

theorem cut_grade_ran (R : Cut S) : h.cut R.ran + h.cut R.ker ≤ h.cut R := by
  obtain ⟨_,_,_,_,_,rfl⟩ := R.exists_place_pair
  simp only [← place_ran, ← place_ker, cut_place]
  exact h.grade_ran ..

theorem cut_dom_le (R : Cut S) : h.cut R.dom ≤ h.cut R :=
  le_self_add.trans (h.cut_grade_dom R)

theorem cut_ran_le (R : Cut S) : h.cut R.ran ≤ h.cut R :=
  le_self_add.trans (h.cut_grade_ran R)

theorem cut_mulVal_le (R : Cut S) : h.cut R.mulVal ≤ h.cut R :=
  le_add_self.trans (h.cut_grade_dom R)

theorem cut_ker_le (R : Cut S) : h.cut R.ker ≤ h.cut R :=
  le_add_self.trans (h.cut_grade_ran R)

@[simp] theorem cut_diag (X : Cut S) : h.cut X.diag = h.cut X := by
  have he : X.diag.dom = X := Cut.ext fun x =>
    ⟨fun ⟨_,hx⟩ => hx.1, fun hx => ⟨x,hx,rfl⟩⟩
  refine le_antisymm ?_ (by simpa [he] using h.cut_dom_le X.diag)
  obtain ⟨_,_,_,rfl⟩ := X.exists_place
  rw [← place_diag, cut_place, cut_place]
  exact h.map_le ..

@[simp] theorem cut_neg (R : Cut S) : h.cut (-R) = h.cut R := by
  have hle (R : Cut S) : h.cut (-R) ≤ h.cut R := by
    obtain ⟨_,_,_,_,_,rfl⟩ := R.exists_place_pair
    rw [← place_neg, cut_place, cut_place]
    exact h.pre_le ..
  have he : - -R = R := Cut.ext_pair (by simp)
  exact le_antisymm (hle R) (by simpa only [he] using hle (-R))

theorem cut_exchange_image (R X Y : Cut S) :
    h.cut (R.image X ⊔ Y) + h.cut (X ⊓ R.rev.image Y) ≤
      h.cut R + (h.cut X + h.cut Y) := by
  classical
  obtain ⟨_,⟨_,rfl⟩,⟨_,rfl⟩,_,rfl⟩ :=
    (R.ev_pair.and (X.ev_place.and Y.ev_place)).exists
  simp only [← place_rev, ← place_image, ← place_sup, ← place_inf, cut_place]
  exact h.exchange_image ..

theorem cut_image_le (R X : Cut S) : h.cut (R.image X) ≤ h.cut R + h.cut X := by
  simpa using le_self_add.trans (h.cut_exchange_image R X ⊥)

theorem cut_seq_le (R V : Cut S) : h.cut (R ≫ₖ V) ≤ h.cut R + h.cut V := by
  classical
  obtain ⟨_,⟨_,rfl⟩,_,rfl⟩ := (R.ev_pair.and V.ev_pair).exists
  simp only [← place_seq, cut_place, RawPP.seq]
  exact (h.map_le ..).trans ((h.inf_le ..).trans (add_le_add (h.pre_le ..) (h.pre_le ..)))

theorem cut_add_le (R V : Cut S) : h.cut (R + V) ≤ h.cut R + h.cut V := by
  classical
  obtain ⟨_,⟨_,rfl⟩,_,rfl⟩ := (R.ev_pair.and V.ev_pair).exists
  simp only [← place_add, cut_place, RawPP.addGraph]
  exact (h.map_le ..).trans ((h.inf_le ..).trans (add_le_add (h.pre_le ..) (h.pre_le ..)))

theorem cut_sub_le (R V : Cut S) : h.cut (R - V) ≤ h.cut R + h.cut V := by
  rw [sub_def]; simpa using h.cut_add_le R (-V)

/-! ### Flat calculus -/

@[simp] theorem flat_place (e : Frame a) (p : S.pred a) :
    h.Flat (place e p) ↔ h p = 0 := by simp [Flat]

@[simp] theorem flat_bot : h.Flat ⊥ := h.cut_bot

@[simp] theorem flat_unit : h.Flat unit := h.cut_unit

@[simp] theorem flat_axis (v : Finset Key) : h.Flat (axis v) := h.cut_axis v

@[simp] theorem flat_graph (e : Frame a) (f : Frame b) (u : Mor a b) :
    h.Flat (Cut.graph e f u) := h.cut_graph ..

@[simp] theorem flat_axTo (k : Key) : h.Flat (axTo k) := h.cut_axTo ..

@[simp] theorem flat_axFrom (v : Finset Key) (k : Key) : h.Flat (axFrom v k) := h.cut_axFrom ..

variable {h} {X Y R V : Cut S} {I J : Ivl S}

theorem Flat.eq (hx : h.Flat X) : h.cut X = 0 := hx

@[simp] theorem flat_prod : h.Flat (X.prod Y) ↔ h.Flat X ∧ h.Flat Y := by simp [Flat]

@[simp] theorem flat_rev : h.Flat R.rev ↔ h.Flat R := by simp [Flat]

@[simp] theorem flat_neg : h.Flat (-R) ↔ h.Flat R := by simp [Flat]

@[simp] theorem flat_diag : h.Flat X.diag ↔ h.Flat X := by simp [Flat]

@[simp] theorem flatI_ivl : h.FlatI X.ivl ↔ h.Flat X := by simp [FlatI]

@[simp] theorem flatI_prod : h.FlatI (I.prod J) ↔ h.FlatI I ∧ h.FlatI J := by
  simp only [FlatI, Ivl.prod_lo, Ivl.prod_hi, flat_prod]
  exact and_and_and_comm

theorem Flat.sup_le (hx : h.Flat X) (Y : Cut S) : h.cut (X ⊔ Y) ≤ h.cut Y := by
  simpa [hx.eq] using h.cut_sup_le X Y

theorem Flat.inf_le (hx : h.Flat X) (Y : Cut S) : h.cut (X ⊓ Y) ≤ h.cut Y := by
  simpa [hx.eq] using h.cut_inf_le X Y

theorem Flat.image_le (hr : h.Flat R) (X : Cut S) : h.cut (R.image X) ≤ h.cut X := by
  simpa [hr.eq] using h.cut_image_le R X

theorem FlatI.clamp_le (hi : h.FlatI I) (X : Cut S) : h.cut (I.clamp X) ≤ h.cut X := by
  rw [Ivl.clamp, sup_comm, inf_comm]
  exact (hi.1.sup_le _).trans (hi.2.inf_le _)

theorem Flat.of_le (hx : h.Flat X) (he : h.cut Y ≤ h.cut X) : h.Flat Y :=
  le_zero_iff.mp (he.trans_eq hx)

private theorem of_two (hx : h.Flat X) (hy : h.Flat Y)
    (he : h.cut R ≤ h.cut X + h.cut Y) : h.Flat R :=
  le_zero_iff.mp (by simpa [hx.eq,hy.eq] using he)

theorem Flat.sup (hx : h.Flat X) (hy : h.Flat Y) : h.Flat (X ⊔ Y) :=
  of_two hx hy (h.cut_sup_le X Y)

theorem Flat.inf (hx : h.Flat X) (hy : h.Flat Y) : h.Flat (X ⊓ Y) :=
  of_two hx hy (h.cut_inf_le X Y)

theorem Flat.prod (hx : h.Flat X) (hy : h.Flat Y) : h.Flat (X.prod Y) :=
  flat_prod.mpr ⟨hx,hy⟩

theorem Flat.diag (hx : h.Flat X) : h.Flat (X.diag) :=
  flat_diag.mpr hx

theorem Flat.seq (hr : h.Flat R) (hv : h.Flat V) : h.Flat (R ≫ₖ V) :=
  of_two hr hv (h.cut_seq_le R V)

theorem Flat.image (hr : h.Flat R) (hx : h.Flat X) : h.Flat (R.image X) :=
  of_two hr hx (h.cut_image_le R X)

theorem Flat.dom (hr : h.Flat R) : h.Flat (R.dom) :=
  hr.of_le (h.cut_dom_le R)

theorem Flat.ran (hr : h.Flat R) : h.Flat (R.ran) :=
  hr.of_le (h.cut_ran_le R)

theorem Flat.ker (hr : h.Flat R) : h.Flat (R.ker) :=
  hr.of_le (h.cut_ker_le R)

theorem Flat.mulVal (hr : h.Flat R) : h.Flat (R.mulVal) :=
  hr.of_le (h.cut_mulVal_le R)

theorem Flat.rev (hr : h.Flat R) : h.Flat (R.rev) :=
  flat_rev.mpr hr

theorem Flat.add (hr : h.Flat R) (hv : h.Flat V) : h.Flat (R + V) :=
  of_two hr hv (h.cut_add_le R V)

theorem Flat.neg (hr : h.Flat R) : h.Flat (-R) :=
  flat_neg.mpr hr

theorem Flat.sub (hr : h.Flat R) (hv : h.Flat V) : h.Flat (R - V) :=
  of_two hr hv (h.cut_sub_le R V)

theorem Flat.put (hx : h.Flat X) (k : Key) : h.Flat (X.put k) :=
  (h.flat_axTo k).image hx

theorem Flat.ivl (hx : h.Flat X) : h.FlatI X.ivl := flatI_ivl.mpr hx

theorem FlatI.prod (hi : h.FlatI I) (hj : h.FlatI J) : h.FlatI (I.prod J) :=
  flatI_prod.mpr ⟨hi,hj⟩

theorem FlatI.clamp (hi : h.FlatI I) (hx : h.Flat X) : h.Flat (I.clamp X) :=
  hx.of_le (hi.clamp_le _)

theorem FlatI.sub (hi : h.FlatI I) (hx : h.Flat X) : h.FlatI (I.sub X) :=
  ⟨hi.1, hi.clamp hx⟩

theorem FlatI.quot (hi : h.FlatI I) (hx : h.Flat X) : h.FlatI (I.quot X) :=
  ⟨hi.clamp hx, hi.2⟩

theorem FlatI.ident (hi : h.FlatI I) : h.Flat I.ident := by
  rw [Ivl.ident_eq]
  exact hi.2.diag.sup (hi.1.prod hi.1)

theorem FlatI.zero (hi : h.FlatI I) (hj : h.FlatI J) : h.Flat (I.zero J) :=
  hi.2.prod hj.1


private theorem finite_zero {ι : Type} (s : Finset ι) (f : ι → S.pred a)
    (hf : ∀ i, h.zeros.mem (f i)) :
    h.zeros.mem (s.inf f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih => rw [Finset.inf_insert]; exact h.zeros.inf (hf i) ih

/-- Tensor of flat cuts is flat without apartness. -/
theorem Flat.tensor (hx : h.Flat X) (hy : h.Flat Y) : h.Flat (X ⊗ᵤ Y) := by
  obtain ⟨_,_,_,rfl⟩ := X.exists_place
  obtain ⟨_,_,_,rfl⟩ := Y.exists_place
  rw [flat_place] at hx hy
  rw [Flat, tensor_place]
  refine le_zero_iff.mp ((h.cut_push_le ..).trans_eq ?_)
  exact h.zeros.inf (finite_zero _ _ (fun _ => h.zeros.pre _ hx))
    (finite_zero _ _ (fun _ => h.zeros.pre _ hy))

theorem FlatI.tensor (hi : h.FlatI I) (hj : h.FlatI J) : h.FlatI (I ⊗ᵥ J) :=
  ⟨(hi.1.tensor hj.2).sup (hi.2.tensor hj.1), hi.2.tensor hj.2⟩

theorem FlatI.rect (hi : h.FlatI I) (hj : h.FlatI J) (hx : h.Flat X) (hy : h.Flat Y) :
    h.Flat (I.rect J X Y) :=
  (hx.tensor hy).sup (hi.tensor hj).1

theorem FlatI.corect (hi : h.FlatI I) (hj : h.FlatI J) (hx : h.Flat X) (hy : h.Flat Y) :
    h.Flat (I.corect J X Y) :=
  (hx.tensor hj.2).sup (hi.2.tensor hy)

theorem FlatI.wk {K : Ivl S} (hi : h.FlatI I) (hj : h.FlatI J) (hr : h.Flat R) (hk : h.FlatI K) :
    h.Flat (I.wk J R K) :=
  (hr.tensor hk.2).sup ((hi.tensor hk).1.prod (hj.tensor hk).1)

end OAI.NumberTheory.Langlands.RawPP.Height
