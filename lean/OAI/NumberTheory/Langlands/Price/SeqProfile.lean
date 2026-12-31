module

public import OAI.NumberTheory.Langlands.Price.SeqFinite
public import OAI.NumberTheory.Langlands.Price.SeqMap
public import OAI.NumberTheory.Langlands.DG.DGCat.TR
public import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri

/-!
# Convergence in profile
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Filter Topology DG

open Limits

variable {D : DGCat.{0}} [Stable D] {P : Price D.triCat}
variable {X Y Z : Diag seq D} {p v : ℝ} {f : X ⟶ Y} {g : Y ⟶ Z}

/-! ## Shifting -/

lemma rk_S (P : Price D.triCat) (p : ℝ) {A B : D.Obj} (f : A ⟶ B) :
    P.rk (p+1) (D.S.map f) = P.rk p f := by
  have e : TriCat.Exact (C := D.triCat) (D := D.triCat) D.S := (D.shiftF 1).exact
  obtain ⟨_,_,t⟩ := D.triCat.cone f
  rw [P.rk_cone _ (e t),P.rk_cone _ t]
  simp only [P.D_susp (D.susp_S _)]

lemma cap_susp (s : (seq ⤇ D).triCat.susp X Y) :
    P.Cap Y (p+1) v ↔ P.Cap X p v := by
  have k : (seq ⤇ D).triCat.susp X (((D.shiftF 1).post seq).obj X) := by
    exact D.susp_post X
  obtain ⟨e⟩ := s.iso k
  have iff : P.Cap Y (p+1) v ↔ P.Cap _ _ _ := ⟨(·.iso e),(·.iso e.symm)⟩
  rw [iff]
  unfold Cap
  simp only [DG.Strict.post_go]
  change (∀ w, v < w → ∀ i, ∃ j, ∃ h : i ≤ j, P.rk (p+1) (D.S.map (X.go h)) < w) ↔ _
  simp only [P.rk_S]

lemma stable_nullProfile (P : Price D.triCat) :
    (seq ⤇ D).triCat.Stable P.NullProfile := by
  refine .of_susp ?_ ?_ (fun t hx hz => hx.ext hz t)
  · apply P.nullProfile_of_proZero
    intro i
    refine ⟨i,le_rfl,?_⟩
    exact ((vert D (K := seq) i).exact.isZero (isZero_zero _)).eq_of_src ..
  · intro X Y s
    refine ⟨fun h q => (cap_susp s).mp (h _),fun h q => ?_⟩
    simpa using (cap_susp s).mpr (h (q-1))

lemma cap_iff_of_null (t : (seq ⤇ D).triCat.ext X Y Z) (hz : P.NullProfile Z) :
    P.Cap X p v ↔ P.Cap Y p v := by
  obtain ⟨_,s⟩ := (seq ⤇ D).triCat.exists_loop Z
  exact ⟨fun hx => (hx.ext (hz p) t).mono (add_zero _).le,
    fun hy => ((((P.stable_nullProfile.susp s).mp hz) p).ext hy (t.rot' s)).mono (zero_add _).le⟩

lemma profileConv_iff (t : (seq ⤇ D).triCat.tri f g) :
    P.ProfileConv f ↔ seq.IsConst Y ∧ P.NullProfile Z := by
  obtain ⟨_,k⟩ := (seq ⤇ D).triCat.coneObj_tri f
  obtain ⟨e,_⟩ := k.cone_iso t
  exact ⟨fun h => ⟨h.isConst,h.null.iso e⟩, fun ⟨a,b⟩ => ⟨a,b.iso e.symm⟩⟩

lemma ProfileConv.isColim (hf : P.ProfileConv f) (dc : P.DirectComplete) : seq.IsColim f :=
  (seq.isColim_iff ((seq ⤇ D).triCat.coneObj_tri f).choose_spec).mpr
    ⟨hf.isConst,hf.null.isNull dc⟩

lemma ProfileConv.cap_iff (hf : P.ProfileConv f) (i : ℕ) :
    P.Cap X p v ↔ P.r p (Y.ob i) ≤ v :=
  (cap_iff_of_null ((seq ⤇ D).triCat.coneObj_ext f) hf.null).trans (cap_const hf.isConst i)

lemma ProfileConv.finite (hf : P.ProfileConv f) : P.FiniteProfile X :=
  (P.finiteProfile_const hf.isConst).dom
    (fun _ _ => (cap_iff_of_null ((seq ⤇ D).triCat.coneObj_ext f) hf.null).mpr)

lemma SeqConv.profile (hf : P.SeqConv f) : P.ProfileConv f := by
  obtain ⟨_,_,t⟩ := (seq ⤇ D).triCat.cone f
  obtain ⟨c,m⟩ := (seqConv_iff t).mp hf
  exact (profileConv_iff t).mpr ⟨c, fun _ => cap_of_tendsto
    (squeeze_zero (fun _ => P.r_nonneg ..) (fun _ => P.r_le_mass ..) m.small)⟩

lemma ProfileConv.iso {X' Y' : Diag seq D} {f' : X' ⟶ Y'}
    (hf : P.ProfileConv f) (u : X ≅ X') (v : Y ≅ Y') (h : f ≫ v.hom = u.hom ≫ f') :
    P.ProfileConv f' := by
  obtain ⟨_,g,t⟩ := (seq ⤇ D).triCat.cone f
  exact (profileConv_iff (t.of_iso (g' := v.inv ≫ g) u v (Iso.refl _) h)).mpr
    ⟨hf.isConst.iso v, ((profileConv_iff t).mp hf).2⟩

/-- Complete a pair of profile cocones across a triangle. -/
lemma ProfileConv.triangle (dc : P.DirectComplete)
    {A B : Diag seq D} {a : X ⟶ A} {b : Y ⟶ B}
    (ha : P.ProfileConv a) (hb : P.ProfileConv b)
    (t : (seq ⤇ D).triCat.tri f g) :
    ∃ C, ∃ u : A ⟶ B, ∃ v : B ⟶ C, ∃ c : Z ⟶ C,
      (seq ⤇ D).triCat.tri u v ∧ f ≫ b = a ≫ u ∧ g ≫ c = b ≫ v ∧ P.ProfileConv c := by
  obtain ⟨u,h⟩ := ((ha.isColim dc).universal _ hb.isConst).2 (f ≫ b)
  obtain ⟨C,v,k⟩ := (seq ⤇ D).triCat.cone u
  obtain ⟨c,q,r⟩ := t.compare k a b h.symm
  let T := (seq ⤇ D).triCat
  exact ⟨C,u,v,c,k,h.symm,q,
    seq.stable_isConst.right k.ext ha.isConst hb.isConst,
    r _ P.stable_nullProfile (T.coneObj_tri a).choose_spec (T.coneObj_tri b).choose_spec
      (T.coneObj_tri c).choose_spec ha.null hb.null⟩

lemma ProfileConv.exists_loop (hf : P.ProfileConv f)
    (s : (seq ⤇ D).triCat.susp Z X) :
    ∃ B, ∃ a : Z ⟶ B, P.ProfileConv a := by
  let T := (seq ⤇ D).triCat
  obtain ⟨B,u⟩ := T.exists_loop Y
  obtain ⟨_,v⟩ := T.exists_loop (T.coneObj f)
  obtain ⟨a,_,t⟩ := (s.ext_iff u v).mp (T.coneObj_ext f)
  exact ⟨B,a,(profileConv_iff t).mpr
    ⟨(seq.stable_isConst.susp u).mp hf.isConst,(P.stable_nullProfile.susp v).mp hf.null⟩⟩

lemma FiniteProfile.exists_conv (h : P.FiniteProfile X) (dc : P.DirectComplete) :
    ∃ B, ∃ a : X ⟶ B, P.ProfileConv a := by
  let T := (seq ⤇ D).triCat
  refine h.induct (R := fun X => ∃ B, ∃ a : X ⟶ B, P.ProfileConv a) ?_ ?_ ?_
  · intro X n
    obtain ⟨_,s⟩ := T.exists_susp X
    exact ⟨_,_,(profileConv_iff s.tri).mpr
      ⟨seq.stable_isConst.zero,(P.stable_nullProfile.susp s).mpr n⟩⟩
  · intro X k
    obtain ⟨_,a,ha⟩ := dc.seqConv k
    exact ⟨_,a,ha.profile⟩
  · rintro X Y Z t ⟨_,a,ha⟩ ⟨_,b,hb⟩
    obtain ⟨_,s⟩ := T.exists_loop Z
    obtain ⟨_,_,k⟩ := t.rot' s
    obtain ⟨_,_,h'⟩ := hb.exists_loop s
    obtain ⟨_,_,_,c,_,_,_,hc⟩ := ProfileConv.triangle dc h' ha k
    exact ⟨_,c,hc⟩

lemma FiniteProfile.conv_iff (h : P.FiniteProfile X) (dc : P.DirectComplete) :
    P.ProfileConv f ↔ seq.IsColim f := by
  refine ⟨(·.isColim dc),fun hf => ?_⟩
  obtain ⟨_,_,ha⟩ := h.exists_conv dc
  obtain ⟨e,w⟩ := (ha.isColim dc).uniq hf
  exact ha.iso (Iso.refl _) e (by simpa)

lemma stable_finiteProfile (P : Price D.triCat) :
    (seq ⤇ D).triCat.Stable P.FiniteProfile := by
  refine .of_susp P.stable_nullProfile.zero.finite ?_ (fun t hx hz => hx.ext hz t)
  intro X Y s
  constructor
  · intro h
    obtain ⟨a,b,c⟩ := h.compact
    refine ⟨fun p => ⟨_,(cap_susp s).mp (h.finite (p+1)).choose_spec⟩,
      a-1,b-1,fun p hp => (cap_susp s).mp (c _ (fun k => hp ?_))⟩
    exact ⟨by linarith [k.1],by linarith [k.2]⟩
  · intro h
    obtain ⟨a,b,c⟩ := h.compact
    refine ⟨?_,a+1,b+1,?_⟩
    · intro p
      rw [← sub_add_cancel p 1]
      exact ⟨_,(cap_susp s).mpr (h.finite (p-1)).choose_spec⟩
    · intro p hp
      rw [← sub_add_cancel p 1]
      refine (cap_susp s).mpr (c _ (fun k => hp ?_))
      exact ⟨by linarith [k.1],by linarith [k.2]⟩

lemma ProfileConv.target_defect (hf : P.ProfileConv f) (p : ℝ) :
    Tendsto (fun i : ℕ => P.r p (Y.ob i) - P.rk p (atV f i)) atTop (𝓝 0) := by
  obtain ⟨g,t⟩ := (seq ⤇ D).triCat.coneObj_tri f
  refine tendsto_order.mpr ⟨fun _ h => .of_forall fun i =>
    h.trans_le (sub_nonneg.mpr (P.rk_le_target ..)),?_⟩
  intro ε h
  filter_upwards [(hf.null p).eventually h 0] with i a
  obtain ⟨e,r⟩ := a
  have := hf.isConst.go e
  rw [← P.rk_add _ (t.vertex i),add_sub_cancel_left,
    ← P.rk_iso_comp _ (Y.go e), seq.go_naturality]
  exact (P.rk_comp_le_right ..).trans_lt r

lemma ProfileConv.leg_rk (hf : P.ProfileConv f) (p : ℝ) (i : ℕ) :
    Tendsto (fun j : ℕ => P.rk p (atV f j)) atTop (𝓝 (P.r p (Y.ob i))) := by
  rw [← sub_zero (P.r p (Y.ob i))]
  apply (tendsto_const_nhds.sub (hf.target_defect p)).congr'
  filter_upwards [eventually_ge_atTop i] with j e
  have := hf.isConst.go e
  rw [P.r_iso p (asIso (Y.go e)), sub_sub_cancel]

lemma ProfileConv.end_iso (hf : P.ProfileConv f) (u : Y ⟶ Y)
    (h : ∀ i, atV f i ≫ atV u i = atV f i) : IsIso u := by
  refine seq.isIso fun i => P.isIso_iff_rcost.mpr ?_
  have full (p : ℝ) : P.rk p (atV u i) = P.r p (Y.ob i) := by
    refine (P.rk_le_target ..).antisymm (le_of_tendsto (hf.leg_rk p i) ?_)
    filter_upwards [eventually_ge_atTop (α := ℕ) i] with j e
    have := hf.isConst.go e
    rw [← P.rk_square p (seq.go_naturality u e).symm, ← h j]
    exact P.rk_comp_le_right ..
  intro p
  rw [P.rcost_rk,full,full]; ring

lemma ProfileConv.of_atV_eq (hf : P.ProfileConv f) (dc : P.DirectComplete)
    {f' : X ⟶ Y} (h : ∀ i, atV f' i = atV f i) : P.ProfileConv f' := by
  obtain ⟨u,e⟩ := ((hf.isColim dc).universal _ hf.isConst).2 f'
  have : f ≫ u = f' := e
  have := hf.end_iso u (fun i => by rw [← atV_comp, this, h])
  exact hf.iso (Iso.refl _) (asIso u) (by simpa)

end OAI.NumberTheory.Langlands.Price
