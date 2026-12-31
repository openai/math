module

public import OAI.NumberTheory.Langlands.Price.RankNull
public import OAI.NumberTheory.Langlands.Price.SeqProfile

/-!
# Strong rank convergence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Filter Topology DG

variable {D : DGCat.{0}} [Stable D] {P : Price D.triCat}
variable {X Y Z : Diag seq D} {f : X ⟶ Y} {g : Y ⟶ Z}

/-- Termwise nullity through bounded phase ranges. -/
abbrev StrongNull (P : Price D.triCat) (X : Diag seq D) :=
  P.RankNull (atTop : Filter ℕ) X.ob

lemma stable_strongNull (P : Price D.triCat) :
    (seq ⤇ D).triCat.Stable P.StrongNull := by
  refine .of_susp ?_ ?_ ?_
  · intro p
    exact tendsto_const_nhds.congr (fun i => (P.isZero_iff_r.mp
      ((vert D (K := seq) i).exact.isZero (Limits.isZero_zero _)) p).symm)
  · intro X Y s
    exact rankNull_susp (fun i => s.map (vert D (K := seq) i).exact)
  · rintro X Y Z ⟨_,_,t⟩ hx hz
    exact hx.ext hz (fun i => (t.vertex i).ext)

lemma src_iff (t : (seq ⤇ D).triCat.tri f g) :
    P.SRC f ↔ seq.IsConst Y ∧ P.StrongNull Z :=
  ⟨fun h => ⟨h.isConst,(vanishingErrors_iff t.vertex).mp h.error⟩,
    fun h => ⟨h.1,(vanishingErrors_iff t.vertex).mpr h.2⟩⟩

lemma SRC.profile (h : P.SRC f) : P.ProfileConv f :=
  ⟨h.isConst, ((src_iff ((seq ⤇ D).triCat.coneObj_tri f).choose_spec).mp h).2.nullProfile⟩

lemma SRC.isColim (h : P.SRC f) (dc : P.DirectComplete) : seq.IsColim f :=
  h.profile.isColim dc

lemma SeqConv.src (h : P.SeqConv f) : P.SRC f :=
  ⟨h.isConst,fun _ => squeeze_zero (fun _ => P.rcost_nonneg ..) (fun _ => P.rcost_le_cost ..) h.error⟩

lemma SRC.seqConv (h : P.SRC f) (b : P.Bounded X.ob) : P.SeqConv f := by
  obtain ⟨_,_,t⟩ := (seq ⤇ D).triCat.cone f
  have c := b.cone (P.bounded_seq h.isConst) (fun i => (t.vertex i).ext)
  exact (seqConv_iff t).mpr ⟨h.isConst,c,((src_iff t).mp h).2.mass c⟩

lemma SRC.iso {X' Y' : Diag seq D} {f' : X' ⟶ Y'}
    (hf : P.SRC f) (u : X ≅ X') (v : Y ≅ Y') (h : f ≫ v.hom = u.hom ≫ f') : P.SRC f' := by
  refine ⟨hf.isConst.iso v,fun p => (hf.error p).congr fun i => ?_⟩
  have e := congrArg (fun g => atV g i) h
  simp only [atV_comp] at e
  exact (P.rcost_square p e).symm

lemma SRC.r (hf : P.SRC f) (p : ℝ) (i : ℕ) :
    Tendsto (fun j : ℕ => P.r p (X.ob j)) atTop (𝓝 (P.r p (Y.ob i))) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (hf.profile.leg_rk p i)
    (by simpa using (hf.profile.leg_rk p i).add (hf.error (p+1)))
    (fun _ => P.rk_le_source ..) (fun j => sub_le_iff_le_add'.mp (P.rk_source_defect p (atV f j)))

lemma ProfileConv.to_src (hf : P.ProfileConv f) (i : ℕ)
    (h : ∀ p w, P.r p (Y.ob i) < w → ∀ᶠ j : ℕ in atTop, P.r p (X.ob j) < w) : P.SRC f := by
  have u (p : ℝ) : Tendsto (fun j : ℕ => P.r p (X.ob j)) atTop (𝓝 (P.r p (Y.ob i))) := by
    refine tendsto_order.mpr ⟨fun w hw => ?_, h p⟩
    filter_upwards [(hf.leg_rk p i).eventually (lt_mem_nhds hw)] with j k
    exact k.trans_le (P.rk_le_source ..)
  refine ⟨hf.isConst,fun p => ?_⟩
  simp only [P.rcost_rk]
  simpa only [sub_self, add_zero] using
    (hf.target_defect p).add ((u (p-1)).sub (hf.leg_rk (p-1) i))

/-! ## Cauchy sequences -/

lemma StrongSeq.finite (hx : P.StrongSeq X) : P.FiniteProfile X := by
  obtain ⟨a,b,k⟩ := hx.compact
  refine ⟨?_,a,b,fun p hp => cap_of_tendsto (k p hp)⟩
  intro p
  obtain ⟨i,hi⟩ := (hx.cauchy p 1 one_pos).exists
  refine ⟨1 + P.r p (X.ob i), cap_of_frequently (fun w hw => Eventually.frequently ?_)⟩
  filter_upwards [eventually_ge_atTop i] with j e
  exact (sub_le_iff_le_add.mp (P.rk_target_defect p (X.go e))).trans_lt
    ((add_le_add (hi e).le (P.rk_le_source ..)).trans_lt hw)

lemma StrongSeq.src (hx : P.StrongSeq X) (hf : P.ProfileConv f) : P.SRC f := by
  apply hf.to_src 0
  intro p w hw
  obtain ⟨u,lo,hi⟩ := exists_between hw
  filter_upwards [hx.cauchy (p+1) (w-u) (sub_pos.mpr hi)] with i h
  obtain ⟨_,e,k⟩ := (hf.cap_iff 0).mpr le_rfl u lo i
  exact (sub_le_iff_le_add.mp (P.rk_source_defect p (X.go e))).trans_lt
    ((add_lt_add (h e) k).trans_eq (sub_add_cancel ..))

lemma StrongSeq.exists_src (hx : P.StrongSeq X) (dc : P.DirectComplete) :
    ∃ Y, ∃ f : X ⟶ Y, P.SRC f := by
  obtain ⟨Y,f,h⟩ := hx.finite.exists_conv dc
  exact ⟨Y,f,hx.src h⟩

lemma SRC.strong (hf : P.SRC f) : P.StrongSeq X := by
  obtain ⟨a,b,c⟩ := hf.profile.finite.compact
  constructor
  · intro p ε h
    obtain ⟨n,v⟩ := eventually_atTop.mp ((hf.error (p+1)).eventually (gt_mem_nhds (half_pos h)))
    filter_upwards [(hf.error p).eventually (gt_mem_nhds (half_pos h)),eventually_ge_atTop n] with i u hi
    intro j e
    have := hf.isConst.go e
    refine (P.rcost_left_le p (X.go e) (atV f j)).trans_lt ?_
    rw [seq.go_naturality,P.rcost_comp_iso]
    exact (add_lt_add u (v j (hi.trans e))).trans_eq (add_halves ε)
  · refine ⟨a,b,fun p hp => ?_⟩
    have z := ((hf.profile.cap_iff 0).mp (c p hp)).antisymm (P.r_nonneg ..)
    simpa only [z] using hf.r p 0

lemma StrongSeq.src_iff (hx : P.StrongSeq X) (dc : P.DirectComplete) :
    P.SRC f ↔ seq.IsColim f :=
  ⟨(·.isColim dc), fun h => hx.src ((hx.finite.conv_iff dc).mpr h)⟩

lemma strongSeq_iff (dc : P.DirectComplete) :
    P.StrongSeq X ↔ ∃ Y Z, (seq ⤇ D).triCat.ext X Y Z ∧ seq.IsConst Y ∧ P.StrongNull Z := by
  constructor
  · intro h
    obtain ⟨_,f,hf⟩ := h.exists_src dc
    obtain ⟨_,_,t⟩ := (seq ⤇ D).triCat.cone f
    exact ⟨_,_,t.ext,(src_iff t).mp hf⟩
  · rintro ⟨_,_,⟨_,_,t⟩,k⟩
    exact ((src_iff t).mpr k).strong

lemma strongSeq_susp (dc : P.DirectComplete) (s : (seq ⤇ D).triCat.susp X Y) :
    P.StrongSeq Y ↔ P.StrongSeq X := by
  rw [strongSeq_iff dc,strongSeq_iff dc]
  constructor
  · rintro ⟨A,B,t,a,b⟩
    obtain ⟨_,u⟩ := (seq ⤇ D).triCat.exists_loop A
    obtain ⟨_,v⟩ := (seq ⤇ D).triCat.exists_loop B
    exact ⟨_,_,(s.ext_iff u v).mp t,(seq.stable_isConst.susp u).mp a,(P.stable_strongNull.susp v).mp b⟩
  · rintro ⟨A,B,t,a,b⟩
    obtain ⟨_,u⟩ := (seq ⤇ D).triCat.exists_susp A
    obtain ⟨_,v⟩ := (seq ⤇ D).triCat.exists_susp B
    exact ⟨_,_,(s.ext_iff u v).mpr t,(seq.stable_isConst.susp u).mpr a,(P.stable_strongNull.susp v).mpr b⟩

lemma StrongSeq.right (dc : P.DirectComplete)
    (t : (seq ⤇ D).triCat.ext X Y Z) (hx : P.StrongSeq X) (hy : P.StrongSeq Y) :
    P.StrongSeq Z := by
  let T := (seq ⤇ D).triCat
  obtain ⟨f,g,t⟩ := t
  obtain ⟨_,_,⟨a,_,s⟩,m,n⟩ := (strongSeq_iff dc).mp hx
  obtain ⟨_,_,⟨b,_,s'⟩,m',n'⟩ := (strongSeq_iff dc).mp hy
  obtain ⟨u,h⟩ := ((((Price.src_iff s).mpr ⟨m,n⟩).isColim dc).universal _ m').2 (f ≫ b)
  obtain ⟨_,_,k⟩ := T.cone u
  obtain ⟨c,_,r⟩ := t.compare k a b h.symm
  obtain ⟨_,_,q⟩ := T.cone c
  exact (strongSeq_iff dc).mpr ⟨_,_,q.ext,seq.stable_isConst.right k.ext m m',
    r _ P.stable_strongNull s s' q n n'⟩

lemma strong_const (P : Price D.triCat) (hc : seq.IsConst X) : P.StrongSeq X := by
  refine SRC.strong (P := P) (f := 𝟙 X) ⟨hc,fun _ => ?_⟩
  simp only [atV_id, P.rcost_id]; exact tendsto_const_nhds

lemma stable_strongSeq (dc : P.DirectComplete) :
    (seq ⤇ D).triCat.Stable P.StrongSeq := by
  refine .of_susp (P.strong_const seq.stable_isConst.zero) (strongSeq_susp dc) ?_
  intro X Y Z t hx hz
  obtain ⟨_,s⟩ := (seq ⤇ D).triCat.exists_loop Z
  exact StrongSeq.right dc (t.rot' s) ((strongSeq_susp dc s).mp hz) hx

end OAI.NumberTheory.Langlands.Price
