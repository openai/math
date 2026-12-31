module

public import OAI.NumberTheory.Langlands.Price.SeqBand
public import OAI.NumberTheory.Langlands.Cuts.SeqCut

/-!
# Finite-profile sequences: reduction to summits up to null errors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory DG

variable {D : DGCat.{0}} [Stable D] {P : Price D.triCat} {A X B : Diag seq D}

/-- A termwise cut (possibly with varying threshold). -/
structure SeqCut (P : Price D.triCat) (A X B : Diag seq D) : Prop where
  ext : (seq ⤇ D).triCat.ext A X B
  cuts (i : ℕ) : ∃ p, P.High p (A.ob i) ∧ P.Low p (B.ob i)

lemma seqCut {p : ℝ} (t : (seq ⤇ D).triCat.ext A X B)
    (c : ∀ i, P.IsCut p (A.ob i) (X.ob i) (B.ob i)) :
    P.SeqCut A X B :=
  ⟨t,fun i => ⟨p,(c i).high,(c i).low⟩⟩

lemma NullProfile.cut (hx : P.NullProfile X) (t : P.SeqCut A X B) :
    P.NullProfile A ∧ P.NullProfile B :=
  ⟨fun p => ((hx p).cut t.ext t.cuts).1,fun p => ((hx p).cut t.ext t.cuts).2⟩

lemma FiniteProfile.cut (hx : P.FiniteProfile X) (t : P.SeqCut A X B) :
    P.FiniteProfile A ∧ P.FiniteProfile B :=
  ⟨hx.dom (fun _ _ c => (c.cut t.ext t.cuts).1),
    hx.dom (fun _ _ c => (c.cut t.ext t.cuts).2)⟩

variable {R : Diag seq D → Prop}

lemma bounded_seq_induction {X : Diag seq D}
    (sm : ∀ (p : ℝ) (X : Diag seq D), (∀ i, P.InBand p (X.ob i)) → R X)
    (ext : ∀ ⦃A X B⦄, P.SeqCut A X B → R A → R B → R X)
    (hx : P.Bounded X.ob) : R X := by
  obtain ⟨_,_,b⟩ := hx
  refine P.induction_seq (δ := 1/2) (by norm_num) ?_ (fun _ _ _ _ t c => ext (seqCut t c)) b
  intro a Y h
  refine sm (a-1/4) Y (fun i => ?_)
  unfold InBand
  rw [sub_add_cancel, show a-1/4+1-1/4 = a+1/2 by ring]
  exact ⟨P.high_ge (h i).1,(h i).2⟩

lemma NullProfile.induct_bounded
    (pro : ∀ ⦃X⦄, seq.ProZero X → R X)
    (mass : ∀ ⦃X : Diag seq D⦄, P.MassNull X.ob → R X)
    (ext : ∀ ⦃A X B⦄, (seq ⤇ D).triCat.ext A X B → R A → R B → R X)
    (h : P.NullProfile X) (b : P.Bounded X.ob) : R X := by
  revert h
  refine bounded_seq_induction (R := fun X => P.NullProfile X → R X) ?_ ?_ b
  · intro p Y band nul
    obtain ⟨_,_,t,z,_,m⟩ := (nul p).summit band
    exact ext t (pro z) (mass (m rfl))
  · intro A X B t ha hb h
    exact ext t.ext (ha (h.cut t).1) (hb (h.cut t).2)

lemma NullProfile.isNull (h : P.NullProfile X) (dc : P.DirectComplete) : seq.IsNull X := by
  refine P.isNull_of_lower (fun p _ _ t cuts => P.isNull_of_upper (fun q _ _ u cuts' => ?_))
  have nul := ((h.cut (seqCut t cuts)).2.cut (seqCut u cuts')).1
  exact nul.induct_bounded (R := seq.IsNull) (fun _ z => z.isNull) (fun _ m => dc.isNull m)
    (fun _ _ _ => seq.stable_isNull.mid)
    ⟨q,p,fun i => ⟨(cuts' i).high,(cuts' i).low_A (cuts i).low⟩⟩

lemma FiniteProfile.induct
    (null : ∀ ⦃X⦄, P.NullProfile X → R X)
    (summit : ∀ ⦃X⦄, P.SeqSummit X → R X)
    (ext : ∀ ⦃A X B⦄, (seq ⤇ D).triCat.ext A X B → R A → R B → R X)
    (h : P.FiniteProfile X) : R X := by
  have bd (Y : Diag seq D) (b : P.Bounded Y.ob) : P.FiniteProfile Y → R Y := by
    refine bounded_seq_induction (R := fun X => P.FiniteProfile X → R X) ?_ ?_ b
    · intro p Z band hz
      obtain ⟨_,k⟩ := hz.finite p
      obtain ⟨_,_,t,z,s,_⟩ := k.summit band
      exact ext t (null (P.nullProfile_of_proZero z)) (summit s)
    · intro A X B t ha hb hx
      exact ext t.ext (ha (hx.cut t).1) (hb (hx.cut t).2)
  obtain ⟨a,b,k⟩ := h.compact
  obtain ⟨H,Y,t,c⟩ := P.cut_seq (b+1) X
  obtain ⟨M,L,u,d⟩ := P.cut_seq a Y
  have nH : P.NullProfile H := by
    intro p
    by_cases hp : p ∈ Set.Icc a b
    · exact cap_zero fun i => P.r_ge (P.high_ge (P.high_mono (c i).high (add_le_add hp.2 le_rfl)))
    · exact ((k p hp).cut t (seqCut t c).cuts).1
  have nL : P.NullProfile L := by
    intro p
    by_cases hp : p ∈ Set.Icc a b
    · exact cap_zero fun i => P.r_low (P.low_mono (d i).low hp.1)
    · exact (((k p hp).cut t (seqCut t c).cuts).2.cut u (seqCut u d).cuts).2
  exact ext t (null nH) (ext u
    (bd _ ⟨_,_,fun i => ⟨(d i).high,(d i).low_A (c i).low⟩⟩
      (((h.cut (seqCut t c)).2).cut (seqCut u d)).1)
    (null nL))

variable {C : DGCat.{0}} [Stable C] {Q : Price C.triCat}

lemma NullProfile.preserved (h : P.NullProfile X) (F : D.Obj ⥤ C.Obj)
    (hf : P.MapBounded Q F) (G : Diag seq D ⥤ Diag seq C) (hg : TriCat.Exact
      (C := (seq ⤇ D).triCat) (D := (seq ⤇ C).triCat) G)
    (leg : ∀ Y i, Nonempty ((G.obj Y).ob i ≅ F.obj (Y.ob i)))
    (pro : ∀ Y, seq.ProZero Y → seq.ProZero (G.obj Y)) :
    Q.NullProfile (G.obj X) := by
  intro p
  let S (Y) := Q.Cap (G.obj Y) p 0
  have ext : ∀ ⦃A Y B⦄, (seq ⤇ D).triCat.ext A Y B → S A → S B → S Y :=
    fun _ _ _ t a b => (a.ext b (t.map hg)).mono (zero_add 0).le
  have mass : ∀ ⦃Y : Diag seq D⦄, P.MassNull Y.ob → S Y := by
    intro Y m
    apply cap_of_tendsto
    obtain ⟨K,k⟩ := hf.mass
    refine squeeze_zero (fun _ => Q.r_nonneg ..)
      (fun i => (Q.r_le_mass ..).trans ((Q.mass_iso (leg Y i).some).trans_le (k _))) ?_
    simpa using m.small.const_mul K
  obtain ⟨d,hd⟩ := hf.phase
  obtain ⟨H,Y,t,c⟩ := P.cut_seq (p+1+d) X
  obtain ⟨M,L,u,b⟩ := P.cut_seq (p-d) Y
  have sh : S H := by
    refine cap_zero (fun i => (Q.r_iso p (leg H i).some).trans (Q.r_ge ?_))
    simpa using hd.ge (P.high_ge (c i).high)
  have sl : S L := by
    refine cap_zero (fun i => (Q.r_iso p (leg L i).some).trans (Q.r_low ?_))
    simpa using hd.low (b i).low
  exact ext t sh (ext u (((h.cut (seqCut t c)).2.cut (seqCut u b)).1.induct_bounded
    (fun Y z => Q.nullProfile_of_proZero (pro Y z) p) mass ext
    ⟨_,_,fun i => ⟨(b i).high,(b i).low_A (c i).low⟩⟩) sl)

end OAI.NumberTheory.Langlands.Price
