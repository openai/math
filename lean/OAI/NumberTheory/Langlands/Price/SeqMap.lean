module

public import OAI.NumberTheory.Langlands.Price.SeqConv
public import OAI.NumberTheory.Langlands.DG.SeqPost
public import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Transport of summit convergence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Filter Topology DG

section

variable {C : TriCat.{0}}

lemma cost_square (P : Price C) {X X' Y Y' : C} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {u : X ⟶ X'} {v : Y ⟶ Y'} [IsIso u] [IsIso v] (h : f ≫ v = u ≫ f') :
    P.cost f' = P.cost f := by
  rw [← P.cost_comp_iso f v, h, P.cost_iso_comp]

end

variable {C D : DGCat.{0}} [Stable C] [Stable D] {P : Price C.triCat} {Q : Price D.triCat}

section

variable {F : DG.Strict C D} {X Y : Diag seq C}

lemma SeqSummit.post (hx : P.SeqSummit X) (hF : P.MapBounded Q F.h) :
    Q.SeqSummit ((F.post seq).obj X) := by
  unfold SeqSummit
  have e : ((F.post seq).obj X).step = fun i => F.h.map (X.step i) := funext (F.post_step X)
  rw [e]
  exact hx.map F.exact hF

lemma SeqConv.post {f : X ⟶ Y} (hf : P.SeqConv f) (hF : P.MapBounded Q F.h) :
    Q.SeqConv ((F.post seq).h.map f) := by
  refine ⟨hf.isConst.post F, hf.bounded.map hF.phase.choose_spec, ?_⟩
  simp only [atV_post]
  exact hF.tendsto_cost F.exact hf.error

end

section

variable {F : DG.Strict C D} {X Y : Diag twr C}

lemma TwrSummit.post (hx : P.TwrSummit X) (hF : P.MapBounded Q F.h) :
    Q.TwrSummit ((F.post twr).obj X) := by
  unfold TwrSummit
  have e : ((F.post twr).obj X).back = fun i => F.h.map (X.back i) := funext (F.post_back X)
  rw [e]
  exact hx.map F.exact hF

lemma TwrConv.post {f : X ⟶ Y} (hf : P.TwrConv f) (hF : P.MapBounded Q F.h) :
    Q.TwrConv ((F.post twr).h.map f) := by
  refine ⟨hf.isConst.post F, hf.bounded.map hF.phase.choose_spec, ?_⟩
  simp only [atV_post]
  exact hF.tendsto_cost F.exact hf.error

end

section

variable {F : Enh C D} {X Y : Diag seq C}

lemma SeqSummit.comp (hx : P.SeqSummit X) (hF : P.MapBounded Q F.h) :
    Q.SeqSummit (F.comp X) := by
  unfold SeqSummit
  have e : (F.comp X).step = fun i => F.h.map (X.step i) := funext (F.comp_step X)
  rw [e]
  exact hx.map F.exact hF

lemma SeqConv.comp {f : X ⟶ Y} (hf : P.SeqConv f) (hF : P.MapBounded Q F.h) :
    Q.SeqConv ((F.post seq).h.map f) := by
  refine ⟨hf.isConst.comp F, hf.bounded.map hF.phase.choose_spec, ?_⟩
  simp only [atV_post_enh]
  exact hF.tendsto_cost F.exact hf.error

end

section

variable {F : Enh C D} {X Y : Diag twr C}

lemma TwrSummit.comp (hx : P.TwrSummit X) (hF : P.MapBounded Q F.h) :
    Q.TwrSummit (F.comp X) := by
  unfold TwrSummit
  have e : (F.comp X).back = fun i => F.h.map (X.back i) := funext (F.comp_back X)
  rw [e]
  exact hx.map F.exact hF

lemma TwrConv.comp {f : X ⟶ Y} (hf : P.TwrConv f) (hF : P.MapBounded Q F.h) :
    Q.TwrConv ((F.post twr).h.map f) := by
  refine ⟨hf.isConst.comp F, hf.bounded.map hF.phase.choose_spec, ?_⟩
  simp only [atV_post_enh]
  exact hF.tendsto_cost F.exact hf.error

end

section

variable {X X' Y Y' : Diag seq C}

lemma SeqSummit.iso (hx : P.SeqSummit X) (e : X ≅ X') : P.SeqSummit X' :=
  ⟨hx.bounded.of_iso (fun i => ⟨isoV e i⟩), hx.summable.congr fun i =>
    (P.cost_square (seq.naturality e.hom i)).symm⟩

lemma SeqConv.iso {f : X ⟶ Y} {f' : X' ⟶ Y'} (hf : P.SeqConv f)
    (u : X ≅ X') (v : Y ≅ Y') (h : f ≫ v.hom = u.hom ≫ f') : P.SeqConv f' := by
  refine ⟨hf.isConst.iso v, hf.bounded.of_iso (fun i => ⟨isoV u i⟩), hf.error.congr fun i => ?_⟩
  have h' := congrArg (fun g => atV g i) h
  simp only [atV_comp] at h'
  exact (P.cost_square h').symm

end

section

variable {X X' Y Y' : Diag twr C}

lemma TwrSummit.iso (hx : P.TwrSummit X) (e : X ≅ X') : P.TwrSummit X' :=
  ⟨hx.bounded.of_iso (fun i => ⟨isoV e i⟩), hx.summable.congr fun i =>
    (P.cost_square (twr.naturality e.hom i)).symm⟩

lemma TwrConv.iso {f : X ⟶ Y} {f' : X' ⟶ Y'} (hf : P.TwrConv f)
    (u : X ≅ X') (v : Y ≅ Y') (h : f ≫ v.hom = u.hom ≫ f') : P.TwrConv f' := by
  refine ⟨hf.isConst.iso u, hf.bounded.of_iso (fun i => ⟨isoV v i⟩), hf.error.congr fun i => ?_⟩
  have h' := congrArg (fun g => atV g i) h
  simp only [atV_comp] at h'
  exact (P.cost_square h').symm

end

lemma directComplete_iff_seq :
    P.DirectComplete ↔ ∀ (X : Diag seq C), P.SeqSummit X → ∃ Y, ∃ f : X ⟶ Y, P.SeqConv f := by
  refine ⟨fun h _ hx => h.seqConv hx, fun h V a hx => ?_⟩
  have hv : P.SeqSummit (seq.mk V a) := by
    unfold SeqSummit
    rw [funext (seq.mk_step V a)]
    exact hx
  obtain ⟨Y, f, hf⟩ := h _ hv
  obtain ⟨e⟩ := hf.isConst.iso_const
  have hg : P.SeqConv (f ≫ e.hom) := hf.iso (Iso.refl _) e (Category.id_comp _).symm
  refine ⟨Y.ob 0, atV (f ≫ e.hom), ?_, hg.error⟩
  intro i
  have hh := seq.naturality (f ≫ e.hom) i
  rw [seq.mk_step, seq.const_step, Category.comp_id] at hh
  exact hh

lemma inverseComplete_iff_twr :
    P.InverseComplete ↔ ∀ (X : Diag twr C), P.TwrSummit X → ∃ Y, ∃ f : Y ⟶ X, P.TwrConv f := by
  refine ⟨fun h _ hx => h.twrConv hx, fun h V a hx => ?_⟩
  have hv : P.TwrSummit (twr.mk V a) := by
    unfold TwrSummit
    rw [funext (twr.mk_back V a)]
    exact hx
  obtain ⟨Y, f, hf⟩ := h _ hv
  obtain ⟨e⟩ := hf.isConst.iso_const
  have hg : P.TwrConv (e.inv ≫ f) := hf.iso e (Iso.refl _) (by simp)
  refine ⟨Y.ob 0, atV (e.inv ≫ f), ?_, hg.error⟩
  intro i
  have hh := twr.naturality (e.inv ≫ f) i
  rw [twr.const_back, twr.mk_back, Category.id_comp] at hh
  exact hh.symm

end OAI.NumberTheory.Langlands.Price
