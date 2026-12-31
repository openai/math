module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid
public import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.CategoryTheory.Langlands.ExactChainBasic

/-!
# Descent on a positive grid

Consequences of recognition. See P4 `pair:descent`.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid

open scoped Ac

variable {s : GridShape} {C : TriCat.{0}} {E : Ac.{0}} [Abel E]
variable {G : Grid s C E} {X Y Z W : C.ac} {f : Mor X Y} {g : Mor Y Z}

omit [Abel E] in
lemma edge_natural (G : Grid s C E) (f : Mor X Y) (t : s.Test) (n : ℕ) :
    (G.eval _).map f ≫ₐ G.edge Y t n = G.edge X t n ≫ₐ (G.eval _).map f :=
  (G.d t n).natural f

lemma Epi.seq (hf : G.Epi f) (hg : G.Epi g) : G.Epi (f ≫ₐ g) :=
  ⟨hf.source, hg.target, fun i ↦ by rw [AF.map_seq]; exact (hf.epic i).seq (hg.epic i)⟩

lemma Mono.seq (hf : G.Mono f) (hg : G.Mono g) : G.Mono (f ≫ₐ g) :=
  ⟨hf.source, hg.target, fun i ↦ by rw [AF.map_seq]; exact (hf.monic i).seq (hg.monic i)⟩

namespace Good

open CategoryTheory.Langlands

variable (h : G.Good)
include h

lemma mono (t : C.tri f.untri g.untri) (hx : G.Pos X) (hz : G.Pos Z) : G.Mono f :=
  ⟨hx, h.ext hx hz t.ext, fun i ↦ (h.short t hx hz i).monic⟩

lemma epi (t : C.tri f.untri g.untri) (hx : G.Pos X) (hz : G.Pos Z) : G.Epi g :=
  ⟨h.ext hx hz t.ext, hz, fun i ↦ (h.short t hx hz i).epic⟩

lemma coker (t : C.tri f.untri g.untri) (hx : G.Pos X) (hz : G.Pos Z) : G.Coker f g :=
  ⟨h.epi t hx hz, hx, fun i ↦ (h.short t hx hz i).exact⟩

lemma quotient (hf : G.Mono f) :
    ∃ Z, ∃ g : Mor Y Z, C.tri f.untri g.untri ∧ G.Epi g := by
  obtain ⟨Z, g, t⟩ := C.cone f.untri
  let g' : Mor Y (C.pack Z) := g
  have t' : C.tri f.untri g'.untri := t
  exact ⟨_, g', t', h.epi t' hf.source (h.cone t' hf)⟩

lemma kernel (hg : G.Epi g) :
    ∃ X, ∃ f : Mor X Y, C.tri f.untri g.untri ∧ G.Mono f := by
  obtain ⟨X, f, t⟩ := C.fiber g.untri
  let f' : Mor (C.pack X) Y := f
  have t' : C.tri f'.untri g.untri := t
  exact ⟨_, f', t', h.mono t' (h.fiber t' hg) hg.target⟩

lemma iso (hf : G.Mono f) (he : G.Epi f) : f.IsIso := by
  obtain ⟨Z, g, t, hg⟩ := h.quotient hf
  refine (t.iso₁ (h.detect hg.target ?_)).out
  intro i
  have heq := (h.short t hf.source hg.target i).exact.epic_iff.mp (he.epic i)
  exact (hg.epic i).cancel.mp (by rw [heq, Mor.zero_seq, Mor.zero_seq])

lemma conservative (hx : G.Pos X) (hy : G.Pos Y) (hf : ∀ i, ((G.eval i).map f).IsIso) :
    f.IsIso :=
  h.iso ⟨hx, hy, fun i ↦ (hf i).monic⟩ ⟨hx, hy, fun i ↦ (hf i).epic⟩

lemma eq_zero (hx : G.Pos X) (hy : G.Pos Y) (hf : ∀ i, (G.eval i).map f = 0) : f = 0 := by
  have ha : G.Accepts f := fun t ↦ by
    simpa only [hf, Mor.range_zero, ExactMod.bot_iff] using h.tests hy t
  obtain ⟨Z, q, hq, he⟩ := h.realize hx hy ha
  have hm : G.Mono q := ⟨hy, hq.target, fun i ↦ (hq.exact i).monic_iff.mpr (hf i)⟩
  exact (h.iso hm hq.toEpi).cancel_right.mp (by rw [he, Mor.zero_seq])

lemma hom_ext (hx : G.Pos X) (hy : G.Pos Y) {f f' : Mor X Y}
    (hf : ∀ i, (G.eval i).map f = (G.eval i).map f') : f = f' :=
  sub_eq_zero.mp (h.eq_zero hx hy (by simp [hf]))

lemma epi_cancel (hf : G.Epi f) (hz : G.Pos Z) {g g' : Mor Y Z}
    (he : f ≫ₐ g = f ≫ₐ g') : g = g' :=
  h.hom_ext hf.target hz fun i ↦
    (hf.epic i).cancel.mp (by rw [← AF.map_seq, ← AF.map_seq, he])

lemma mono_cancel (hx : G.Pos X) (hg : G.Mono g) {f f' : Mor X Y}
    (he : f ≫ₐ g = f' ≫ₐ g) : f = f' :=
  h.hom_ext hx hg.source fun i ↦
    (hg.monic i).cancel.mp (by rw [← AF.map_seq, ← AF.map_seq, he])

lemma descend (hf : G.Epi f) (hz : G.Pos Z) (q : Mor X Z)
    (hk : ∀ i, ((G.eval i).map f).ker ≤ ((G.eval i).map q).ker) :
    ∃ g : Mor Y Z, f ≫ₐ g = q := by
  obtain ⟨W, k, t, hm⟩ := h.kernel hf
  refine t.desc (k := q.untri) (show k ≫ₐ q = 0 from ?_)
  apply h.eq_zero hm.source hz
  intro i
  rw [AF.map_seq]
  exact Mor.ext fun w ↦ by
    rw [Mor.seq_apply, Mor.zero_apply]
    exact hk i ((h.short t hm.source hf.target i).exact.apply_eq_zero w)

lemma lift (hx : G.Pos X) (hg : G.Mono g) (q : Mor X Z)
    (hr : ∀ i, ((G.eval i).map q).range ≤ ((G.eval i).map g).range) :
    ∃ f : Mor X Y, f ≫ₐ g = q := by
  obtain ⟨W, c, t, he⟩ := h.quotient hg
  refine t.lift (k := q.untri) (show q ≫ₐ c = 0 from ?_)
  apply h.eq_zero hx he.target
  intro i
  rw [AF.map_seq]
  exact Mor.ext fun x ↦ by
    rw [Mor.seq_apply, Mor.zero_apply]
    exact ((h.short t hg.source he.target i).exact _).mpr (hr i ⟨x, rfl⟩)

lemma epi_iso (hf : G.Epi f) {q : Mor X Z} (hq : G.Epi q)
    (hk : ∀ i, ((G.eval i).map f).ker = ((G.eval i).map q).ker) :
    ∃ e : IsoA Y Z, f ≫ₐ e.hom = q := by
  obtain ⟨g, hg⟩ := h.descend hf hq.target q fun i ↦ (hk i).le
  obtain ⟨g', hg'⟩ := h.descend hq hf.target f fun i ↦ (hk i).ge
  have hy := h.epi_cancel hf hf.target (g := g ≫ₐ g') (g' := aid _)
    (by rw [← Mor.seq_assoc, hg, hg', Mor.seq_aid])
  have hz := h.epi_cancel hq hq.target (g := g' ≫ₐ g) (g' := aid _)
    (by rw [← Mor.seq_assoc, hg', hg, Mor.seq_aid])
  exact ⟨⟨g, g', hy, hz⟩, hg⟩

lemma mono_iso (hg : G.Mono g) {q : Mor X Z} (hq : G.Mono q)
    (hr : ∀ i, ((G.eval i).map q).range = ((G.eval i).map g).range) :
    ∃ e : IsoA X Y, e.hom ≫ₐ g = q := by
  obtain ⟨f, hf⟩ := h.lift hq.source hg q fun i ↦ (hr i).le
  obtain ⟨f', hf'⟩ := h.lift hg.source hq g fun i ↦ (hr i).ge
  have hx := h.mono_cancel hq.source hq (f := f ≫ₐ f') (f' := aid _)
    (by rw [Mor.seq_assoc, hf', hf, Mor.aid_seq])
  have hy := h.mono_cancel hg.source hg (f := f' ≫ₐ f) (f' := aid _)
    (by rw [Mor.seq_assoc, hf, hf', Mor.aid_seq])
  exact ⟨⟨f, f', hx, hy⟩, hf⟩

lemma coker_zero (hc : G.Coker f g) : f ≫ₐ g = 0 :=
  h.eq_zero hc.dom hc.target (fun i ↦ by rw [AF.map_seq, (hc.exact i).seq_eq_zero])

lemma tri_of_coker (hf : G.Mono f) (hc : G.Coker f g) : C.tri f.untri g.untri := by
  obtain ⟨W, g', t, he⟩ := h.quotient hf
  obtain ⟨e, rfl⟩ := h.epi_iso he hc.toEpi (fun i ↦
    (h.short t hf.source he.target i).exact.range.symm.trans (hc.exact i).range)
  exact t.of_iso (.refl _) (.refl _) e.untri (h₂ := (Mor.aid_seq (g' ≫ₐ e.hom)).symm)

/-- If `f` admits a positive cokernel, it has a positive image factorization. -/
lemma image (hc : G.Coker f g) :
    ∃ I, ∃ p : Mor X I, ∃ k : Mor I Y,
      G.Epi p ∧ G.Mono k ∧ p ≫ₐ k = f ∧ C.tri k.untri g.untri := by
  obtain ⟨I, k, t, hk⟩ := h.kernel hc.toEpi
  have r i : ((G.eval i).map f).range = ((G.eval i).map k).range :=
    (hc.exact i).range.trans (h.short t hk.source hc.target i).exact.range.symm
  obtain ⟨p, rfl⟩ := h.lift hc.dom hk f (fun i ↦ (r i).le)
  refine ⟨_, p, k, ⟨hc.dom, hk.source, fun i ↦ Mor.epic_iff_range.mpr ?_⟩, hk, rfl, t⟩
  apply (hk.monic i).push_injective
  rw [Mor.push_top, ← Mor.range_seq, ← AF.map_seq, r]

lemma accepts_iff (hx : G.Pos X) (hy : G.Pos Y) :
    G.Accepts f ↔ ∃ Z, ∃ q : Mor Y Z, G.Coker f q := by
  constructor
  · intro ha
    obtain ⟨_, _, hc, _⟩ := h.realize hx hy ha
    exact ⟨_, _, hc⟩
  · rintro ⟨Z, q, hc⟩ t
    exact (ExactMod.quotient_iff (fun n ↦ (G.eval (s.atTerm t n)).map q)
      (fun _ ↦ hc.epic _) (fun _ ↦ (hc.exact _).range.symm)
      (fun n ↦ (G.edge_natural q t n).symm)).mpr (h.tests hc.target t)

end Good
end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid
