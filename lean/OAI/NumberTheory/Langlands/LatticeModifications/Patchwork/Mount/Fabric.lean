module

public import OAI.NumberTheory.Langlands.LatticeModifications.Patchwork.Embroidery
import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Legible.Legacy
import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Reserve
import OAI.NumberTheory.Langlands.LatticeModifications.Patchwork.Rigid
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Clone
import OAI.NumberTheory.Langlands.LatticeModifications.Stocks

/-!
# The common fabric: book and station checks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Patchwork


open Filter Supply Vacuum Easel Dust PIT Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} {U : UFrame I}

namespace Mount
variable {p : Mount U} {x : Years K T} {m n : T.Records}
  {r : I → RateCard} {w : Fibres x} {vol : (Col → ℝ) → ℝ}
  {d : Deck U} {k : T.Records}
  (s : p.Stitch x m n r w vol)

private lemma broad {N : Ac.{0}} [Tensor N] {b c : Book N Token} {A B}
    (a : b.Valid A) (d : c.Valid B) (sub : A ⊆ B) (h : Book.Agrees A b c) :
    (b.grade A).Covers (c.grade B) A := by
  have t := (Book.grade_spec a).2.trans (h.trans ((Book.grade_spec d).2.symm.mono sub))
  exact Graded.covers_of_focused (Book.grade_focused a) (Book.grade_focused d) sub t

private lemma writes_smaller {N : Ac.{0}} [Tensor N] {S : Scheme} {d T b} {v : Book N Token}
    (h : S.Writes d T b v) {t : Tray} (u : t.kit.tokens ⊆ T.kit.tokens) :
    S.Writes d t b v :=
  ⟨fun g => h.page (g.trans u),h.unit, fun e g => h.mul e (g.trans u)⟩

lemma Seam.incl {q} (a : p.Seam n q d k) :
    ∀ᶠ i in U.f, (k i).tray ⊆ p.all.tray i :=
  a.decks.tray.mono fun i h => h.subset.trans (Deck.tray_mono a.sub i)

namespace Stitch
include s

lemma legible : ∀ᶠ i in U.f, p.scheme.Legible (p.draft i) (p.all.tray i) :=
  s.primed.choir.legible

private lemma legacy :
    ∀ᶠ i in U.f,
      (m i).tray ⊆ p.all.tray i ∧ p.scheme.Legible (p.draft i) (m i).tray ∧
      ∀ q ∈ (m i).tray, p.scheme.tone q.name = .old := by
  filter_upwards [s.records,s.legible] with i h l
  have e : (m i).tray ⊆ p.all.tray i := h.2.1 ▸ h.2.2.2.2.sub
  refine ⟨e,l.mono e,?_⟩
  rw [h.1]
  simpa [Deck.tray,Card.ticket] using p.tone_a

lemma seam : p.Seam n (p.scale r) {p.a} m := by
  have sub := Finset.singleton_subset_iff.mpr p.a_all
  refine ⟨sub, s.valid.decks sub (Finset.singleton_nonempty _) (s.records.mono fun _ => And.left),
    s.records.mono (fun _ t => t.2.2.1), s.records.mono (fun _ t => t.2.2.2.2), ?_⟩
  filter_upwards [s.rate,s.legacy] with i g h x hx k
  exact (g x hx k).trans (h.2.1.factor_old h.2.2 _ hx).symm

variable [PaintLaw]

private lemma cloth :
    ∀ᶠ i in U.f,
      ((p.sew x m w).b i).Valid (p.all.kit i).tokens ∧
      p.scheme.Writes (p.draft i) (p.all.tray i) (w i).b ((p.sew x m w).b i) := by
  filter_upwards [s.legible,s.primed.stock] with i l b
  exact ⟨PaintLaw.valid l b.valid,PaintLaw.writes l b.valid b.flat⟩

private lemma fits : ∀ᶠ i in U.f, (p.sew x m w).Fits i := by
  filter_upwards [s.legacy,s.old,s.cloth] with i h a c
  obtain ⟨b,g,v,e⟩ := a
  have u := Tray.tokens_mono h.1
  have vv := c.1.mono u
  refine ⟨u,e.trans ?_,fun j => broad (c.1.mono j) c.1 j (.refl ..)⟩
  exact rigid (Book.grade_focused v) (Book.grade_focused vv)
    (broad v vv (Finset.Subset.refl _) (g.symm.trans (h.2.1.agrees h.2.2 _)))

lemma attire : (p.sew x m w).y.Equipped U (p.sew x m w).buttons :=
  let ⟨_,e⟩ := s.equipped
  (p.sew x m w).equipped e s.spigot s.fits

lemma fit (a : p.Seam n (p.scale r) d k) (can : p.scheme.Can d) :
    p.Fit x m n r w vol d k := by
  have v := (a.incl.and s.cloth).mono fun _ h => h.2.1.mono (Tray.tokens_mono h.1)
  have g := (a.incl.and s.fits).mono fun i h =>
    (p.sew x m w).fits (n := k i) h.2 (Tray.tokens_mono h.1)
  refine ⟨a,(s.legible.and a.incl).mono (fun _ h => h.1.mono h.2),v,
    (a.incl.and s.cloth).mono (fun _ h => writes_smaller h.2.2 (Tray.tokens_mono h.1)),g,?_⟩
  apply (PaintLaw.positive s.primed a.sub can).clone
  filter_upwards [a.decks.kit,a.factors,g,v] with i ki f e u
  refine ⟨ki.symm,fun _ _ _ t => Finset.prod_congr rfl fun _ mt => (f _ (t mt) (mark mt)).symm,?_⟩
  change Book.Agrees _ (((p.sew x m w).y i).gear (k i)).book _
  rw [e]
  exact (Book.grade_spec u).2

end Stitch
end Mount

end OAI.NumberTheory.Langlands.LatticeModifications.Patchwork
