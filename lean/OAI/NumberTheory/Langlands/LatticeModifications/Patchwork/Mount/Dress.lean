module

public import OAI.NumberTheory.Langlands.LatticeModifications.Patchwork.Embroidery
import OAI.NumberTheory.Langlands.LatticeModifications.Patchwork.Mount.Fabric
public import OAI.NumberTheory.Langlands.LatticeModifications.Matins
import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Primed.Sorted
import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Easel

/-!
# Badge cubes to edges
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

open Siesta

private lemma remit {t T : Tray} {F S b} (u : t.kit ≤ T.kit)
    (h : Remit T F S b) : Remit t F S b where
  sub a := h.sub (a.trans u.1)
  cat c a := h.cat c (a.trans u.1)
  lags a b c d e f g i j :=
    h.lags (a.trans u.1) b c ((Kit.marked_iff u a).mp d) e (f.trans u.1) g i
      ((Kit.before_iff u f (d.subset.trans a)).mp j)
  stretch k := by
    obtain ⟨v,a,b⟩ := h.stretch k
    exact ⟨v,a,fun _ c => b _ (c.trans u.1)⟩

private lemma rated {t T : Tray} {F b r} {q q' : Scale} (u : t.kit ≤ T.kit)
    (e : ∀ i ∈ t.kit.tokens, (∃ n b, i.kind = .mark n b) → q.factor i = q'.factor i)
    (h : Rated T F b q' r) : Rated t F b q r := fun _ _ a g c d f =>
  (h _ _ (a.trans u.1) g c ((Kit.marked_iff u a).mp d) f).trans
    (Finset.prod_congr rfl fun _ z => (e _ (a (d.subset z)) (mark z)).symm)

namespace Stitch
include s

private lemma stock :
    ∀ᶠ i in U.f,
      Remit (p.all.tray i) p.F ((p.all.tray i).shelf p.F) (p.scheme.base (p.draft i)) ∧
      Rated (p.all.tray i) p.F (p.scheme.base (p.draft i)) (p.scale r i) (r i) := by
  filter_upwards [s.legible,s.primed.sorted] with i l t
  exact ⟨l.remit,l.rated t (fun _ _ => rfl)⟩

private lemma epoch (a : p.Seam n (p.scale r) d k) : d.epoch = p.all.epoch := by
  unfold Deck.epoch
  rw [(p.synced (a.sub (a.decks.valid.first_mem a.decks.nonempty))).1,
      (p.synced (s.valid.all.first_mem ⟨_,p.a_all⟩)).1]

variable [PaintLaw]

private lemma morning (g : p.Fit x m n r w vol d k) :
    (p.sew x m w).y.Matins U (p.sew x m w).buttons p.d d p.F k
      (fun i => p.scheme.base (p.draft i)) r (fun i => (p.all.tray i).shelf p.F)
      (fun i => (w i).b) where
  toEquipped := s.attire
  nonempty := Finset.singleton_nonempty _
  decks := g.seam.decks
  sound := g.seam.sound
  bright := ⟨_,g.positive⟩
  remit := s.stock.mono fun i z =>
    remit (Deck.kit_mono s.valid.all g.seam.sub i) z.1
  frozen := by
    rw [s.epoch g.seam]
    exact s.primed.choir.frozen
  rated := by
    filter_upwards [s.stock,g.seam.decks.kit,g.seam.factors] with i z t f
    refine rated (Deck.kit_mono s.valid.all g.seam.sub i) ?_ z.2
    change k.kit i = (d.tray i).kit at t
    exact t ▸ f
  stamped := by
    filter_upwards [g.seam.decks.tray,g.valid,g.writes,g.gear] with i t v wt e
    change (k i).tray = _ at t
    change Stamped _ _ _ (((p.sew x m w).y i).gear (k i))
    rw [← t,e]
    have a := (Book.grade_spec v).2
    exact wt.stamped a
  heated := .of_forall fun _ _ _ _ _ v => rota_open _ _ _ _ v
  ashes := by rw [s.epoch g.seam]; exact s.ashes

lemma edge [Serre.Available.{0}] [MatinsLaw] [SiestaLaw]
    (a : p.Seam n (p.scale r) d k) (can : p.scheme.Can d) :
    p.Edge x m n r w vol d k :=
  let g := s.fit a can
  let h := MatinsLaw.shortDay (s.morning g)
  ⟨g,h,SiestaLaw.sheen h⟩

end Stitch
end Mount

end OAI.NumberTheory.Langlands.LatticeModifications.Patchwork
