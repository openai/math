module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Festival
import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Sample

/-!
# Walks sampled through stronger pads

Variant of `Years.Festival` that allows rows inhabiting stricter appointments.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply Travel _root_.CategoryTheory Filter Topology
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {D : Depot K}
variable {I : Type} {U : UFrame I} {S : Theme I} {x : Years K S} {p : x.Buttons} {s : ℕ → ℕ}
variable {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
  {π : (W.bind Z).Reindex U}

variable {γ : ∀ i, TempoBand (Z i)}
  {t v : ∀ i, Tempo (Z i)}

structure RallyPad (π : (W.bind Z).Reindex U) (β : TempoBand U) (γ : ∀ i, TempoBand (Z i))
    (A : S.Patch) (C : ∀ i, (S.pull (π.piece i)).Patch) (g F : Face)
    (a : S.Pad U) (t : ∀ i, Tempo (Z i)) : Prop where
  full : A.Fits β g F a
  rows : ∀ᶠ i in W.f, (C i).Fits (γ i) g F (a.piece (π.piece i) (t i))
  sync : ∀ᶠ i in W.f, a.tempo.Sync (π.piece i) (t i)

namespace Years

structure Rally (x : Years K S) (π : (W.bind Z).Reindex U)
    (β : TempoBand U) (γ : ∀ i, TempoBand (Z i))
    (p : x.Buttons) (s : ℕ → ℕ)
    (A : S.Patch) (C : ∀ i, (S.pull (π.piece i)).Patch) (g F : Face) : Prop where
  ci : W.CI
  bij : Function.Bijective π
  full : x.Ground β p s A g F
  rows : ∀ᶠ i in W.f,
    (x.pull (π.piece i)).Ground (γ i) (p.pull (π.piece i)) s (C i) g F
  opens : ∀ᶠ i in W.f, (C i).Opens (A.pull (π.piece i)) (γ i) F

namespace Rally

variable {β : TempoBand U} {A : S.Patch} {C : ∀ i, (S.pull (π.piece i)).Patch}
  {g F : Face} {a b : S.Pad U}

variable (h : x.Rally π β γ p s A C g F)
include h

omit [Serre.Available] in
lemma choir (ha : RallyPad π β γ A C g F a t) :
    x.Choir π p s g a.data where
  bij := h.bij
  ci := h.ci
  full := h.full.grown ha.full
  rows := (h.rows.and ha.rows).mono fun _ r => r.1.grown r.2

private lemma flock (D : Depot K) :
    D.Flock x π β γ p s (A.sector U g F)
      (fun i => (C i).sector (Z i) g F)
      (fun _ _ => True) (fun _ => g) where
  ci := h.ci
  bij := h.bij
  left := h.full.proud D
  right := h.rows.mono fun _ t => t.proud D
  opens hm := (hm.2.and h.opens).mono fun _ z _ v => z.2 (v.mono z.1.2)
  window _ _ _ _ _ _ _ := by rw [Face.route_self]; exact Lab.Window.id _ _

omit [Serre.Available] in
private lemma span (ha : RallyPad π β γ A C g F a t) :
    (Theme.assembly π β γ (A.sector U g F)
      (fun i => (C i).sector (Z i) g F) (fun _ _ => True)).Span a
        (fun i => a.piece (π.piece i) (t i)) where
  time := ha.full.in_time
  right := ha.rows
  pal := ⟨ha.full.pal, .of_forall (fun _ => ha.full.pal), fun _ => rfl, trivial⟩
  card := ha.sync.mono fun _ t => ⟨t,rfl,rfl⟩
  merge := (Theme.gather_iff h.bij _ _).mpr fun _ => rfl

open Lab
variable [Price.InitialAPI] [BookLaw] [Theme.GrowLaw]

lemma walk (l : D.Law)
    (ha : RallyPad π β γ A C g F a t)
    (hb : RallyPad π β γ A C g F b v)
    (le : a.tempo ≤ b.tempo) (le' : ∀ᶠ i in W.f, t i ≤ v i) :
    Slab W (D.crowd x π g a.data).A (D.crowd x π g b.data).A (D.walk x A g F a b)
      (D.scan x π g a.data) (D.scan x π g b.data)
      (fun i => D.walk (x.pull (π.piece i)) (C i) g F
        (a.piece (π.piece i) (t i)) (b.piece (π.piece i) (v i))) := by
  have va := h.span ha
  have vb := h.span hb
  have m : (Theme.assembly π β γ (A.sector U g F)
      (fun i => (C i).sector (Z i) g F) (fun _ _ => True)).Match F (fun _ => F) :=
    ⟨⟨h.full.sub,le_rfl⟩,.of_forall (fun _ => ⟨h.full.sub,le_rfl⟩),fun _ => rfl,trivial⟩
  have z := (((h.flock D).valid l).mixer va vb le le' m ha.full.pal.2
    (.of_forall fun _ => ha.full.pal.2) hb.full.pal.2 (.of_forall fun _ => hb.full.pal.2)).square
  rw [(h.full.tracks l.toBasicLaw).eq ha.full hb.full le]
  refine Slab.congr ⟨z.cheap,z.sq.w⟩ ?_
  filter_upwards [h.rows,va.right,vb.right,le'] with i a b c t
  exact ((a.tracks l.toBasicLaw).eq b c t).symm

end Rally
end Years
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
