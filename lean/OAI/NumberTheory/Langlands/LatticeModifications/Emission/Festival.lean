module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot.Flock
public import OAI.NumberTheory.Langlands.LatticeModifications.Reunion
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Slab
import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Sample

/-!
# Walking in samples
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

def Waves (π : (W.bind Z).Reindex U) (γ : ∀ i, TempoBand (Z i)) (u : Tempo U)
    (t : ∀ i, Tempo (Z i)) : Prop :=
  ∀ᶠ i in W.f, u.Sync (π.piece i) (t i) ∧ (γ i).time (t i)

namespace Years

structure Festival (x : Years K S) (π : (W.bind Z).Reindex U)
    (β : TempoBand U) (γ : ∀ i, TempoBand (Z i))
    (p : x.Buttons) (s : ℕ → ℕ) (A : S.Patch) (g F : Face) : Prop where
  ci : W.CI
  bij : Function.Bijective π
  full : x.Ground β p s A g F
  rows : ∀ᶠ i in W.f,
    (x.pull (π.piece i)).Ground (γ i) (p.pull (π.piece i)) s (A.pull (π.piece i)) g F

namespace Festival

variable {β : TempoBand U} {A : S.Patch} {g F : Face} {a b : S.Pad U}

omit [Serre.Available] in
lemma piece (ha : A.Fits β g F a) (wa : Waves π γ a.tempo t) :
    ∀ᶠ i in W.f, (A.pull (π.piece i)).Fits (γ i) g F (a.piece (π.piece i) (t i)) := by
  have sy : ∀ᶠ i in W.f,
      Deck.Sync (π.piece i) {a.card} {(a.piece (π.piece i) (t i)).card} :=
    wa.mono fun _ s => Deck.sync_singleton ⟨s.1,rfl,rfl⟩
  filter_upwards [wa,(Theme.Patch.ok_sample π sy).mp ha.works] with i w o
  exact Theme.Patch.fits ha.pal w.2 o

variable (h : x.Festival π β γ p s A g F)
include h

omit [Serre.Available] in
lemma choir (ha : A.Fits β g F a) (wa : Waves π γ a.tempo t) :
    x.Choir π p s g a.data where
  ci := h.ci
  bij := h.bij
  full := h.full.grown ha
  rows := (h.rows.and (piece ha wa)).mono fun _ t => t.1.grown t.2

private lemma flock (D : Depot K) :
    D.Flock x π β γ p s (A.sector U g F)
      (fun i => (A.pull (π.piece i)).sector (Z i) g F)
      (fun _ _ => True) (fun _ => g) where
  ci := h.ci
  bij := h.bij
  left := h.full.proud D
  right := h.rows.mono fun _ t => t.proud D
  opens _ := .of_forall fun _ => by intro d _ m h; exact h
  window _ _ _ _ _ _ _ := by rw [Face.route_self]; exact Lab.Window.id _ _

omit [Serre.Available] in
private lemma span (ha : A.Fits β g F a) (wa : Waves π γ a.tempo t) :
    (Theme.assembly π β γ (A.sector U g F)
      (fun i => (A.pull (π.piece i)).sector (Z i) g F) (fun _ _ => True)).Span a (fun i => a.piece (π.piece i) (t i)) where
  time := ha.in_time
  right := piece ha wa
  pal := ⟨ha.pal,.of_forall (fun _ => ha.pal),fun _ => rfl,trivial⟩
  card := wa.mono fun _ t => ⟨t.1,rfl,rfl⟩
  merge := (Theme.gather_iff h.bij _ _).mpr fun _ => rfl

open Lab
variable [Price.InitialAPI] [BookLaw] [Theme.GrowLaw]

lemma walk (l : D.Law)
    (ha : A.Fits β g F a) (wa : Waves π γ a.tempo t)
    (hb : A.Fits β g F b) (wb : Waves π γ b.tempo v)
    (le : a.tempo ≤ b.tempo) (le' : ∀ᶠ i in W.f, t i ≤ v i) :
    Slab W (D.crowd x π g a.data).A (D.crowd x π g b.data).A (D.walk x A g F a b)
      (D.scan x π g a.data) (D.scan x π g b.data)
      (fun i => D.walk (x.pull (π.piece i)) (A.pull (π.piece i)) g F
        (a.piece (π.piece i) (t i)) (b.piece (π.piece i) (v i))) := by
  have va := h.span ha wa
  have vb := h.span hb wb
  have m : (Theme.assembly π β γ (A.sector U g F)
      (fun i => (A.pull (π.piece i)).sector (Z i) g F) (fun _ _ => True)).Match F (fun _ => F) :=
    ⟨⟨h.full.sub,le_rfl⟩,.of_forall (fun _ => ⟨h.full.sub,le_rfl⟩),fun _ => rfl,trivial⟩
  have z := (((h.flock D).valid l).mixer va vb le le' m ha.pal.2
    (.of_forall fun _ => ha.pal.2) hb.pal.2 (.of_forall fun _ => hb.pal.2)).square
  rw [(h.full.tracks l.toBasicLaw).eq ha hb le]
  refine Slab.congr ⟨z.cheap,z.sq.w⟩ ?_
  filter_upwards [h.rows,va.right,vb.right,le'] with i a b c t
  exact ((a.tracks l.toBasicLaw).eq b c t).symm

end Festival
end Years
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
