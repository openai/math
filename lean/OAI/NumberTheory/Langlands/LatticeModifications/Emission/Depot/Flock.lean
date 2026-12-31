module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Proud
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ScanLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Samples across Era farms
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot

open Supply Travel _root_.CategoryTheory Filter Topology
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {D : Depot K}
variable {I : Type} {U : UFrame I} {S : Theme I} {x : Years K S} {p : x.Buttons} {s : ℕ → ℕ}
variable {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
  {π : (W.bind Z).Reindex U}

open Lab

lemma stock (l : D.BasicLaw) (ci : W.CI)
    {R : ∀ i, Theme (H i)} {y : ∀ i, Years K (R i)} {G : Face} {m : ∀ i, (R i).Records}
    {q : ∀ i, (y i).Buttons}
    (h : ∀ᶠ i in W.f, (y i).Grown (Z i) (q i) s G (m i)) :
    (Catalog.family W (fun i => D.Venue (Z i) (y i) G (m i))).Stock (G.light s) :=
  ⟨ci,inferInstance,h.mono fun _ t =>
    ⟨inferInstanceAs (Finite ↥G), l.base.bench t, (Route.enters_id _).toSafe, one_pos⟩⟩

lemma crowd_stock (l : D.BasicLaw) (ci : W.CI) {F : Face} {m : S.Records}
    (h : ∀ᶠ i in W.f,
      (x.pull (π.piece i)).Grown (Z i) (p.pull (π.piece i)) s F (m.pull (π.piece i))) :
    (D.crowd x π F m).Stock (F.light s) :=
  stock l ci h

section
variable [Price.InitialAPI] (l : D.Law) (ci : W.CI)
  {ρ : Face → Face} {F G : Face} {m n : S.Records}
include l ci

private lemma incl_square (bij : Function.Bijective π) (h : x.Incl U p s (ρ F) m n 1)
    (r : ∀ᶠ i in W.f,
      (x.pull (π.piece i)).Incl (Z i) (p.pull (π.piece i)) s (ρ F)
        (m.pull (π.piece i)) (n.pull (π.piece i)) 1) :
    ((D.sample x π).see ρ).Square (F := F) (G := F)
      (m' := fun i => m.pull (π.piece i)) (n' := fun i => n.pull (π.piece i))
      (D.incl U x (ρ F) m n) (fun i =>
        D.incl (Z i) (x.pull (π.piece i)) (ρ F) (m.pull (π.piece i)) (n.pull (π.piece i))) := by
  refine ⟨?_, l.scanRules.incl ci bij ⟨1,one_pos,tendsto_const_nhds⟩ h r⟩
  have c := crowd_stock l.toBasicLaw ci (r.mono fun _ t => t.src)
  have d := crowd_stock l.toBasicLaw ci (r.mono fun _ t => t.tgt)
  exact (Window.id ..).cheap c d tendsto_const_nhds (r.mono fun _ t => l.base.incl t)

private lemma cheap_back
    (r : ∀ᶠ i in W.f,
      (x.pull (π.piece i)).Incl (Z i) (p.pull (π.piece i)) s F
        (m.pull (π.piece i)) (n.pull (π.piece i)) 1)
    (iso : ∀ᶠ i in W.f, IsIso (D.incl (Z i) (x.pull (π.piece i)) F
      (m.pull (π.piece i)) (n.pull (π.piece i)))) :
    Catalog.Cheap W (D.crowd x π F n).A (D.crowd x π F m).A (fun i =>
      (D.fleet (Z i) (x.pull (π.piece i))).tram.back F
        (m.pull (π.piece i)) (n.pull (π.piece i))) := by
  have c := crowd_stock l.toBasicLaw ci (r.mono fun _ t => t.src)
  have d := crowd_stock l.toBasicLaw ci (r.mono fun _ t => t.tgt)
  exact (Window.id ..).cheap_inv c d tendsto_const_nhds one_pos
    (r.mono fun _ t => l.base.incl t) (iso.mono fun _ t => ⟨t,Tram.back_eq t⟩)

private lemma enter_square (bij : Function.Bijective π)
    (win : Window W (D.crowd x π (ρ G) m).A (orth (ρ F)) ((ρ F).route (ρ G)))
    (h : D.Gate U x p s (ρ F) (ρ G) m)
    (r : ∀ᶠ i in W.f,
      D.Gate (Z i) (x.pull (π.piece i)) (p.pull (π.piece i)) s
        (ρ F) (ρ G) (m.pull (π.piece i)) ∧
      IsIso (D.enter (Z i) (x.pull (π.piece i)) (ρ F) (ρ G) (m.pull (π.piece i)))) :
    ((D.sample x π).see ρ).Square (F := F) (G := G)
      (m' := fun i => m.pull (π.piece i)) (n' := fun i => m.pull (π.piece i))
      (D.enter U x (ρ F) (ρ G) m) (fun i =>
        D.enter (Z i) (x.pull (π.piece i)) (ρ F) (ρ G) (m.pull (π.piece i))) ∧
    Catalog.Cheap W (D.crowd x π (ρ G) m).A (D.crowd x π (ρ F) m).A (fun i =>
      (D.fleet (Z i) (x.pull (π.piece i))).tram.exit (ρ F) (ρ G) (m.pull (π.piece i))) := by
  have c := crowd_stock l.toBasicLaw ci (r.mono fun _ t => t.1.src)
  have d := crowd_stock l.toBasicLaw ci (r.mono fun _ t => t.1.tgt)
  have f := r.mono fun _ t => l.base.enter t.1
  exact ⟨⟨win.cheap c d tendsto_const_nhds f, l.scanRules.enter ci bij win h (r.mono fun _ t => t.1)⟩,
    win.cheap_inv c d tendsto_const_nhds one_pos f (r.mono fun _ t => ⟨t.2,dite_eq_left t.2⟩)⟩

end

variable {P : Type*} {P' : L → Type*}
  [Canvas P] [Preorder P] [∀ i, Canvas (P' i)] [∀ i, Preorder (P' i)]

structure Flock (D : Depot K) (x : Years K S) (π : (W.bind Z).Reindex U)
    (β : TempoBand U) (γ : ∀ i, TempoBand (Z i))
    (p : x.Buttons) (s : ℕ → ℕ)
    (a : S.Farm U P) (c : ∀ i, (S.pull (π.piece i)).Farm (Z i) (P' i))
    (w : P → (∀ i, P' i) → Prop) (ρ : Face → Face) : Prop where
  ci : W.CI
  bij : Function.Bijective π
  left : D.Proud x β p s a ρ
  right : ∀ᶠ i in W.f,
    D.Proud (x.pull (π.piece i)) (γ i) (p.pull (π.piece i)) s (c i) ρ
  opens {z z'} : (Theme.assembly π β γ a c w).Match z z' →
    ∀ᶠ i in W.f, ((c i).patch (z' i)).Opens ((a.patch z).pull (π.piece i)) (γ i) (shape (z' i))
  window {d z m d' z' m' i i' j j'} :
    (Theme.assembly π β γ a c w).Lift d z m d' z' m' →
    (Theme.assembly π β γ a c w).Match i i' →
    (Theme.assembly π β γ a c w).Match j j' →
    (a.zone β).Active d z i → (a.zone β).Active d z j → i ≤ j →
    (∀ᶠ k in W.f, ((c k).zone (γ k)).Active (d' k) (z' k) (i' k) ∧
      ((c k).zone (γ k)).Active (d' k) (z' k) (j' k) ∧ i' k ≤ j' k) →
    Window W (D.crowd x π (ρ (shape j)) m).A (orth (ρ (shape i)))
      ((ρ (shape i)).route (ρ (shape j)))

variable {β : TempoBand U} {γ : ∀ i, TempoBand (Z i)}
  {a : S.Farm U P} {c : ∀ i, (S.pull (π.piece i)).Farm (Z i) (P' i)}
  {w : P → (∀ i, P' i) → Prop} {ρ : Face → Face}

namespace Flock
variable (h : D.Flock x π β γ p s a c w ρ)
include h

lemma pull {d z m d' z' m'} (u : (Theme.assembly π β γ a c w).Lift d z m d' z' m') :
    m' = fun i => m.pull (π.piece i) :=
  (funext ((Theme.gather_iff h.bij m' m).mp u.merge)).symm

variable [Theme.GrowLaw]

lemma fit : (Theme.assembly π β γ a c w).Fit := by
  apply Theme.assembly_fit h.bij h.left.valid (h.right.mono fun _ t => t.valid)
  intro z z' u
  filter_upwards [h.right,h.opens u] with i v g
  intro d m t
  exact g (v.under t.toLayout) t.works

variable [Price.InitialAPI] [BookLaw]

lemma valid (l : D.Law) :
    ((D.sample x π).see ρ).Valid (Theme.assembly π β γ a c w) where
  fit := h.fit
  left := h.left.tram l.toBasicLaw
  right := h.right.mono fun _ t => t.tram l.toBasicLaw
  up := cabin_valid W (fun i => (D.fleet (Z i) (x.pull (π.piece i))).see ρ)
  horiz {_ _ m _ _ m' _ _ n _ _ n' j _} u v e i t r rows := by
    have g := h.pull u
    have k := h.pull v
    subst m' n'
    have left := h.left.incl i t r
    have right : ∀ᶠ i in W.f, (x.pull (π.piece i)).Incl (Z i) (p.pull (π.piece i)) s
        (ρ (shape j)) (m.pull (π.piece i)) (n.pull (π.piece i)) 1 := by
      filter_upwards [h.right,rows] with i hv t
      rw [e.shape i]
      exact hv.incl t.1 t.2.1 t.2.2
    refine ⟨incl_square l h.ci h.bij left right, fun _ late => cheap_back l h.ci right ?_⟩
    filter_upwards [h.right,rows,late] with i hv t k
    rw [e.shape i]
    exact (hv.tram l.toBasicLaw).incl_iso t.1 t.2.1 t.2.2 k
  vert {_ _ _ _ _ m' _ _ _ _} u e f t r le rows := by
    have g := h.pull u
    subst m'
    apply enter_square l h.ci h.bij (h.window u e f t r le rows)
      (h.left.gate (h.fit.lift u) t r le)
    filter_upwards [h.right,u.right,rows] with i hv a t
    rw [e.shape i, f.shape i]
    exact ⟨hv.gate a t.1 t.2.1 t.2.2,
      (hv.tram l.toBasicLaw).enter_iso a t.1 t.2.1 t.2.2⟩

end Flock
end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot
