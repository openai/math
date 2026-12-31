module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Ferry
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.FineUndo

/-!
# Common comparison after refinement
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT.Post

open AG Mint Filter Ordnance Setting Lab Plaques
variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ α β : Type} [Finite σ] [Finite τ] {X Y : Node R.k}
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]

variable [R.Valid] {Q : Post B τ Unit Y} {b : B.ChartBook τ}
    {j : ℕ} {η ζ γ : Y.E}

lemma Tunes.duets (A : Ordnance S)
    {ρ : Type} [Finite ρ] {f : Chord (A.usingLabels B.D) σ B τ}
    {g : Chord B ρ B τ} {m}
    (h : Q.Tunes b j η ζ m) (v : Q.Valid b) (port : B.D.Portrait)
    {s u w}
    (p : Q.Imports j η f id s u) (q : Q.Imports j ζ g id 0 w) :
    Duets A b f g m u w := by
  refine ⟨s,inferInstance,port,?_⟩
  filter_upwards [p,q] with _ a d
  exact ⟨a.1,d.1,fun δ => h.duet v.soon (a.2 δ)
    (by simpa only [id_eq, add_zero] using d.2 (δ+s))⟩


lemma Tunes.translate
    (h : Q.Tunes b j η ζ .equal) (v : Q.Valid b) (port : B.D.Portrait)
    {s u w} {g : R.JAll}
    (p : Q.Imports j η (.refl ..) (retreat g) s u)
    (q : Q.Imports j ζ (.refl ..) id 0 w) :
    AfterFine B.D fun V c =>
      let c' := undo B.D g c
      u.CanTest (oldLevel g V) c' ∧ w.CanTest V c ∧
      ∀ δ, Leaf.Same b (u.test δ c') (w.test (δ+s) c) := by
  refine ⟨inferInstance,port,?_⟩
  filter_upwards [p,q] with x a d
  exact ⟨a.1,d.1,fun δ => h.duet (g := .refl B τ) v.soon (a.2 δ)
    (by simpa only [id_eq, add_zero] using d.2 (δ+s))⟩

lemma Mixes.mixed {z}
    (h : Q.Mixes b j η ζ γ z) (vQ : Q.Valid b) (port : B.D.Portrait)
    {u v w}
    (p : Q.Imports j η (.refl ..) id 0 u)
    (q : Q.Imports j ζ (.refl ..) id 0 v)
    (r : Q.Imports j γ (.refl ..) id 0 w) :
    AfterFine B.D fun V c =>
      u.CanTest V c ∧ v.CanTest V c ∧ w.CanTest V c ∧
      ∀ δ, Leaf.Mix b (u.test δ c) (v.test δ c) z (w.test δ c) := by
  refine ⟨inferInstance,port,?_⟩
  filter_upwards [p,q,r] with _ a d e
  exact ⟨a.1,d.1,e.1,fun δ => h.mix vQ.soon (a.2 δ) (d.2 δ) (e.2 δ)⟩

end WT.Post
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
