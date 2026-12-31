module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Session
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Through
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Ships.Dock
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Festival

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT.Post

open AG Mint Ordnance Filter Setting Lab

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
  {σ τ : Type} [Finite σ] [Finite τ]
  {X Y : Node R.k}
variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  [CarryAPI R.toGround]

variable {P : Post (A.usingLabels B.D) σ Unit X} {Q : Post B τ Unit Y}
  {a : (A.usingLabels B.D).ChartBook σ} {b : B.ChartBook τ}
  {f : Chord (A.usingLabels B.D) σ B τ} {s : ℤ} {p : Y.Roof X}
  {j : ℕ}

lemma Door.ferries (d : Door A P Q f s p) (l : P.Valid a) (r : Q.Valid b)
    (ξ : X.E) :
    P.Ferries Q j ξ (p.pull ξ) f id s :=
  (d.permits.ships r rfl).regular A l r d.le

variable {ξ η ζ : Y.E}

lemma Hall.imports (h : Q.Hall b) {x} (u : Q.Recipe j ξ x) :
    Q.Imports j ξ (.refl ..) id 0 u.offer := by
  have k := (h.enters.ferries h.valid h.valid ξ).imports u
  rwa [Node.Roof.pull_refl] at k

lemma Hall.duets [R.Valid] (h : Q.Hall b) (port : B.D.Portrait)
    {m} (t : Q.Tunes b j ξ η m)
    {x y} (u : Q.Recipe j ξ x) (v : Q.Recipe j η y) :
    Duets B b (.refl ..) (.refl ..) m u.offer v.offer :=
  t.duets B h.valid port (h.imports u) (h.imports v)


lemma Hall.mixed [R.Valid] (h : Q.Hall b) (port : B.D.Portrait)
    (q : ℚ) (e : EO.part j ξ = EO.part j η + q • EO.part j ζ)
    {x y z} (u : Q.Recipe j ξ x) (v : Q.Recipe j η y) (w : Q.Recipe j ζ z) :
    AfterFine B.D fun V c =>
      u.offer.CanTest V c ∧ v.offer.CanTest V c ∧ w.offer.CanTest V c ∧
      ∀ δ, Leaf.Mix b (u.offer.test δ c) (v.offer.test δ c) q (w.offer.test δ c) :=
  (h.mixes q e).mixed h.valid port (h.imports u) (h.imports v) (h.imports w)

end WT.Post
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
