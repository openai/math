module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Session
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.CarryAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Test
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Unwind

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT.Post

open AG Mint Ordnance Filter Setting Lab

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
  {σ τ : Type} [Finite σ] [Finite τ]
  {X Y : Node R.k}

/-- An individual permit leg (uniform in labels and scripts). -/
structure Pass (A : Ordnance S) (P : Post (A.usingLabels B.D) σ Unit X)
    (Q : Post B τ Unit Y)
    (f : Chord (A.usingLabels B.D) σ B τ)
    (s : ℤ) (p : Y.Roof X) (i : P.cells) (k : Q.cells) where
  map : (P.q i).Map (Q.q k)
  base : map.base = f.width
  good : map.Good
  lit : map.Lit
  square : (P.win i).Square (Q.win k) p map
  hears : P.Hears Q i k f.call (fun x y => y.Reads 1 s some x P.U) map
  books : f.pin → P.Books Q i k (fun x y => y.Reads 1 s some x P.U) map

variable {P : Post (A.usingLabels B.D) σ Unit X} {Q : Post B τ Unit Y}
  {a : (A.usingLabels B.D).ChartBook σ} {b : B.ChartBook τ}
  {f : Chord (A.usingLabels B.D) σ B τ} {s : ℤ} {p : Y.Roof X}
  {i : P.cells} {k : Q.cells}

omit [Finite τ] in
lemma Door.pass (d : Door A P Q f s p) (i : P.cells) :
    ∀ᶠ k in Q.soon, Nonempty (Pass A P Q f s p i k) := by
  filter_upwards [d.permits i] with k
  rintro ⟨m,e,g,l,sq,h,b⟩
  exact ⟨m,e,g,l,sq,h,b⟩

namespace Pass

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  [CarryAPI R.toGround]

variable {j : ℕ} {ξ : X.E} {η : Y.E}
    (l : Pass A P Q f s p i k)
    (v : Q.Valid b) (e : p.pull ξ = η) (r : P.Recipe j ξ i)

include e in
def carry : Q.Recipe j η k where
  healthy := v.healthy k
  script := (l.good.deskHom (v.healthy k)).script r.script
  voucher := by
    rw [← e]
    exact r.voucher.carry l.square l.good r.healthy (v.healthy k)

variable (d : Door A P Q f s p)
    (u : P.Valid a) {x : B.D.CoinProbe}
    (px : P.Tests x) (qx : Q.Tests x) (δ : ℤ)

def atTest :
    (r.offer.test δ x.plaque).val.Leg
      ((l.carry v e r).offer.test (δ+s) x.plaque).val f.call f.width :=
  ⟨l.map,l.base,l.good,l.lit,fun hc => l.hears
    (u.ok px _) (v.ok qx _) (reads_flood δ s d.le x.plaque) hc⟩

lemma reserved : f.Reserved
    (r.offer.test δ x.plaque).book
    ((l.carry v e r).offer.test (δ+s) x.plaque).book
    (l.atTest v e r d u px qx δ).map :=
  ⟨.of_tunnel l.square.choose_spec.1, fun p => l.books p
    (u.ok px _) (v.ok qx _) (reads_flood δ s d.le x.plaque)⟩

lemma script :
    (l.atTest v e r d u px qx δ).hom.script r.script = (l.carry v e r).script := rfl

end Pass
end WT.Post
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
