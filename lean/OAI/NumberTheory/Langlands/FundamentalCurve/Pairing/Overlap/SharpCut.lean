module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap.SharpPut

/-! # Cutting a commuting pair -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
open Filter Topology
open scoped Ac
open Shadow Wires
variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
variable {P : Pool W.Live} {d : Model k P} {F : W.Frame d} {s : Scores A d.R}

variable {R : Type} [CommRing R] [Algebra k R]
variable {ρ σ τ : R →ₐ[k] d.R}
variable {w : P.Word} {u v : Rˣ}

/-- Iso on one word carrying a unit. -/
structure Lift (F : W.Frame d) (w : P.Word) (ρ : R →ₐ[k] d.R) (u : Rˣ) where
  f : IsoA w.obj w.obj
  rat : W.score.rat f.hom
  put : F.put w f.hom = ρ u

/-- Iso from carrying also the inverse. -/
def Lift.make (h : F.Good s)
    (g gi : Mor w.obj w.obj) (r : W.score.rat g)
    (hg : F.put w g = ρ u) (hi : F.put w gi = ρ (u⁻¹ : Rˣ)) : Lift F w ρ u :=
  ⟨⟨g,gi, by
      apply h.inj; rw [h.seq, h.aid, hg, hi, ← map_mul]; simp, by
      apply h.inj; rw [h.seq, h.aid, hg, hi, ← map_mul]; simp⟩,
    r,hg⟩

def Lift.pair (h : F.Good s) (x : Lift F w ρ u) (y : Lift F w ρ v) : Dyad w.obj where
  x := x.f
  y := y.f
  rx := x.rat
  ry := y.rat
  comm := by
    apply h.inj
    rw [h.seq, h.seq, x.put, y.put, ← map_mul, ← map_mul, mul_comm]

lemma Lift.sharp [W.Laws] (h : F.Good s) (x : Lift F w ρ u) (y : Lift F w ρ v) :
    Frame.Sharp s (Units.map ρ u) (Units.map ρ v) ↔ (Lift.pair h x y).Sharp :=
  (Lift.pair h x y).sharp_put h x.put y.put

/-- Three compatible lifts. -/
structure TripleLift (F : W.Frame d) (B : Frame.Block P) (ρ σ τ : R →ₐ[k] d.R) (u : Rˣ) where
  p : Lift F B.u ρ u
  k₁ : Lift F B.v σ u
  q : Lift F B.w τ u
  sub : k₁.f.hom ≫ₐ B.ker.i = B.ker.i ≫ₐ p.f.hom
  quot : p.f.hom ≫ₐ B.quot.p = B.quot.p ≫ₐ q.f.hom

/-- Corners used here have rational section and projection. -/
abbrev Valid (B : Frame.Block P) :=
  B.fork.Valid (fun _ _ => W.score.Strict)

variable [W.Laws]

lemma TripleLift.split (h : F.Good s) (hw : Hereditary W)
    {B : Frame.Block P} (hb : Valid B)
    (x : TripleLift F B ρ σ τ u) (y : TripleLift F B ρ σ τ v)
    (hs : Frame.Sharp s (Units.map ρ u) (Units.map ρ v)) :
    Frame.Sharp s (Units.map σ u) (Units.map σ v) ∧
    Frame.Sharp s (Units.map τ u) (Units.map τ v) := by
  rw [Lift.sharp h x.p y.p] at hs
  rw [Lift.sharp h x.k₁ y.k₁, Lift.sharp h x.q y.q]
  exact ⟨hw (Lift.pair h x.p y.p) _ B.ker hb.ker.i.rat hb.ker.p.rat (.inl ⟨x.sub,y.sub⟩) hs,
         hw (Lift.pair h x.p y.p) _ B.quot hb.quot.i.rat hb.quot.p.rat (.inr ⟨x.quot,y.quot⟩) hs⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
