module

public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Data

/-!
# Weak curve: laws

Interface includes the pole, rebate and specialization calculus. It
is slightly convenient to state the rebate in its graded-map form
(as also in OAI.NumberTheory.RankCircuits.Square.WC).
-/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness.WC
open Stage Stage.Obj Tower

variable {V : Type} {wt : V → ℝ}

namespace Bundle
variable {W : WC wt}

namespace Spec

variable {A B : W.Bundle} {f : A.obj ⟶ₒ B.obj} {v} {g : A.loc v ⟶ₜ B.loc v}

def bar (h : A.Spec B f v g) (d) : A.bar v d ⟶ₒ B.bar v d :=
  g.win h.sends (h.sends.down d)

/-- Defect of grading along a map, at a place where it specializes. -/
def defect (h : A.Spec B f v g) (X : A.obj.Cut) (Y : B.obj.Cut) (d : ℝ) : ℝ :=
  len (B.trace v d (f.map X ⊔ Y)) -
  len ((h.bar d).map (A.trace v d X) ⊔ B.trace v d Y)

end Spec

/-- Fee and the given specializations. Used below for bundle transport. -/
structure BasisChange (A B : W.Bundle) (e : A.face.Iso B.face) : Prop where
  integral : A.Integral B e.cold.hom
  inv : B.Integral A e.cold.symm.hom
  spec (v) : A.Spec B e.cold.hom v (e.hot v).hom

end Bundle

open Bundle

class Sound (W : WC wt) : Prop where
  rank_red (A : W.Bundle) (v) (X) : (A.red v X).rank = len X
  red_top (A : W.Bundle) (v) : A.red v ⊤ = ⊤
  red_bot (A : W.Bundle) (v) : A.red v ⊥ = ⊥

  deg_bot (A : W.Bundle) : A.deg ⊥ = 0
  good_top (A : W.Bundle) : A.Good ⊤
  deg_bdd (A : W.Bundle) : ∃ r : ℝ, ∀ X, A.deg X ≤ ↑r
  usc (A : W.Bundle) (r : ℝ) : IsClosed {X | ↑r ≤ A.deg X}

  deg_sub (A : W.Bundle) (U h) (X : U.sub.Cut) :
    (A.sub U h).deg X = A.deg (U.incl.map X)
  deg_quot (A : W.Bundle) (U h) (X : U.quot.Cut) :
    (A.quot U h).deg X = A.deg (U.proj.comap X) + ↑(-A.price U)

  deg_prod (A B : W.Bundle) (X Y) :
    (A.prod B).deg (X.prod Y) = A.deg X + B.deg Y
  red_prod (A B : W.Bundle) (v) (X Y) :
    (A.prod B).red v (X.prod Y) = (A.red v X).prod (B.red v Y)

  rebate {A B : W.Bundle} {f k} (h : A.Fee B f k) (X Y) (s : Finset V) (z : V → ℝ)
    (hz : ∀ v ∈ s, ∃ g d, ∃ q : A.Spec B f v g, z v ≤ q.defect X Y d) :
      A.deg X + B.deg Y + ↑(∑ v ∈ s, wt v * z v) ≤
        A.deg (X ⊓ f.comap Y) + B.deg (f.map X ⊔ Y) + ↑k

  specialize {A B : W.Bundle} {f} (h : A.Integral B f) (v) :
    A.Spec B f v (A.hot B f v)
  carries {A B : W.Bundle} {f v g} (h : A.Sync B f v g)
    {X Y} (hl : f.map X ≤ Y) : g.Carries (A.red v X) (B.red v Y)

  compFee {A B C : W.Bundle} {f f' k k'}
    (h : B.Fee C f k) (h' : A.Fee B f' k') :
    A.Fee C (f.comp f') (k+k')
  addFee {A B : W.Bundle} {f f' k k'}
    (h : A.Fee B f k) (h' : A.Fee B f' k') :
    A.Fee B (f+f') (k+k')
  negFee {A B : W.Bundle} {f k} (h : A.Fee B f k) : A.Fee B (-f) k

  compSync {A B C : W.Bundle} {f f' v g g'}
    (h : B.Sync C f v g) (h' : A.Sync B f' v g') :
    A.Sync C (f.comp f') v (g.comp g')
  addSync {A B : W.Bundle} {f f' v g g'}
    (h : A.Sync B f v g) (h' : A.Sync B f' v g') :
    A.Sync B (f+f') v (g+g')
  negSync {A B : W.Bundle} {f v g} (h : A.Sync B f v g) :
    A.Sync B (-f) v (-g)

  transport_ex (A : W.Bundle) {G} (e : A.face.Iso G) :
    ∃ c : W.Coat G, A.BasisChange c.bundle e

  integral_id (A : W.Bundle) :
    A.Integral A A.obj.id
  spec_id (A : W.Bundle) (v) :
    A.Spec A A.obj.id v (A.loc v).id

  integral_zero (A B : W.Bundle) :
    A.Integral B 0
  spec_zero (A B : W.Bundle) (v) :
    A.Spec B 0 v 0

  integral_fst (A B : W.Bundle) :
    (A.prod B).Integral A (A.obj.fst B.obj)
  spec_fst (A B : W.Bundle) (v) :
    (A.prod B).Spec A (A.obj.fst B.obj) v ((A.loc v).fst (B.loc v))

  integral_snd (A B : W.Bundle) :
    (A.prod B).Integral B (A.obj.snd B.obj)
  spec_snd (A B : W.Bundle) (v) :
    (A.prod B).Spec B (A.obj.snd B.obj) v ((A.loc v).snd (B.loc v))

  integral_inl (A B : W.Bundle) :
    A.Integral (A.prod B) (A.obj.inl B.obj)
  spec_inl (A B : W.Bundle) (v) :
    A.Spec (A.prod B) (A.obj.inl B.obj) v ((A.loc v).inl (B.loc v))

  integral_inr (A B : W.Bundle) :
    B.Integral (A.prod B) (A.obj.inr B.obj)
  spec_inr (A B : W.Bundle) (v) :
    B.Spec (A.prod B) (A.obj.inr B.obj) v ((A.loc v).inr (B.loc v))

  integral_incl (A : W.Bundle) (U h) :
    (A.sub U h).Integral A U.incl
  spec_incl (A : W.Bundle) (U h) (v) :
    (A.sub U h).Spec A U.incl v (A.red v U).incl

  integral_proj (A : W.Bundle) (U h) :
    A.Integral (A.quot U h) U.proj
  spec_proj (A : W.Bundle) (U h) (v) :
    A.Spec (A.quot U h) U.proj v (A.red v U).proj

  integral_eval {ι : Type} [Finite ι] (A : ι → W.Bundle) (i : ι) :
    (Bundle.pi A).Integral (A i) (Obj.eval (fun i => (A i).obj) i)
  spec_eval {ι : Type} [Finite ι] (A : ι → W.Bundle) (i : ι) (v) :
    (Bundle.pi A).Spec (A i) (Obj.eval (fun i => (A i).obj) i) v (Tower.eval (fun i => (A i).loc v) i)

  integral_single {ι : Type} [Finite ι] [DecidableEq ι] (A : ι → W.Bundle) (i : ι) :
    (A i).Integral (Bundle.pi A) (Obj.single (fun i => (A i).obj) i)
  spec_single {ι : Type} [Finite ι] [DecidableEq ι] (A : ι → W.Bundle) (i : ι) (v) :
    (A i).Spec (Bundle.pi A) (Obj.single (fun i => (A i).obj) i) v (Tower.single (fun i => (A i).loc v) i)

namespace Bundle
export Sound
  (rank_red red_top red_bot deg_bot good_top deg_bdd usc
   deg_sub deg_quot deg_prod red_prod
   integral_id spec_id integral_zero spec_zero integral_fst spec_fst
   integral_snd spec_snd integral_inl spec_inl integral_inr spec_inr
   integral_incl spec_incl integral_proj spec_proj
   integral_eval spec_eval integral_single spec_single)

namespace Fee
export Sound (rebate specialize)
alias comp := Sound.compFee
alias add := Sound.addFee
alias neg := Sound.negFee
end Fee

namespace Integral
export Sound (specialize)
end Integral

namespace Sync
export Sound (carries)
alias comp := Sound.compSync
alias add := Sound.addSync
alias neg := Sound.negSync
end Sync

end Bundle

attribute [simp] Sound.deg_bot Sound.red_bot Sound.red_top Sound.rank_red

end OAI.NumberTheory.ShaFiniteness.WC
