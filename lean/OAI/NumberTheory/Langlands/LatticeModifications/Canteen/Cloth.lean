module

public import OAI.NumberTheory.Langlands.LatticeModifications.Canteen.Pay

/-!
# Two local claims for the recipe
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Canteen
open _root_.CategoryTheory AG Space Wall MeasureTheory Lintel

attribute [local instance_reducible] Roster.duo

variable {R : Roster}

class SplitLaw (S : Shape R) : Prop where
  split
    {I : Type} [Fintype I] {O : Layer S}
    {T} {X : Model O T} {d} (hx : X.farm.Fertile d)
    {b : I → _} {u : Fire X.farm} (hp : Planted X.farm u.stroke b) :
    ∃ w : I → Fire X.farm,
      (∀ i, Planted X.farm (w i).stroke (fun _ : Unit => b i)) ∧
      ∀ a, u.atTouch a = ∑ i, (w i).atTouch a

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]
  [Good (pt R.k)] [ChernAPI R.k]
variable {S : Shape R} {O : Layer S} [NeZero O.level]

structure Fork (O : Layer S) [NeZero O.level] (b : Badge S (baseAlg R.k)) where
  comb : Comb (b.low O.level)
  sound : comb.Sound (b.twigs O.level)
  oriented : comb.Oriented

def Draft {b} (c : Fork O b) {X : Farm O} {f} (W : X.Skiff f)
    (u : Fire X) (x : EPicR X.special.gd) (y : O.space (baseAlg R.k)) (q : ℝ) : Prop :=
  Receipt X W.base W.current u.stroke (List.replicate (S.dim + f.dim) x) y c.comb q

class MatchLaw (S : Shape R) : Prop where
  exists_pair (O : Layer S) (P : Layer S.duo) [NeZero O.level] [NeZero P.level]
    (b b')
    (ho : Orchard (fun _ : Unit => b) P.level)
    (e : ∀ k, side k (Badge.low b' P.level) = b.low P.level) :
    ∃ (c : Fork O b) (c' : Fork P b'),
      ∀ {f : Fan S} {j : f.Jib}, j.Running f.yachtOp →
        ∀ {X : Farm O} {W : X.Skiff f.yachtLoad}, W.Valid →
        ∀ {X' : Farm P} {W' : X'.Skiff (Payload.bare _)}, W'.Valid →
        ∀ {u u' x x' y y' q q'},
          Stitch j W.base W'.base W.view b (bpt (here y)) (bpt (here y')) u u' x x' →
          Draft c W u x y q → Draft c' W' u' x' y' q' → q' = q

omit [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  [ChernAPI R.k] in
lemma dim_duo (S : Shape R) : S.duo.dim = S.dim + S.dim := by
  change ∑ i : Bool × R.I, _ = _
  rw [Fintype.sum_prod_type]
  simp
  rfl

omit [ChernAPI R.k] [NeZero O.level] [Orientation R.k] in
lemma liesOver [ChartedAPI R.k] {X : Farm O} {f} {W : X.Skiff f} (h : W.Valid) :
    LiesOver X W.base (O.fdim (S.dim + f.dim)) :=
  ⟨h.layer, h.fertile.chart,
    h.proper.comp (h.payload.proper.base (prod.isPullback ..).flip),
    h.param, h.cart, h.fertile.spdim⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Canteen
