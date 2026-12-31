module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal.Gem
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Recipe
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.HomePost

/-!
# Shadow recipes under precision zoom

The map of models, and hence of vertical fees, is as specified by a Gem.
The counter map `token` therefore uses actual pull of vertical fees.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal

open AG Ordnance Lab WT Lamp Mint

variable {R : Roster} {S : Shape R}

variable {A B : Ordnance S} {σ τ : Type}

/-- Call used for the earlier chamber, same pilot and labels,
raising the parameter to the e-th power. -/
def earlier (A : Ordnance S) (e : ℕ+) (y : B.Call) :
    (A.usingLabels B.D).Call :=
  ⟨y.F,y.t ^ e.val,y.p,y.d⟩

def chord (A B : Ordnance S) (e : ℕ+) (f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)) :
    Chord (A.usingLabels B.D) σ B τ :=
  ⟨fun x y => x = earlier A e y, f, False⟩

lemma Zoom.labels {e} (z : Zoom A B e) : Zoom (A.usingLabels B.D) B e :=
  ⟨z.depth,z.floor,z.fit,z.precision⟩

lemma Zoom.rise [Faceted S] {e} {r : Reed S}
    (z : Zoom A B e) (X : (A.usingLabels B.D).Cell r.layer) :
    ∃ Y : B.Cell r.layer, Nonempty (Gem e X Y) :=
  Faceted.rise z.labels X

section

variable [Finite σ] [Finite τ] [ReelBase R]


variable {e : ℕ+} {d : Dial S σ} {w : Dial S τ}
  {f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)}
  {a : ℕ} {q : Eon} {h : q.Valid S a} {i : R.I}
  {α : Type} [Finite α]
variable {X : (A.usingLabels B.D).Cell (h.layer i α)}
  {Y : B.Cell (h.layer i α)}

local notation "P" => homePost (A.usingLabels B.D) d h i α
local notation "Q" => homePost B w h i α

variable (d w f) in
def token (g : Gem e X Y) : ((P).q X).Map ((Q).q Y) := ⟨f,g.fee⟩

variable (d w f) in
structure Covers (g : Gem e X Y) : Prop where
  good : (token d w f g).Good
  lit : (token d w f g).Lit
  square : ((P).win X).Square ((Q).win Y) (.refl _) (token d w f g)
  hears (v : B.D.Dye α) {y : B.Call} : (earlier A e y).Available → y.Available →
    ∀ D, (Q).read Y v y (g.fee D) = (P).read X v (earlier A e y) D

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  {j : ℕ} {ξ : (h.node i α).E}

variable (f) in
structure Shadow (g : Gem e X Y) (r : (P).Recipe j ξ X) (s : (Q).Recipe j ξ Y) :
    Prop extends Covers d w f g where
  script : (good.deskHom s.healthy).script r.script = s.script

end

class Full (S : Shape R) [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k] [ReelBase R] :
    Prop extends Faceted S where
  shadow {A B : Ordnance S} {e : ℕ+}
    {σ τ : Type} [Finite σ] [Finite τ] {d : Dial S σ} {w : Dial S τ} {f}
    {a q} {h : Eon.Valid q S a} {i : R.I} {α : Type} [Finite α]
    {X : (A.usingLabels B.D).Cell (h.layer i α)} {Y : B.Cell (h.layer i α)}
    {j : ℕ} {ξ : (h.node i α).E} :
    B.Body → w.Valid → d.Includes w f → ∀ (g : Gem e X Y)
      (r : (homePost (A.usingLabels B.D) d h i α).Recipe j ξ X),
      ∃ s : (homePost B w h i α).Recipe j ξ Y, Shadow f g r s
  bare_fee {A B : Ordnance S} {O : Layer S} {X : A.Cell O} {Y : B.Cell O}
    {e} (g : Gem e X Y) (d) :
    VDivR.bare (g.fee d) = VDivR.barePull g.away d

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal
