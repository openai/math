module
public import OAI.NumberTheory.Langlands.LatticeModifications.Direct.Credit
public import OAI.NumberTheory.Langlands.LatticeModifications.Direct.Reach
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Path
import OAI.NumberTheory.Langlands.LatticeModifications.EmissionCanopy

/-! Authenticating a proxy walk with no containment hypothesis on pad palettes. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Direct

open ArithmeticShtukas

open Supply Emission

set_option backward.isDefEq.lazyProjDelta false


open _root_.CategoryTheory Provenance
section
variable {I : Type} {S : Theme I} {U : UFrame I}
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {D : Depot K} {x : Years K S} {p : x.Buttons} {s : ℕ → ℕ}
  {A : S.Patch} {G F : Face} {r : Provenance.Roll S U}
  {i j : S.Pad U}

/-- A Via followed by an inverse Via at equal tempos. -/
def Ribbon (D : Depot K) (x : Years K S) (r : Provenance.Roll S U) (G : Face)
    (i j : S.Pad U) (f : (D.hub x G i).C ⟶ (D.hub x G j).C) :=
  ∃ k : S.Pad U, ∃ a b, j.tempo = k.tempo ∧ Via D x r G i k a ∧ Via D x r G j k b ∧
    IsIso b ∧ f ≫ b = a

private lemma ribbon [Theme.GrowLaw] (l : D.BasicLaw)
    (h : x.Ground (U := U) ⊤ p s A G F)
    (m : ∀ ⦃d : Deck U⦄ ⦃n⦄, d.Under F → A.OK d n → d.Covers G → r d n)
    (hi : A.Fits ⊤ G F i) (hj : A.Fits ⊤ G F j)
    (le : i.tempo ≤ j.tempo) :
    Ribbon D x r G i j (D.walk x A G F i j) := by
  have hk := h.landing h.sub hj.in_time 0
  refine ⟨(A.landing F j.tempo 0).stop F,_,_,rfl,
    via (via_walk l h hi hk hi.pal.2 le) ?_,
    via (via_walk l h hj hk hj.pal.2 le_rfl) ?_,
    (h.tracks l).iso hj hk rfl,
    (h.tracks l).comp hi hj hk le le_rfl⟩
  all_goals exact fun _ _ u => m u.1.toUnder u.2

open scoped Classical

/-- For the inverse Via read the right-hand inclusion forward and left backward.
This reversal in the certificate is legitimate because the tempos are equal. -/
lemma reach_left [EdenLaw] (l : D.BasicLaw) {i j : Card U} {m n}
    (le : j.tempo ≤ i.tempo)
    (a : x.Age U p s {i} G n) (b : x.Age U p s {i, j} G m)
    (u : Theme.Records.Augment U G n G m 1)
    (v : (x.stage U).Includes G n G m) (c : Seal.Mode) :
    IsIso (D.incl U x G n m) ∧
    ((x.stage U).hedge m G).Refuge (((x.stage U).scene G m).gen c) v.graph :=
  have sub : ({i} : Deck U) ⊆ {i,j} := by simp
  have last : ∃ k ∈ ({i} : Deck U), ∀ r ∈ ({i,j} : Deck U), r.tempo ≤ k.tempo :=
    ⟨i, by simp, by simpa using le⟩
  ⟨l.base.incl_iso ⟨a.grown,b.grown,u⟩ a b sub last,
    a.refuge b sub last v c⟩


end

open Solo ArithmeticIntersections Arith Filter
section
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S} [W.Installed] [Desk W]
  [Theme.GrowLaw] [BareLaw]
  {I : Type} {U : UFrame I} {P : Pulp W} {G : Face}

theorem patchWalk (v : P.Viable) (ne : G.Nonempty)
    {i j : (P.seat.script.theme I).Pad U}
    (hi : (P.patch I).Fits ⊤ G P.face i)
    (hj : (P.patch I).Fits ⊤ G P.face j)
    (le : i.tempo ≤ j.tempo) (m : Seal.Mode) :
    Ribbon (bareDepot _ m) (P.seat.years I)
      (P.RankDeck G) G i j
      ((bareDepot _ m).walk (P.seat.years I) (P.patch I) G P.face i j) :=
  ribbon (BareLaw.valid _ m).toBasicLaw
    ⟨(v.duty.dawn U).sunrise ⊤,ne,hi.pal.1.trans hi.pal.2⟩
    (fun _ _ u ok cover => ⟨⟨ne,u,cover⟩,ok⟩)
    hi hj le

theorem targetWalk (v : P.Viable) (ne : G.Nonempty)
    {w : I → ℝ} (wide : ∀ᶠ i in U.f, 1 ≤ w i)
    {i j : (P.script.theme I).Pad U}
    (hi : (P.target I).Fits ⊤ G P.face i)
    (hj : (P.target I).Fits ⊤ G P.face j)
    (le : i.tempo ≤ j.tempo) (m : Seal.Mode) :
    Ribbon (bareDepot _ m) ((P.film P.pol).years w)
      (screen P U G w) G i j
      ((bareDepot _ m).walk ((P.film P.pol).years w) (P.target I) G P.face i j) :=
  ribbon (BareLaw.valid _ m).toBasicLaw
    ⟨(v.duty.toFits.dawn v.duty.warm wide).sunrise ⊤,ne,hi.pal.1.trans hi.pal.2⟩
    (fun _ _ u ok cover => ⟨⟨ne,u,cover⟩,ok,wide⟩)
    hi hj le


end

end OAI.NumberTheory.Langlands.LatticeModifications.Direct
