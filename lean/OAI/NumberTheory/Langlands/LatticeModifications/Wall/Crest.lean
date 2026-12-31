module

public import OAI.NumberTheory.Langlands.LatticeModifications.Join
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Flare

/-!
# Upgrade criteria from bare centers to markers

The selected fee of the marker is obtained by trimming a larger
(bare) fee, and maker formulas are changed accordingly via
`Join`. `Inset` is the required normal equation on the excess piece.
`Folded` is another ingredient in this operation: a bare self-
intersection equation, on the overlap with the complement, obtained
using *bare* formulas, regardless of marker data.
`Crest` is the required equation for fees on the trace side; with
all crests (`Crested`), all trace formulas boil down to one standard
polynomial times a degree.

Also provides song transformations (`cut`, `join`, `scale`) that
use these equations. The conditions are formulated on sufficiently
high rigs, as are songs, making comparison under a price
uniqueness hypothesis easy. In particular these transformations
preserve the script (and its cost) on each such rig.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter MvPolynomial
variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ]

/-- The expected bare self-intersection vanishing on the
meeting of the selected depth divisor with its complement. -/
def Brocade.Folded (m : Brocade S) (A : Ordnance S) (d : Dial S σ)
    (c : m.Seal A.D) (n : ℕ+) (p : Regalia S.Panel)
    (u : S.Panel → σ → ℝ) :=
  ∀ U, A.D.Coin U → ∀ᶠ X : A.Rig in atTop,
    let Q := (A.alcove d).q X
    ∃ v w : Q.E, v + w = (n:ℕ) • Q.desk.top ∧
      m.Prices c n U X (Q.costs.eCost v) ∧
      Q.desk.ZeroOn [v,w] (Q.npoly p u v)

/-- Maker upgrade input. Excess lies under the bare
price and sees the auxiliary normal vanishing at the marked price. -/
def Brocade.Inset (f m : Brocade S) (A : Ordnance S) (d : Dial S σ)
    (c₀ : m.Seal A.D) (c : f.Seal A.D) (n : ℕ+)
    (u : S.Panel → σ → ℝ) (B : Regalia S.Panel) :=
  ∀ U, A.D.Coin U → ∀ᶠ X : A.Rig in atTop,
    let Q := (A.alcove d).q X
    ∃ v w : Q.E,
      m.Prices c₀ n U X (Q.costs.eCost (v+w)) ∧
      f.Prices c n U X (Q.costs.eCost v) ∧
      Q.desk.ZeroOn [w] (Q.npoly B u v)

namespace Shape.Flare

variable (f : S.Flare)

/-- Polynomial inputs to the upgrade criterion. -/
structure Braided (B : Regalia S.Panel) : Prop where
  maker : f.maker.poly = f.base.ermine.poly * B.poly
  graph : B.normal X 0 = f.graph
  scale : f.scale ≠ 0
  degree e : e ≤ f.base.profile.dim → f.graphCoeff e = 0 ∨
    ∃ k, (f.graphCoeff e).IsHomogeneous k ∧ k + f.base.a.dim + ∑ a, e a = f.m

variable (A : Ordnance S) (d : Dial S σ)
    (c : f.Seal A.D) (n : ℕ+)
    (u : S.Panel → σ → ℝ)

/-- Trace upgrade input for one homogeneous polynomial. -/
def Crest (p : MvPolynomial f.base.profile.Leg ℚ)
    (e : f.base.profile.Aux → ℕ) (r : ℚ) :=
  ∀ U, A.D.Coin U → ∀ᶠ X : A.Rig in atTop,
    let Q := (A.alcove d).q X
    ∃ v : Q.E,
      f.Prices c n U X (Q.costs.eCost v) ∧
      Q.desk.ZeroOn [v]
        (f.scale • Q.npoly (f.base.train p e) u 0 - r • Q.npoly f.seer u 0)

/-- Trace upgrade input (all polynomials). `Λ` is the flag integral
functional on the top degree. -/
def Crested (Λ : MvPolynomial f.base.profile.Leg ℚ → ℚ) :=
  ∀ q e, e ≤ f.base.profile.dim → q + ∑ a, e a = f.m →
  ∀ p : MvPolynomial f.base.profile.Leg ℚ, p.IsHomogeneous q →
    f.Crest A d c n u p e (Λ (p * f.graphCoeff (f.base.profile.dim - e)))

end Shape.Flare

/- lower helpers -/

namespace Brocade
open AG Ordnance
variable {m k : Brocade S} {A : Ordnance S} {d : Dial S σ}
    {c : m.Seal A.D} {c' : k.Seal A.D} {n : ℕ+} {p q B : Regalia S.Panel}
    {u : S.Panel → σ → ℝ} {U : Set A.D.Stone}

lemma Trade.ever_depth (tr : m.Trade A c n) (b : A.Body) (dv : d.Valid) (coin : A.D.Coin U) :
    ∀ᶠ X : A.Rig in atTop,
      let Q := (A.alcove d).q X
      ∃ v w : Q.E, v + w = (n:ℕ) • Q.desk.top ∧ m.Prices c n U X (Q.costs.eCost v) := by
  filter_upwards [tr.priced_eventually coin] with X hx
  obtain ⟨e,he⟩ := hx
  let Q := (A.alcove d).q X
  have H : Q.costs.Full := (chamber_active b dv X).healthy.full
  obtain ⟨x,rfl⟩ := H.range_eCost (tr.eff he)
  obtain ⟨y,hy⟩ := H.range_eCost (tr.below he)
  refine ⟨x,y,H.eCost_inj ?_,he⟩
  rw [map_add,map_nsmul,show Q.costs.eCost Q.desk.top = _ from Q.costs.eCost_scalar,hy]
  exact add_sub_cancel (Q.costs.eCost x) _

lemma Trade.depth_eq {X : A.Rig}
    {x y : ((A.alcove d).q X).E}
    (tr : m.Trade A c n) (active : (A.alcove d).shelf.Active X)
    (p : m.Prices c n U X (((A.alcove d).q X).costs.eCost x))
    (q : m.Prices c n U X (((A.alcove d).q X).costs.eCost y)) : x = y :=
  active.healthy.full.eCost_inj (tr.unique p q)

lemma Inset.refl (tr : m.Trade A c n) (b : A.Body) (dv : d.Valid)
    (u : S.Panel → σ → ℝ) (B : Regalia S.Panel) :
    m.Inset m A d c c n u B := by
  intro U coin
  filter_upwards [tr.ever_depth b dv coin] with X hx
  obtain ⟨x,_,_,hx⟩ := hx
  exact ⟨x,0,by simpa,hx,.empty _⟩

lemma Folded.test (h : m.Folded A d c n p u) (tr : m.Trade A c n) (coin : A.D.Coin U) :
    ∀ᶠ X : A.Rig in atTop, (A.alcove d).shelf.Active X →
      let Q := (A.alcove d).q X
      ∀ v w : Q.E, v + w = (n:ℕ) • Q.desk.top →
        m.Prices c n U X (Q.costs.eCost v) → Q.desk.ZeroOn [v,w] (Q.npoly p u v) := by
  filter_upwards [h U coin] with X hx active Q v w sum price
  obtain ⟨x,y,s,pr,z⟩ := hx
  obtain ⟨rfl,rfl⟩ := tr.depth_unique active price pr (sum.trans s.symm)
  exact z

variable {f : A.Verse d}

/-- The inset condition upgrades a maker song from the bare prices. -/
lemma Song.join {g : MvPolynomial S.Panel ℚ}
    (h : m.Song c n u U (p.weave g) True 1 f)
    (tr : m.Trade A c n) (coin : A.D.Coin U)
    (folded : m.Folded A d c n p u)
    (inset : k.Inset m A d c c' n u B)
    (graph : B.normal X 0 = g) (maker : q.poly = p.poly * B.poly) :
    k.Song c' n u U q True 1 f := by
  filter_upwards [h,folded.test tr coin,inset U coin] with X hx hf hi
  obtain ⟨x,y,s,hg,rep,pr,paid⟩ := hx
  obtain ⟨v,w,p₁,p₂,z⟩ := hi
  have e : x = v+w := tr.depth_eq hg.active pr p₁
  subst x
  have hp := hf hg.active _ _ hg.sum p₁
  exact ⟨v,w+y,s,⟨hg.active,hg.eligible,(add_assoc v w y).symm.trans hg.sum⟩,
    Counter.Report.join rep hp z graph maker,p₂,paid.clip ..⟩

/-- Change prices while retaining a one-sided formula for an arbitrary song. -/
lemma Song.cut {r : ℚ} {maker : Prop}
    (h : m.Song c n u U p maker r f)
    (tr : m.Trade A c n) (coin : A.D.Coin U)
    (inset : k.Inset m A d c c' n u B) :
    k.Song c' n u U p False r f := by
  filter_upwards [h,inset U coin] with X hx hi
  obtain ⟨x,y,s,hg,rep,pr,paid⟩ := hx
  obtain ⟨v,w,p₁,p₂,_⟩ := hi
  have e : x = v+w := tr.depth_eq hg.active pr p₁
  subst x
  exact ⟨v,w+y,s,⟨hg.active,hg.eligible,(add_assoc v w y).symm.trans hg.sum⟩,
    ⟨rep.win.restrict (.left ..), False.elim⟩,p₂,paid.clip ..⟩

lemma Song.scale {r s : ℚ}
    (h : m.Song c n u U p False 1 f)
    (tr : m.Trade A c n) (ne : s ≠ 0)
    (crest : ∀ᶠ X : A.Rig in atTop,
      let Q := (A.alcove d).q X
      ∃ v : Q.E, m.Prices c n U X (Q.costs.eCost v) ∧
        Q.desk.ZeroOn [v] (s • Q.npoly p u 0 - r • Q.npoly q u 0)) :
    m.Song c n u U q False (r/s) f := by
  filter_upwards [h,crest] with X hx hi
  obtain ⟨x,y,s,hg,rep,pr,paid⟩ := hx
  obtain ⟨v,pv,z⟩ := hi
  have e : x = v := tr.depth_eq hg.active pr pv
  subst v
  exact ⟨x,y,s,hg,Counter.Report.convert_win rep ne z,pr,paid⟩

lemma folded_of_song (h : ∀ U, A.D.Coin U → ∃ f : A.Verse d, m.Song c n u U p True 1 f) :
    m.Folded A d c n p u := by
  intro U coin
  obtain ⟨_,s⟩ := h U coin
  filter_upwards [s] with X hx
  obtain ⟨x,y,s,hg,rep,pr,_⟩ := hx
  exact ⟨x,y,hg.sum,pr,Counter.Report.overlap rep hg.eligible.sound⟩

end Brocade
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Flare

open MvPolynomial

variable {R : Roster} {S : Shape R}
    {f : S.Flare} {B : Regalia S.Panel}

lemma silent_cape (f : S.Flare) {e} (z : f.graphCoeff e = 0) :
    (f.base.cape (f.graphCoeff e) e).poly = 0 := by
  simp [z, Center.cape, Regalia.weave, Center.tensor]

lemma braided_cape (h : f.Braided B) {e} (he : e ≤ f.base.profile.dim) :
    (f.base.cape (f.graphCoeff e) e).Homog f.m := by
  rcases h.degree e he with z | ⟨k,p,r⟩
  · rw [Regalia.Homog, silent_cape _ z]
    exact isHomogeneous_zero _ _ _
  have T : (f.base.tensor (f.graphCoeff e) e).IsHomogeneous (k + ∑ a, e a) := by
    refine IsHomogeneous.mul ?_ (.prod _ _ _ fun _ _ => isHomogeneous_X_pow ..)
    rw [← one_mul k]
    refine p.aeval _ (fun i => ?_)
    rw [Center.lining]
    split
    · exact (isHomogeneous_X ..).neg
    · exact isHomogeneous_X ..
  rw [← r,add_comm k,add_assoc]
  refine IsHomogeneous.mul f.base.ermine_homog ?_
  rw [← one_mul (k + _)]
  have hom : (rename some : MvPolynomial S.Panel ℚ →ₐ[ℚ] _) = aeval (fun i => X (some i)) := by
    ext; simp
  rw [hom]
  exact T.aeval (fun i => (X (some i) : MvPolynomial _ ℚ)) (fun _ => isHomogeneous_X ..)

lemma weave_poly (f : S.Flare) :
    (f.base.ermine.weave f.graph).poly = ∑ e ∈ Finset.Iic f.base.profile.dim,
      (f.base.cape (f.graphCoeff e) e).poly := by
  simp only [Regalia.weave, graph, map_sum, Finset.mul_sum, Center.cape]

lemma Braided.weave_homog (h : f.Braided B) :
    (f.base.ermine.weave f.graph).Homog f.m := by
  rw [Regalia.Homog, weave_poly]
  exact .sum _ _ _ (fun _ he => braided_cape h (Finset.mem_Iic.mp he))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Flare
