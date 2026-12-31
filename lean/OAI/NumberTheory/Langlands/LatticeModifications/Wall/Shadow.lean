module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Recall
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.HomeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.CarryAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Recast
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Recipe
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Air
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Climate
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Test
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Retag

/-!
Shadow of a finer chamber recipe at any coarser precision.
Transport earlier scripts to sharper chambers (fixed parameter, floor, depth),
preserving calls. Used at all-ones precision for Afterglow.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Mint Ordnance WT

variable {R : Roster} {S : Shape R}
  {A B : Ordnance S}

namespace Ordnance

open Polynomial

/-- A sharpens B. -/
structure Sharpens (A B : Ordnance S) : Prop where
  floor : A.floor = B.floor
  depth : A.depth = B.depth
  tag (i) : Precision.power X (B.N i) ∣ A.T.q i - B.T.q i
  multiple (i) : Precision.power (X : R.k[X]) (B.N i) ∣ Precision.power X (A.N i)

lemma Sharpens.allOne (floor : A.floor = B.floor) (depth : A.depth = B.depth)
    (h : B.N = (fun _ => some 1)) : A.Sharpens B := by
  refine ⟨floor,depth,fun i => ?_,fun i => ?_⟩
  · rw [h]
    change X^(1:ℕ) ∣ _
    rw [pow_one, X_dvd_iff, coeff_zero_eq_eval_zero, eval_sub, A.T.vanishes,
      B.T.vanishes, sub_self]
  · rw [h]
    change X^(1:ℕ) ∣ _
    cases A.N i with
    | none => exact dvd_zero _
    | some n => exact pow_dvd_pow X n.pos

lemma Sharpens.recast [Crewed.RecastAPI S] (tight : A.Sharpens B)
    {O} (X : (B.usingLabels A.D).Cell O) :
    ∃ Y : A.Cell O, Nonempty (X.M.Recast Y.M) := by
  obtain ⟨M,nice,loose,f⟩ := X.nice.retag X.loose A.T A.N tight.tag tight.multiple
  exact ⟨⟨M,nice,loose,tight.floor.trans_le X.high⟩,f⟩

end Ordnance

namespace Lamp

variable [ReelBase R]
  {σ : Type} [Finite σ] {d : Dial S σ}
  {a : ℕ} {q : Eon} {h : q.Valid S a} {i : R.I}

section

variable {α : Type} [Finite α]

local notation "P" => homePost (B.usingLabels A.D) d h i α
local notation "Q" => homePost A d h i α

variable {X : (B.usingLabels A.D).Cell (h.layer i α)} {Y : A.Cell (h.layer i α)}

variable (d) in
def shadowMap (f : X.M.Recast Y.M) :
    ((P).q X).Map ((Q).q Y) := ⟨.id, f.fee⟩

variable (d) in
structure Umbra (f : X.M.Recast Y.M) : Prop where
  good : (shadowMap d f).Good
  lit : (shadowMap d f).Lit
  square : ((P).win X).Square ((Q).win Y) (.refl _) (shadowMap d f)
  hears : (P).Hears Q X Y (A.called B) Eq (shadowMap d f)

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  {j : ℕ} {ξ : (h.node i α).E}

structure Shadow (f : X.M.Recast Y.M) (r : (P).Recipe j ξ X) (s : (Q).Recipe j ξ Y) :
    Prop extends Umbra d f where
  script : (good.deskHom s.healthy).script r.script = s.script

variable {f : X.M.Recast Y.M}

lemma Shadow.bind {r : (P).Recipe j ξ X} {s : (Q).Recipe j ξ Y}
    (g : Shadow f r s) (x : A.D.Dye α) (ok : (Q).Ok x) :
    Bind (A.recall B .id) (r.leaf x) (s.leaf x) :=
  ⟨⟨_, rfl, g.good, g.lit, fun hc hd e => g.hears ok ok rfl hc hd e⟩,
    ⟨.of_tunnel g.square.choose_spec.1, fun z => z.elim⟩, g.script⟩

lemma Umbra.shadow [CarryAPI R.toGround] (g : Umbra d f)
    (sane : ((Q).q Y).Healthy) (r : (P).Recipe j ξ X) :
    ∃ s, Shadow f r s := by
  have v := r.voucher.carry g.square g.good r.healthy sane
  rw [Node.Roof.pull_refl] at v
  exact ⟨⟨sane,_,v⟩,g,rfl⟩

end

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]

section

local notation "O" => h.layer i Unit
local notation "P" => homePost (B.usingLabels A.D) d h i Unit
local notation "Q" => homePost A d h i Unit

lemma Shadow.offersBack {j : ℕ} {ξ : (h.node i Unit).E}
    {X : (B.usingLabels A.D).Cell O} {Y : A.Cell O} {f : X.M.Recast Y.M}
    {r : (P).Recipe j ξ X} {s : (Q).Recipe j ξ Y}
    (g : Shadow f r s) (v : (Q).Valid (A.alcove d)) : OffersBack r.offer s.offer := by
  intro V c test
  let w : A.D.CoinProbe := ⟨V,c⟩
  exact ⟨test, fun δ => g.bind ((Q).dye δ w) (v.ok (x := w) test δ)⟩

end

variable [Subsingleton R.I] [HomeAPI R] [CarryAPI R.toGround]

lemma cast_shadow (tight : A.Sharpens B)
    (bA : A.Body) (bB : (B.usingLabels A.D).Body)
    (vd : d.Valid) (le : B.floor ≤ q.l)
    {α : Type} [Finite α]
    {X : (B.usingLabels A.D).Cell (h.layer i α)} {Y : A.Cell (h.layer i α)}
    (f : X.M.Recast Y.M)
    {j : ℕ} {ξ : (h.node i α).E}
    (r : (homePost (B.usingLabels A.D) d h i α).Recipe j ξ X) :
    ∃ s, Shadow f r s := by
  have g : Umbra d f := by
    obtain ⟨m,base,fee,good,lit,square,hears⟩ := retag_fee A B bA bB d h i α X Y f
    have eq : m = shadowMap d f := by
      cases m; cases base; cases fee; rfl
    subst m
    exact ⟨good,lit,square,hears⟩
  exact g.shadow ((HomeAPI.post bA vd h (tight.floor.trans_le le) i α).healthy Y) r

lemma recall_offer [Crewed.RecastAPI S] (tight : A.Sharpens B)
    (bA : A.Body) (bB : (B.usingLabels A.D).Body)
    (vd : d.Valid) (le : B.floor ≤ q.l)
    {j : ℕ} {ξ : (h.node i Unit).E} {X}
    (r : (homePost (B.usingLabels A.D) d h i Unit).Recipe j ξ X) :
    ∃ Y, ∃ s : (homePost A d h i Unit).Recipe j ξ Y, OffersBack r.offer s.offer := by
  obtain ⟨Y,⟨f⟩⟩ := tight.recast X
  obtain ⟨s,g⟩ := cast_shadow tight bA bB vd le f r
  exact ⟨Y,s,g.offersBack (HomeAPI.post bA vd h (tight.floor.trans_le le) i Unit)⟩

end Lamp

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

/-!
Identification of the vertical-fee map. After dropping equivariance this
is just pullback along the underlying isomorphism.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Crewed

namespace Model.Recast

variable {R : Roster} {S : Shape R} {O : Layer S} {T U : Trait S}
  {X : Model O T} {Y : Model O U} (f : X.Recast Y)

lemma away : Y.farm.param.Away X.farm.param (f.iso.hom) := by
  intro A y hy
  erw [f.param]
  exact hy

lemma bare_fee [AirAPI S] [ClimateAPI S] (h : Y.Nice) (d : VDivR X.farm.param) :
    VDivR.bare (f.fee d) = VDivR.barePull f.away d := by
  obtain ⟨w, hw⟩ := h.climate.bareR.2 (VDivR.barePull f.away d)
  rw [← hw]
  refine congrArg _ ?_
  obtain ⟨rows⟩ := h.climate.rows
  apply rows.ext h.climate.good
  intro j
  let a := rows.row j
  change VDivR.eval a.A a.x a.hx (f.fee d) = VDivR.eval a.A a.x a.hx w
  have hx := f.away.ne a.A a.hx
  refine (f.eval a.A a.x a.hx hx d).trans ?_
  have hy : Y.farm.param.bare.val a.x ≠ 0 := a.hx
  calc
    _ = VDivR.eval a.A a.x hy (VDivR.barePull f.away d) :=
      (VDivR.eval_pull ..).symm
    _ = VDivR.eval a.A a.x hy (VDivR.bare w) := by rw [hw]
    _ = _ := VDivR.eval_pull ..

end Model.Recast

namespace Lamp

open Mint Ordnance WT

variable (R : Roster)
  [ReelBase R] [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]

/-- Transport of arbitrary shallow chamber recipes through
sharpening of the polynomial tags or precision. Does not assert
comparison of arbitrary chambers at differing flavors of exterior geometry.
Parameter (at usage) and floor held fixed. -/
structure HasShadows : Prop where
  recast {S : Shape R} {A B : Ordnance S} (tight : A.Sharpens B)
    {O} (X : (B.usingLabels A.D).Cell O) :
    ∃ Y : A.Cell O, Nonempty (X.M.Recast Y.M)
  transport {S : Shape R} {A B : Ordnance S} (tight : A.Sharpens B)
    (bA : A.Body) (bB : (B.usingLabels A.D).Body)
    {σ : Type} [Finite σ] {d : Dial S σ} (vd : d.Valid)
    {a : ℕ} {q : Eon} {h : q.Valid S a} {i : R.I}
    (le : B.floor ≤ q.l)
    {α : Type} [Finite α]
    {X : (B.usingLabels A.D).Cell (h.layer i α)} {Y : A.Cell (h.layer i α)}
    (f : X.M.Recast Y.M)
    {j : ℕ} {ξ : (h.node i α).E}
    (r : (homePost (B.usingLabels A.D) d h i α).Recipe j ξ X) :
    ∃ s, Shadow f r s
  bare {S : Shape R} {O : Layer S} {T U : Trait S}
    {X : Model O T} {Y : Model O U} (h : Y.Nice) (f : X.Recast Y) (d) :
    VDivR.bare (f.fee d) = VDivR.barePull f.away d

lemma hasShadows [Subsingleton R.I] [HomeAPI R] [CarryAPI R.toGround]
    [∀ S : Shape R, RecastAPI S] [∀ S : Shape R, ClimateAPI S]
    [∀ S : Shape R, AirAPI S] : HasShadows R where
  recast tight := tight.recast
  transport tight bA bB _ _ _ vd _ _ _ _ le _ _ _ _ f _ _ r :=
    cast_shadow tight bA bB vd le f r
  bare h f := f.bare_fee h

end Lamp
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
