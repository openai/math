module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Rive.Motif
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Rive.Furnish
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Brittle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.FacesPull

/-!
# A total-space ink pricing the discrepancy

Choose a coefficient on the reduced exceptional of the total model,
using EO equivalence with a calibrated exceptional limb. Represent by
a WK ink. Cutting with the divisor (thinned), we match the
difference after specialization, by Cartier cut charge.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Rive

open _root_.CategoryTheory AG Space locus

variable {k : Type} [Field k] {X Y Z : Node k}
variable [ChowBM k] [Biv (Space k)]
  [BMLaws (Space k)] [CycleAPI k] [ChowModelAPI k] [EAPI k]
variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
include p

private lemma red_inj (Z : Node k) :
    Function.Injective (visit (X := Z) ⊤).pull := by
  let w := visit (X := Z) ⊤
  have c : PerfectEquiv p w.f := by
    intro A _
    have := isReduced_of_pfrob_bij p A
    exact ⟨fun _ _ h => Subtype.ext h,
      fun y => ⟨⟨_, (mem_red_iff _).mpr (fun _ => trivial)⟩,rfl⟩⟩
  have e : w.Strict := rfl
  rw [e.pull_eq]
  exact (EO.pull_ff w.map (Z.gd.ff_restrict _) (EO.Dense.of_perfect c) Z.support _).1

abbrev atRange {u : Map Y X} {s} (h : Set.range (ptMap u.f) = s) :=
  there (u := u) (s := s) (fun y => h.subset (Set.mem_range_self y))

lemma bij_range {u : Map Y X} (g : u.Strict) (c : ClosedImm u.f) (f : u.map.FF)
    {s} (h : Set.range (ptMap u.f) = s) :
    Function.Bijective (atRange h).pull := by
  have i : (atRange h).Strict := via_strict g _ _
  rw [i.pull_eq]
  exact EO.pull_ff (atRange h).map (.of_trans (U := (onto s).map) f (X.gd.ff_restrict _))
    (EO.Dense.of_perfect (c.perfect_locus p h)) (support _) _

variable [ChowCharge k] [ChargeAPI k] [WK.StackAPI k]
variable {n : ℕ} {s : Set X.space.Pt}

/-- Ink reading a coefficient at every pullback. -/
def Flavor (l : Ink X) (η : (X.onSet s).E) :=
  ∀ ⦃Y : Node k⦄ (u : Map Y (X.onSet s)) (b),
    EO.charge (l.val (u.trans (onto s)) b) = u.pull η


lemma Flavor.of_plot {l : Ink X} (z : X.gd.Pixel) (h : z.set ⊆ l.lining.supp)
    {η : (X.onSet z.set).E}
    (r : EO.charge (l.read (t := z) h) = (there (u := visit z) z.mem).pull η) :
    Flavor l η := by
  intro Y u b
  apply red_inj p Y
  let w := visit (X := Y) ⊤
  let g := w.trans (u.trans (onto _))
  let v : Map (lot _) (lot z) := via g (z.lift (f := g.f) (GD.Pixel.reduced _)
    (fun y => by
      simp only [g, Map.trans,ptMap_comp]
      exact mem _)) rfl
  have k := congrArg v.pull r
  rw [Map.pull_charge,Ink.read,l.nat,← Map.pull_trans] at k
  rw [Map.pull_charge,l.nat,← Map.pull_trans]
  refine k.trans ?_
  rw [Map.Agrees.pull_eq]
  exact agree_strip (agree_refl g)


section
variable [ChartedAPI k] [WK.TowerAPI k]

/-- Suppose an EO coefficient on a locus is represented on a closed limb.
Can represent by an ink at every pullback. -/
lemma Yard.flavor (x : Yard X) {u : Map Y X} (g : u.Strict) (c : ClosedImm u.f) (f : u.map.FF)
    {d : EStamp X.gd} (h : Set.range (ptMap u.f) = d.supp)
    {η : (X.onSet d.supp).E} (w : Y.K)
    (r : EO.charge w = (atRange h).pull η) :
    ∃ l : Ink X, d.supp ⊆ l.lining.supp ∧ Flavor l η := by
  let z := plot d
  obtain ⟨v,e,-⟩ := Map.enter c f g z.reduced (visit z) (z.range.subset.trans h.symm.subset)
  obtain ⟨l,b,t⟩ := x.ink_up p (s := d) (v.kPull w)
  refine ⟨l,b,Flavor.of_plot p z b ?_⟩
  rw [t, ← Map.pull_charge,r,← Map.pull_trans]
  refine DFunLike.congr_fun (Map.Agrees.pull_eq ?_) _
  apply agree_strip
  exact e

end


variable [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]
  [Orientation k] [StampChargeAPI k] [EO.CutChargeAPI k]

omit p [ChowModelAPI k] in
lemma Flavor.priced {l : Ink X} {η : (X.onSet s).E} (r : Flavor l η)
    (g : X.gd.CanNet) (deg : EO.HasDegree η ((n:ℤ) - 1)) {t : EStamp X.gd}
    (sharp : t.Sharp) (e : t.supp = s) (b : l.Reaches t) :
    EO.part n (EO.charge (l.push b)) =
      EO.bind Set.Subset.rfl (EO.euler t e.subset) η := by
  subst s
  let f := there (u := slit t) t.cut_mem
  have fs : f.Strict := via_strict (u := slit t) rfl _ _
  have k : EO.restrictLocus t.cut_mem X.cap η = EO.charge (l.take b) := calc
      _ = f.pull η := by rw [fs.pull_eq]; rfl
      _ = _ := (r f _).symm
  rw [show (n:ℤ) = 1 + ((n:ℤ) - 1) by omega]
  exact ((deg.leads (X.onSet _).closed).cPush g sharp X.support _ k).part

omit p [ChowModelAPI k] in
lemma Flavor.pays {l : Ink X} {d t : EStamp X.gd} {η : (X.onSet d.supp).E}
    (r : Flavor l η) (g : X.gd.CanNet) (deg : EO.HasDegree η ((n:ℤ) - 1))
    (sharp : t.Sharp) {c} (h : Dilates d t c) (b : l.Reaches t) :
    EO.part n (EO.charge (c • l.push b)) = tack d η := by
  rw [map_smul,map_smul,r.priced g deg sharp h.range.symm,tack,
    h.euler d.support _ h.range.symm.subset,map_smul,LinearMap.smul_apply]


variable [ChartedAPI k] [WK.TowerAPI k]
variable {A : Type} [Preorder A] {T : Tower k A} {a b : A}

/-- Calibrate on the exceptional limb between stages a and b. The limb
at b is also a closed representative of the exceptional locus in a
total model at b.

* Pull κ to the exceptional limb; re-express as η on the locus of d in
  the total model. Compute Faces at b using this η.
* The limb also has a WK representative by calibration, since
  there η is induced by the pull of κ to limb a.
* So use an ink on the total model, and `Flavor.pays`.

No total-space lifts of the maps between stages are needed. -/
lemma flavor_twin (m : EStamp (T.obj a).gd) (h : a ≤ b) (Q : T.Limb)
    (cal : StepIce Q h)
    (base : Set.range (ptMap (Q.inc a).f) = m.supp)
    (grow : Set.range (ptMap (Q.inc b).f) = ptMap (T.step h).f ⁻¹' m.supp)
    {v w} (wall : Faces m n (EO.charge v) (EO.charge w))
    {j : Map (T.obj b) X} (g : j.Strict) (c : ClosedImm j.f) (f : j.map.FF)
    (x : Yard X) {d : EStamp X.gd} (vert : d.supp ⊆ Set.range (ptMap j.f))
    (same : (m.pull (T.step h).map).Same (d.pull j.map)) :
    ∃ l : Ink X, d.supp ⊆ l.lining.supp ∧
      ∀ ⦃t : EStamp X.gd⦄ ⦃r⦄, Dilates d t r → t.Sharp → ∀ a',
        EO.part n (EO.charge
          ((T.step h).kPull (v - w) - j.kPull (r • l.push (s := t) a'))) = 0 := by
  obtain ⟨κ,deg,eq⟩ := wall
  let u := (Q.inc b).trans j
  have lft := (m.pull_supp _).symm.trans same.supp
  have rg := grow.trans lft
  have up := (d.pull_supp j.map).symm
  have mrg := rg.trans up.symm
  have full : Set.range (ptMap u.f) = d.supp := by
    change Set.range (ptMap ((Q.inc b).f ≫ j.f)) = _
    ext y
    constructor
    · rintro ⟨y,rfl⟩
      rw [ptMap_comp]
      exact mrg.subset (Set.mem_range_self _)
    · intro k
      obtain ⟨y,rfl⟩ := vert k
      obtain ⟨z,rfl⟩ := mrg.symm.subset (show y ∈ _ from k)
      exact ⟨z,ptMap_comp ..⟩
  have us : u.Strict := (Q.strict _).trans g
  have uc : ClosedImm u.f := (Q.closed _).comp c
  have uf : u.map.FF := (Q.ff _).trans f
  have iso := bij_range p us uc uf full

  let left := (T.step h).onSet lft
  let right := j.onSet up
  obtain ⟨η,r⟩ := iso.surjective ((atRange rg).pull (left.pull κ))
  have sq : right.pull η = left.pull κ := by
    apply (bij_range p (Q.strict _) (Q.closed _) (Q.ff _) rg).injective
    rw [← r, ← Map.pull_trans]
    refine DFunLike.congr_fun (Map.Agrees.pull_eq ?_) _
    apply agree_strip
    exact agree_refl u
  have degree : EO.HasDegree η ((n:ℤ)-1) := by
    have e : EO.part ((n:ℤ)-1) η = η := by
      apply iso.injective
      rw [Map.pull_part,r, ← Map.pull_part, ← Map.pull_part,deg.part_self (onSet _ _).closed]
    exact e ▸ EO.part_degree (onSet _ _).closed _ _

  obtain ⟨y,z⟩ := cal.lift ((atRange base).pull κ)
  rw [← (Q.tower.strict h).pull_eq] at z
  have eqn : EO.charge y = (atRange full).pull η := by
    rw [z,r,← Map.pull_trans,← Map.pull_trans]
    refine DFunLike.congr_fun (Map.Agrees.pull_eq ?_) _
    apply agree_strip
    exact agree_symm (Q.square h)

  obtain ⟨l,i,k⟩ := x.flavor p us uc uf full y eqn
  refine ⟨l,i, fun t a dil sharp b => ?_⟩
  rw [map_sub,map_sub,← Map.pull_charge,← Map.pull_charge, ← Map.pull_part, ← Map.pull_part,
    k.pays x.net degree sharp dil,map_sub EO.charge, ← eq,pull_tack (T.strict h) same lft,
    pull_tack g (.refl _) up, sq, sub_self]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Rive
