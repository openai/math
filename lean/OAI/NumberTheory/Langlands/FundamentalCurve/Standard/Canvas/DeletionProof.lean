module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.DeletionAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Localizes.TurnLoci
public import OAI.NumberTheory.Langlands.FundamentalCurve.Door
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.StandardCanvas

/-!
# Deletion via restricted localization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas

open Sites Shadow CategoryTheory TopologicalSpace _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Shape Record.Chart

variable {k : Type} [Field k] (C : Canvas k)

variable {R : C.F.Region}

local notation "M" => C.X.complete.umarks (StageData.zero _) (C.X.sc.restrict R)
local notation "Loci" => C.X.complete.Loci (StageData.zero _) (C.X.sc.restrict R)
local notation "LP" => C.X.complete.Localizes (StageData.zero _) (C.X.sc.restrict R)
local notation "turn" => fun z : R.ground.Z => C.span.map (timeArrow whole (Prod.fst z))

section
variable [Subsingleton C.F.K] [C.F.Top] [C.B.Top] [C.X.sc.Regular]

private theorem spectrum (h : LP) (l : Loci) :
    (M).Spectrum (turn) := by
  let s := C.X.sc.restrict R
  have := show Scores.Play (C.X.scope.models Set.univ (StageData.zero Set.univ)) s from
    inferInstanceAs (Scores.Play C.d _)
  refine h.spectrum ⟨fun z e => ?_, fun z => ?_⟩ l
  · change (C.span.obj whole).Eqn at e
    change (e.restrict (C.span.map (timeArrow whole z.1⁻¹))).restrict
      (C.span.map (timeArrow whole z.1)) = e
    rw [← Pseudo.eqn_comp]
    have : timeArrow whole z.1 ≫ timeArrow whole z.1⁻¹ = 𝟙 whole :=
      congrArg (timeArrow whole) (inv_mul_cancel z.1)
    rw [this,Pseudo.eqn_id]
  let u := timeArrow whole z.1
  let p := (C.baseSub u).plan
  refine ⟨C.land u p,fun x a => ?_⟩
  unfold land
  erw [DisplayMap.base_map,Record.TransportOne.base_sub]
  have eq : _ = _ := C.X.turn_read Set.univ z.1.toAdd p x
  let v := C.X.read Set.univ x
  let w := (C.X.turn Set.univ z.1.toAdd).wireMove p
  have sv : s.Strict v := h.strict x
  have vz : C.X.profile v z.1.toAdd = s.tr z v :=
    congrArg (fun u => s.tr u v) (Prod.ext rfl (Subsingleton.elim ..))
  erw [eq,vz]
  have tv := sv.tr z
  exact ⟨((s.pres_move w).depth a tv.rat).trans (s.depth_tr a z sv.rat),
    ((s.pres_move w).q _ (tv.strictAt a)).trans
      (by simpa using! s.q_tr a z 0 (sv.strictAt _))⟩

end

private def omitted (c : C.X.circles.Total R) (S : Cof) : Compacts R.ground.Pt :=
  ⟨_, c.compactPart (S := Set.univ \ S.val) (S.property.subset fun _ h => h.2)⟩

private theorem onto (c : C.X.circles.Total R) [C.F.Top] [C.B.Top] [C.X.sc.Regular]
    [(C.X.sc.restrict R).Gates C.d] (h : LP) (g : C.X.Good) (S : Cof) :
    Onto (C.span.map (forgetPrimes S)) (fun y => ((M).patch (C.omitted c S)).on y = ⊤) := by
  let U := (M).patch (C.omitted c S)
  let i := Set.subset_univ S.val
  have k : ∀ t : Record.TransportOne (C.X.move i 1).recordMap,
      Onto t.push (fun y => U.on y = ⊤) := by
    have e : C.X.move i 1 = C.X.delete i :=
      congrArg ((C.X.delete i).trans) (C.X.turn_zero _)
    rw [e]
    refine g.opens c (S.property.subset fun _ h => h.2) i U ?_
    unfold U Marks.patch Marks.m
    have := show Scores.Play (C.X.scope.models Set.univ (StageData.zero Set.univ)) (C.X.sc.restrict R) from
      inferInstanceAs (Scores.Play C.d _)
    rw [Display.Eqn.patch_on,h.umarks_on]
    rfl
  have s := k (C.baseSub (forgetPrimes S))
  refine ⟨fun x y => ?_,s.mem,s.lift⟩
  have : (C.span.map (forgetPrimes S)).map (X := x) (Y := y) =
      (C.baseSub (forgetPrimes S)).push.map :=
    funext fun f => Overlay.run_incl C.deck (forgetPrimes S) f
  rw [this]
  exact s.map x y

/-- Scalar-circle axioms in a region. -/
structure Scalar (R : C.F.Region) : Prop extends C.X.circles.Total R where
  has (p) : ∃ x : R.ground.Pt, C.X.circles.over p (C.B.inc x.val)
  orbit {p} {x y : R.ground.Pt} :
    C.X.circles.over p (C.B.inc x.val) → C.X.circles.over p (C.B.inc y.val) →
      ∃ z : R.ground.Z, z • x = y
  period {p} {x : R.ground.Pt} :
    C.X.circles.over p (C.B.inc x.val) → ∀ z : R.ground.Z,
      z • x = x ↔ z.1.toAdd ∈ AddSubgroup.zmultiples (Real.log p.val)

variable [C.F.Top] [C.B.Top]

theorem indexed_of_loci (c : C.Scalar R) [Subsingleton C.F.K]
    [C.X.sc.Regular] [(C.X.sc.restrict R).Gates C.d]
    (g : C.X.Good) (l : Loci) :
    Indexed C.span (fun p => (M).patch ⟨_, c.compactFiber p⟩) := by
  let F (p) : Compacts R.ground.Pt := ⟨_,c.compactFiber p⟩
  have loc := g.localizes c.toTotal
  have h := C.spectrum loc l
  let U (p) : (C.span.obj whole).Patch := (M).patch (F p)
  have le_ {p q} (e : U p ≤ U q) : p = q := by
    obtain ⟨x,hx⟩ := c.has q
    exact c.unique (h.patches.mp e hx) hx
  have stable {p} {x : R.ground.Pt} (e : x ∈ F p) (z : R.ground.Z) :
      z • x ∈ F p := by
    change C.X.circles.over p (C.B.inc ((show C.F.Z from z) • x.val))
    rw [C.B.inc_smul]
    exact C.X.circles.action e _
  have sub {V : (C.span.obj whole).Patch} (nt : V ≠ ⊤) (i : Stays C.span V) :
      ∃ p, V ≤ U p := by
    obtain ⟨x,hx⟩ := h.invariant nt (fun z => i z.1)
    obtain ⟨p,m⟩ := c.covers x
    refine ⟨p, h.le_patch.mpr (fun y hy => ?_)⟩
    obtain ⟨z,rfl⟩ := c.orbit m hy
    rw [← h.patch_turn_singleton]
    exact le_trans (i (z⁻¹).1).ge (Display.Patch.restrict_mono hx _)
  have min (p) : Minimal C.span (U p) := by
    refine ⟨h.proper.mpr (c.has p),fun t => h.patch_turn (t,1) (fun x => ?_),
      fun V nt i e => ?_⟩
    · exact ⟨(fun hx => inv_smul_smul ((t,1) : R.ground.Z) x ▸ stable hx (t,1)⁻¹),fun hx => stable hx _⟩
    obtain ⟨q,k⟩ := sub nt i
    rwa [le_ (e.trans k)]
  change Indexed C.span U
  refine ⟨fun _ _ e => le_ e.le, ?_, ?_, ?_, ?_⟩
  · intro V
    constructor
    · rintro ⟨nt,i,b⟩
      obtain ⟨p,k⟩ := sub nt i
      exact ⟨p,k.antisymm (b _ (min p).1 (min p).2.1 k)⟩
    · rintro ⟨p,rfl⟩; exact min p
  · intro p
    obtain ⟨x,hx⟩ := c.has p
    exact ⟨_,h.le_point.mpr hx,h.point_coatom x⟩
  · intro p V e k t
    obtain ⟨x,hx,rfl⟩ := h.coatom_point k e
    let z : R.ground.Z := (t,1)
    change ((M).patch {x}).restrict ((turn) z) = _ ↔ _
    erw [h.patch_turn z (show ∀ y, z • y ∈ ({x} : Compacts _) ↔
      y ∈ ({z⁻¹ • x} : Compacts _) from fun _ => eq_inv_smul_iff.symm)]
    exact (Iff.intro h.point_inj (fun h => by rw [h])).trans
      (inv_smul_eq_iff.trans (eq_comm.trans (c.period hx z)))
  · intro S
    let L := C.omitted c.toTotal S
    have eq : (fun y => ∀ p ∉ S.val, (U p).on y = ⊤) =
        fun y => ((M).patch L).on y = ⊤ := by
      ext y
      constructor
      · intro e
        refine top_unique fun x hx => (h.union ..).mpr ?_
        rintro q ⟨p,hp,m⟩
        exact (h.le_point.mpr (show q ∈ F p from m)) y (show x ∈ (U p).on y from e p hp.2 ▸ hx)
      · intro e p hp
        have k : F p ≤ L := fun q m => ⟨p,⟨Set.mem_univ _,hp⟩,m⟩
        exact top_unique (le_trans e.ge (h.patches.mpr k y))
    rw [eq]
    exact C.onto c.toTotal loc g S

theorem deletion_of_loci (c : C.Scalar R) [Subsingleton C.F.K]
    [C.X.sc.Regular] [(C.X.sc.restrict R).Gates C.d]
    (g : C.X.Good) (l : Loci) :
    Deletion C.span :=
  ⟨_, C.indexed_of_loci c g l⟩
