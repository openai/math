module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Interlining
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.ReductionActual

/-!
# Brackets and logarithmic symbol
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

open CategoryTheory FundamentalCurve Sites Forms Filter Topology

variable {k : Type} [Field k] {D : Display k} {P : Type}
  (U : Setup D P) [AddCommGroup P] [Module ℝ P] [Lattice P] [U.Good]


section
variable (X : D.Test) (s : U.ord.S)

/-- Pass from sequences of units to meromorphic units. -/
def crest : U.LineSeq X s →* (U.N X)ˣ where
  toFun u :=
    { val := U.reel X s (body u)
      inv := U.reel X s (body u⁻¹)
      val_inv := by
        rw [← map_mul, show body u * body u⁻¹ = body (u*u⁻¹) from rfl, mul_inv_cancel]
        exact map_one _
      inv_val := by
        rw [← map_mul, show body u⁻¹ * body u = body (u⁻¹*u) from rfl, inv_mul_cancel]
        exact map_one _ }
  map_one' := Units.ext (map_one (U.reel X s))
  map_mul' u v := Units.ext (map_mul (U.reel X s) (body u) (body v))

/-- Negative tropical symbol. -/
def watermark (u : U.LineSeq X s) : VAt U.ds X :=
  -(U.dec X).dsym (U.logU s X u)

end

variable {X Y Z : D.Test}

/-- Pullback of units. -/
abbrev npu (f : Y ⟶ X) := Units.map (U.np f).toMonoidHom

lemma npu_comp (f : Y ⟶ X) (g : Z ⟶ Y) (x) :
    U.npu g (U.npu f x) = U.npu (g ≫ f) x :=
  Units.ext (np_comp ..)

/-- Equation in one meromorphic sequence. -/
def Seal (X : D.Test) (p : P) (x : (U.N X)ˣ) (d : VAt U.ds X) : Prop :=
  ∃ s u, U.Equation s X p u ∧ U.crest X s u = x ∧ U.watermark X s u = d

variable {U} {s t : U.ord.S}


lemma crest_res (a : s ≤ t) (u) :
    U.crest X t (twine (U.ord.res a X) u) = U.crest X s u :=
  Units.ext (reel_res a (body u))

lemma watermark_res (a : s ≤ t) (u) :
    U.watermark X t (twine (U.ord.res a X) u) = U.watermark X s u := by
  unfold watermark
  rw [logU_res]

variable {p q : P} {x y : (U.N X)ˣ} {d e : VAt U.ds X}
variable [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]

omit [IsOrderedAddMonoid P] [IsOrderedModule ℝ P] in
lemma watermark_one :
    U.watermark X s 1 = 0 := by
  rw [watermark, logU_one, Deco.dsym_zero, neg_zero]

lemma Seal.one : U.Seal X 0 1 0 :=
  ⟨⊥,1,.neutral,map_one _,watermark_one⟩

lemma Seal.inv (h : U.Seal X p x d) : U.Seal X (-p) x⁻¹ (-d) := by
  obtain ⟨s,u,r,rfl,rfl⟩ := h
  refine ⟨_,_,r.inv,map_inv _ _,?_⟩
  unfold watermark
  rw [logU_inv, Deco.dsym_neg r.ok]

lemma Seal.mul (h : U.Seal X p x d) (j : U.Seal X q y e) :
    U.Seal X (p+q) (x*y) (d+e) := by
  obtain ⟨s,u,r,rfl,rfl⟩ := h
  obtain ⟨t,v,l,rfl,rfl⟩ := j
  have rr := r.res (le_sup_left (b:=t))
  have ll := l.res (le_sup_right (a:=s))
  refine ⟨_,_,rr.mul ll, by rw [map_mul, crest_res, crest_res], ?_⟩
  unfold watermark
  rw [logU_mul, logU_res, logU_res, Deco.dsym_add r.ok l.ok, neg_add]

lemma Seal.unique (h : U.Seal X p x d) (j : U.Seal X q x e) : d = e := by
  obtain ⟨s,u,r,rfl,rfl⟩ := h
  obtain ⟨t,v,l,w,rfl⟩ := j
  obtain ⟨z,a,b,m⟩ := (reel_eq (body u) (body v)).mp (congrArg Units.val w.symm)
  rw [← watermark_res a, ← watermark_res b]
  unfold watermark
  congr 1
  refine Deco.dsym_of_tail (r.res a).ok (l.res b).ok (m.mono fun i hi => ?_)
  rw [logU_apply, logU_apply]
  exact congrArg (fun x => Trop.prin k (unitsMap (U.toMer z X) x)) (Units.ext hi)

lemma Seal.pull (h : U.Seal X p x d) (f : Y ⟶ X) :
    U.Seal Y p (U.npu f x) (resm U.ds f d) := by
  obtain ⟨s,u,r,rfl,rfl⟩ := h
  refine ⟨_,_,r.pull f, Units.ext ((U.np_reel f _ (body u)).symm), ?_⟩
  unfold watermark
  rw [logU_pull, ← (U.family.hom f).dmap_dsym r.ok]
  exact (map_neg (U.family.hom f).dmap _).symm


variable {D' : Display k} {P' : Type} [AddCommGroup P'] [Module ℝ P'] [Lattice P']
    {V : Setup D' P'} [V.Good]
    {F : DisplayMap D' D} {φ : P →ₗ[ℝ] P'} {X' : D'.Test}

abbrev Compare.ncmpu (a : U.Compare V F φ) (X' : D'.Test) :=
  Units.map (a.ncmp X').toMonoidHom

omit [IsOrderedAddMonoid P] [IsOrderedModule ℝ P] in
lemma Seal.map [IsOrderedAddMonoid P'] [IsOrderedModule ℝ P']
    {x d} (h : U.Seal (F.obj X') p x d) (a : U.Compare V F φ) :
    V.Seal X' (φ p) (a.ncmpu X' x) (a.d.app X' d) := by
  obtain ⟨s,u,r,rfl,rfl⟩ := h
  obtain ⟨t,g⟩ := a.ord.transports s
  refine ⟨_,_,r.transport a g, Units.ext ((a.ncmp_reel_map g (body u)).symm), ?_⟩
  unfold watermark
  rw [logU_transport a, ← (a.mapping X').dmap_dsym r.ok]
  exact (map_neg (a.mapping X').dmap _).symm

omit [IsOrderedAddMonoid P] [IsOrderedModule ℝ P] in
lemma Seal.presented [Points k] [HaveOmega k]
    (h : U.Seal X p x d) : U.ext.Presented 0 p d :=
  let ⟨_,_,r,_,ed⟩ := h
  ed ▸ r.presented

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
