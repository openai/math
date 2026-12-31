module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Apiary.On
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.LineForms.SheafLines
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SheafifyModule

/-!
# Simultaneous section tuples vs sections on the slices
-/

@[expose] public section

noncomputable section

/-! ## Projection of columns -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Apiary

open CategoryTheory Sites

variable {k : Type} [Field k] {D : Display k} {S : Type}
variable {P : Sheet D S}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Forms Via
variable [Fintype S] [DecidableEq S]
variable {T j : Type} [Fintype j] [DecidableEq j] [DecidableEq T]

abbrev read (ι : Type) [DecidableEq ι] (i : S) : Matrix ι (S × ι) ℂ :=
  Matrix.of fun b t => if (i,b) = t then 1 else 0

theorem read_route (i : S) (r : S → T) (m : S → Matrix ι j ℂ) :
    read ι i * route r m = m i * read j (r i) := by
  ext a ⟨t,b⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (i,a)]
  · simp only [read, Matrix.of_apply, Prod.mk.injEq, route_apply]
    by_cases h : r i = t <;> simp [h]
  · intro z _ h
    simp [read, Ne.symm h]
  · simp

abbrev pick (ι : Type) [DecidableEq ι] (X : (site P).Test) :
    LeafMat X.base.unop ι (S × ι) :=
  ⟨_, ((leaf_locally X).comp (read ι)).continuous⟩

variable (U : Deco.Family D) (B : SheetBundle P ι)
abbrev pickMap : StringMap (down P) B.flat (onSite B) where
  value := pick ι
  natural {X Y} f x := by
    let t := P.trans ((down P).map f) x
    change read ι (leaf X x) * route (fun i => t⁻¹ i)
      (fun i => (B.mat ((down P).map f) x (t⁻¹ i)).val) = _
    rw [read_route, carried f, Shuffle.inv_apply_apply]
    rfl

variable [Points k]

abbrev array := LineForms U B.flat
abbrev comb := LineForms (U.restrict (down P)) (onSite B)

open Opposite

abbrev project (X : (site P).Test) :
    (array U B).obj (op ((down P).obj X)) →ₗ[ℂ] (comb U B).obj (op X) :=
  warp ((U.dec ((down P).obj X)).hom_id) (pick ι X)

theorem project_nat {X Y} (f : X ⟶ Y) (v) :
    project U B X ((array U B).map ((down P).map f).op v) =
      (comb U B).map f.op (project U B Y v) := by
  let s := pickMap B
  let V := U.restrict (down P)
  refine warp.sq (U.hom _) (Deco.hom_id _) (Deco.hom_id _) (V.hom f)
    (a := dropGL (B.flat.trans _)) (b := s.value X)
    (c := s.value Y) (m := dropGL ((onSite B).trans f))
    (by simp) (fun x => ?_) v
  rw [op_id,spaceMap_id,ContinuousMap.id_apply]
  exact s.natural f x

theorem project_cell (Y : D.Test) (i : S) (v) (b) :
    project U B (cell P Y i) v b = v (i,b) := by
  erw [project, warp.const _ (b := read ι i) (fun _ => rfl)]
  change (∑ t, (if (i,b) = t then 1 else 0 : ℂ) • (U.dec Y).hom_id.omap (v t)) = _
  simp [Deco.omap_id]

/-- Reading simultaneous tuples as sections on the slice. -/
abbrev solos : Γₘ (array U B) →ₗ[ℂ] Γₘ (comb U B) :=
  (pickMap B).lines (fun _ => Deco.hom_id _)

theorem solos_cell x Y i b :
    look (cell P Y i) (solos U B x) b = look Y x (i,b) :=
  project_cell U B ..

theorem solos_injective : Function.Injective (solos U B) :=
  fun _ _ e => lines_ext fun _ => PiLp.ext fun ⟨_,_⟩ => by
    rw [← solos_cell, ← solos_cell, e]

theorem solos_small [HaveOmega k] (x) :
    Lines.Small (fun n => solos U B (x n)) ↔ Lines.Small x := by
  refine ⟨?_, (pickMap B).small_lines _⟩
  rintro h X ⟨i,b⟩
  have t := h (cell P X i) b
  simp only [solos_cell] at t
  exact t

variable [HaveOmega k] [IsSite D]
omit [Fintype S] [DecidableEq S] in
theorem comb_sheaf (h : U.Exact) : Presheaf.IsSheaf (site P).J (comb U B) :=
  LineForms.isSheaf_of_exact _ _ (fun f => h ((down P).map f))

theorem solos_bijective (h : U.Exact) : Function.Bijective (solos U B) := by
  let F := array U B
  refine ⟨solos_injective ..,fun x => ?_⟩
  let y (Y) : F.obj (op Y) := WithLp.toLp _ fun p => x.app (cell P Y p.1) p.2
  have law {X Y} (u : (down P).obj X ⟶ Y) :
      project U B X (F.map u.op (y Y)) = x.app X := by
    refine Locally.eqm (comb_sheaf U B h) ((cell_locally u).mono ?_)
    rintro Z f ⟨i,g,e⟩
    change (comb U B).map f.op _ = (comb U B).map f.op _
    rw [x.natural, ← project_nat]
    have : F.map ((down P).map f).op (F.map u.op (y Y)) =
        F.map ((down P).map g).op (y Y) := by
      rw [e, op_comp, F.map_comp]; rfl
    have eq : project U B (cell P Y i) (y Y) = x.app (cell P Y i) :=
      PiLp.ext fun b => project_cell U B Y i (y Y) b
    rw [this,project_nat,eq]
    exact x.natural g
  have nat {X Y} (u : X ⟶ Y) : F.map u.op (y Y) = y X :=
    PiLp.ext fun ⟨i,b⟩ => (project_cell U B X i _ b).symm.trans
      (congrArg (·.ofLp b) (law (X := cell P X i) u))
  refine ⟨Γₘ.mk y nat, Γₘ.ext fun X => ?_⟩
  have t := law (X := X) (𝟙 _)
  rw [nat] at t
  exact t
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Apiary

/-! ## Harmonic pullback test -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Apiary

open CategoryTheory Sites

variable {k : Type} [Field k] {D : Display k} {S : Type}
variable {P : Sheet D S}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Forms Via
variable [Fintype S] [DecidableEq S]
variable [Points k] {E : Display k}
    {T : Type} [Fintype T] [DecidableEq T] {Q : Sheet E T}
    {j : Type} [Fintype j] [DecidableEq j]
    (U : Deco.Family D) (B : SheetBundle P ι) (V : Deco.Family E) (A : SheetBundle Q j)

/-- Pulling harmonic sections between slice tests. -/
theorem slice_rule {F : DisplayMap D E} (v : SheetMap P (Q.pull F))
    (h : V.Mapping U F) (X : (site P).Test)
    (m : X.base.space → S → Matrix ι j ℂ)
    (c : LeafMat X.base.unop ι j) (hc : ∀ x, c x = m x (leaf X x))
    (b : LeafMat X.base.unop (S × ι) (T × j))
    (hb : ∀ x, b x = route (v.val ((down P).obj X) x) (m x))
    {x : Γₘ (array U B)} {y : Γₘ (array V A)}
    (t : look ((down P).obj X) x =
      warp (h _) b (look (F.obj ((down P).obj X)) y)) :
    look X (solos U B x) =
      warp (h ((down P).obj X)) c (look ((raise v).obj X) (solos V A y)) := by
  change project U B X (look ((down P).obj X) x) =
    warp (h ((down P).obj X)) c
      (project V A ((raise v).obj X) (look (F.obj ((down P).obj X)) y))
  rw [t]
  refine warp.sq _ _ _ _ rfl (fun x => ?_) _
  rw [op_id,spaceMap_id,ContinuousMap.id_apply,hc,hb]
  exact read_route ..

/-- A sheetwise family of bundle homomorphism matrices, on a test. -/
abbrev atTest {F : DisplayMap D E} (v : SheetMap P (Q.pull F))
    (g : ((A.pull F).reindex v).Hom B) (X : (site P).Test) :
    LeafMat X.base.unop ι j :=
  ⟨_,continuous_read (g.val ((down P).obj X)).continuous (leaf_locally X)⟩

/-- Bundle homomorphism lifts. -/
abbrev onHom {F : DisplayMap D E} (v : SheetMap P (Q.pull F))
    (g : ((A.pull F).reindex v).Hom B) :
    StringMap (raise v) (onSite A) (onSite B) where
  value := atTest B A v g
  natural {X Y} f x := by
    have t := g.natural ((down P).map f) x (leaf Y (locMap f x))
    rw [← carried f] at t
    change atTest B A v g X x * (A.mat (F.map ((down P).map f)) x
      (leaf ((raise v).obj Y) (locMap ((raise v).map f) x))).val = _
    rw [locMap_map]
    exact t

theorem slice_hom {F : DisplayMap D E} (v : SheetMap P (Q.pull F))
    (g : ((A.pull F).reindex v).Hom B) (h : V.Mapping U F)
    {x : Γₘ (array U B)} {y : Γₘ (array V A)}
    (b : (X : D.Test) → LeafMat X.base.unop (S × ι) (T × j))
    (hb : ∀ X p, b X p = route (v.val X p) (g.val X p))
    (t : ∀ X, look X x = warp (h X) (b X) (look (F.obj X) y)) :
    solos U B x = (onHom B A v g).lines (fun X => h ((down P).obj X)) (solos V A y) :=
  lines_ext fun X => slice_rule _ _ _ _ v h X _ (atTest B A v g X) (fun _ => rfl) _
    (hb ((down P).obj X)) (t _)
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Apiary
