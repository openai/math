module

public import OAI.NumberTheory.Langlands.Hyper.Box.Copies
public import OAI.NumberTheory.Langlands.Hyper.Columns.Vertices
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Graded decomposition of labels at each cell of the diagram
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] [CharZero k]


namespace Grade

variable {U V : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  (g : Grade k U) (h : Grade k V)

/-- Take homogeneous degree-zero part. -/
def part (f : U →ₗ[k] V) : U →ₗ[k] V :=
  g.assemble fun i => h.proj i ∘ₗ f ∘ₗ (g.piece i).subtype

lemma Homog.part {g : Grade k U} {x i} (hx : g.Homog i x) (f : U →ₗ[k] V) :
    g.part h f x = h.proj i (f x) := by rw [Grade.part,hx.assemble]; rfl

lemma degree_part (f : U →ₗ[k] V) : g.Degree h 0 (g.part h f) :=
  degree_of_homog fun i x hx => by rw [hx.part,add_zero]; exact h.homog_proj _ _

end Grade

namespace Labelled.Kernel

variable {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C}
  {A Q : Type} [Ring A] [Algebra k A] [AddCommGroup Q] [Module k Q]
  {a : DGA k A} {g : Grade k Q} {r : Attach a g} {E : Labelled C r}

open Columns Box

lemma retraction (S : E.Kernel) :
    ∃ f : Q →ₗ[k] S.K, g.Degree S.gr 0 f ∧ ∀ x : S.K, f x = x := by
  obtain ⟨f,hf⟩ := (LinearMap.id (M := S.K) (R := k)).exists_extend
  refine ⟨_,g.degree_part S.gr f,fun x => ?_⟩
  induction x using S.gr.induction with
  | add _ _ hx hy => rw [Submodule.coe_add,map_add,hx,hy]
  | homog i x hx =>
    have hm : g.Homog i x := fun t => congrArg Subtype.val (hx t)
    rw [hm.part,show f x = x from LinearMap.congr_fun hf x,hx.proj_self]

/-- Vertex decomposition. -/
structure Paint (S : E.Kernel) (D : Columns J) where
  f : Q →ₗ[k] S.K
  degree_f : g.Degree S.gr 0 f
  retract (x : S.K) : f x = x
  v (a : ℕ) (i : D.I) : E.gen.obj (D.X i) →ₗ[k] Q
  degree (a : ℕ) (i) : (E.gen.gr _).Degree g 0 (v a i)
  natural (a : ℕ) {i j} (e : i ≤ j) (x) : v a j (E.gen.res (D.edge e) x) = v a i x
  support (p) (i : D.Near (boxFrame.w p)) (a : ℕ) : a ∉ p.face → ∀ x, v a i.i x = 0
  total (p) (i : D.Near (boxFrame.w p)) (x) :
    (f (E.q _ x)).val + ∑ a ∈ p.face, v a i.i x = E.q _ x

lemma paint {S : E.Kernel} (det : S.Detected J) :
    ∃ D : Columns J, Nonempty (S.Paint D) := by
  obtain ⟨D,M,hm⟩ := det
  obtain ⟨f,df,hf⟩ := S.retraction
  let label := (LinearMap.id - S.K.subtype ∘ₗ f) ∘ₗ
    D.descend E.gen.toSys total (fun i => E.q _) (fun _ _ _ _ => E.natural ..)
  have eval i x : label (D.origin _ i x) = E.q _ x - (f (E.q _ x)).val := rfl
  obtain ⟨w,hw⟩ := decompose M label (fun i x h => by
    rw [eval,sub_eq_zero]
    exact congrArg Subtype.val (hf ⟨_,hm i x h⟩).symm)
  let v a i := (E.gen.gr (D.X i)).part g (w a ∘ₗ D.origin _ i)
  refine ⟨D,⟨f,df,hf,v,fun _ _ => Grade.degree_part _ _ _, ?_, ?_, ?_⟩⟩
  · intro a i j e x
    induction x using (E.gen.gr _).induction with
    | add _ _ hx hy => rw [map_add,map_add,map_add,hx,hy]
    | homog l x hx =>
      unfold v
      rw [hx.part,((E.gen.degree _).pres hx).part,LinearMap.comp_apply,
        LinearMap.comp_apply,D.origin_res]
  · intro p i a ha x
    induction x using (E.gen.gr _).induction with
    | add _ _ hx hy => rw [map_add,hx,hy,add_zero]
    | homog l x hx =>
      unfold v
      rw [hx.part,LinearMap.comp_apply,(hw p i x).1 a ha,map_zero]
  · intro p i x
    induction x using (E.gen.gr _).induction with
    | add _ _ hx hy =>
      simp only [map_add,Finset.sum_add_distrib,Submodule.coe_add]
      exact (add_add_add_comm ..).trans (congrArg₂ (·+·) hx hy)
    | homog l x hx =>
      have hq := (E.degree _).pres hx
      have hk : g.Homog l (f (E.q _ x)) :=
        fun t => congrArg Subtype.val (df.pres hq t)
      simp only [v,hx.part,LinearMap.comp_apply]
      rw [← map_sum,(hw p i x).2,eval,map_sub,hq.proj_self,hk.proj_self,
        add_sub_cancel ..]

namespace Paint

variable {S : E.Kernel} {D : Columns J} (P : S.Paint D)

/-- K part. -/
def part (X : C) : E.gen.obj X →ₗ[k] S.K := P.f ∘ₗ E.q X

lemma part_degree (X : C) : (E.gen.gr X).Degree S.gr 0 (P.part X) :=
  P.degree_f.comp (E.degree X)

lemma part_natural {X Y} (u : X ⟶ Y) (x) :
    P.part X (E.gen.res u x) = P.part Y x :=
  congrArg _ (E.natural u x)

lemma part_lift (L : S.Lift) (X x) : P.part X (L.y X x) = x :=
  (congrArg P.f (L.over ..)).trans (P.retract x)

/-- Components at all vertices. -/
def emit (p) (i : D.Near (boxFrame.w p)) : E.gen.obj (D.X i.i) →ₗ[k] Fam k Q p :=
  Fam.pack (fun t => P.v t i.i) (P.support p i)

lemma emit_degree (p i) : (E.gen.gr _).Degree (Fam.gr g p) 0 (P.emit p i) :=
  Fam.degree_pack g _ (fun _ => P.degree _ _) _

lemma emit_natural (p) (i j : D.Near (boxFrame.w p)) (e : i ≤ j) (x) :
    P.emit p j (E.gen.res (D.edge e) x) = P.emit p i x :=
  Fam.ext fun t => P.natural t e x

lemma emit_res {p q} (u : p ⟶ q) (i x) :
    Fam.res u (P.emit q i x) = P.emit p (D.widen (boxFrame.incl u) i) x :=
  Fam.ext fun _ => rfl

lemma emit_total (p i x) :
    (P.part _ x).val + Fam.total p (P.emit p i x) = E.q _ x := by
  rw [Fam.total_apply]
  exact P.total p i x

lemma emit_lift (L : S.Lift) (p i x) : P.emit p i (L.y _ x) = 0 := by
  refine Fam.ext fun t => ?_
  rw [map_zero]
  change P.v t i.i (L.y _ x) = 0
  obtain ⟨j⟩ := (inferInstance : Nonempty (D.Near (boxFrame.w (apex (t+1)))))
  obtain ⟨l,e,e'⟩ := D.directed i.i j.i
  rw [← P.natural t e,L.natural,← L.natural (D.edge e'),P.natural]
  exact P.support _ j t (mt Finset.mem_singleton.mp (by omega)) _

end Paint
end Labelled.Kernel
end OAI.NumberTheory.Langlands.Hyper
