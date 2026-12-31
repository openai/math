module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EnlargeLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Literal

/-!
# Admission squares for resize
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply PIT ArithmeticShtukas.Galley _root_.CategoryTheory DG

private theorem paired {ι κ ν : Type}
    {L : Lab ι} {K : Lab κ} {N : Lab ν}
    {A : Scene L} {B : Scene K} {C : Scene N} {c : Seal.Mode}
    {f : A.seed.Map B.seed} {g : B.seed.Map C.seed}
    {u v r s} {p : Lab.Route ι κ} {q : Lab.Route κ ν}
    (h : A.Points c (B.sec c) p ((B.gen c).pre f) r u)
    (k : B.Points c (C.sec c) q ((C.gen c).pre g) s v) :
    A.Points c (C.sec c) (q.comp p) ((C.gen c).pre (f.comp g)) (r*s) (u ≫ v) :=
  (h.post k.toPassport).of_iso (Graph.Rep.isoPre k.gen.some f)

private theorem literalSquare
    {I : Type} {M : Machine I} {R : M.Revision}
    {H K : Hedge M} {P Q : Hedge (M.revise R)}
    (h : H.Includes (R := M.R) K)
    (k : P.Includes (M := M.revise R) (R := R) Q)
    (i : H.Includes P) (j : K.Includes Q)
    {D : Type} [AddCommGroup D] (eff : D → Prop) :
    (h.seeds eff).comp (j.seeds eff) =
      (i.seeds eff).comp (k.seeds eff) := by
  unfold Hedge.Includes.seeds
  rw [Graph.Map.box_comp, Graph.Map.box_comp, h.graph_literal, k.graph_literal]
  rfl

open scoped Ac

namespace Years

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {I : Type}
  {S : Theme I}
variable (x : Years K S) (U : UFrame I) (a b : x.Layouts)
  (p : x.Buttons) (s : ℕ → ℕ) (c : Seal.Mode) (F : Face) (m : S.Records)

variable {x U a b p s c F m} {G : Face} {n : S.Records} {r : ℝ}
variable [SealLaw] [Lab.BookLaw] [EnlargeLaw]

/-- Any admissions on both layouts commute with enlargement. -/
theorem Enlarges.admission
    (h : x.Enlarges U a b p s F m)
    (k : x.Enlarges U a b p s G n)
    (i : ((x.resize a).stage U).Admission c F m G n r)
    (j : ((x.resize b).stage U).Admission c F m G n r) :
    x.enlarge U a b c F m ≫ (x.resize b).next U c F m G n =
      (x.resize a).next U c F m G n ≫ x.enlarge U a b c G n := by
  have hi := i.points
  rw [Theme.Show.cast_eq _ _ i.includes] at hi
  have hj := j.points
  rw [Theme.Show.cast_eq _ _ j.includes] at hj
  have u := paired (h.points c) hj
  have v := paired hi (k.points c)
  erw [literalSquare (h.toGrowth.includes F m) (k.toGrowth.includes G n)
    i.includes j.includes F.plainHead.eff] at u
  exact i.source.ready.points_unique (j.target.ready.seated c)
    i.source.staffed.bench j.target.staffed.bench j.admits u v

variable [DayLaw]

theorem Growth.incl
    (h : x.Growth U a b)
    (i : (x.resize a).Incl U p s F m n r)
    (j : (x.resize b).Incl U p s F m n r)
    (c : Seal.Mode) :
    x.enlarge U a b c F m ≫ (bareDepot K c).incl U (x.resize b) F m n =
      (bareDepot K c).incl U (x.resize a) F m n ≫ x.enlarge U a b c F n := by
  refine Enlarges.admission ⟨h,i.src,j.src⟩ ⟨h,i.tgt,j.tgt⟩ (r := r) ?_ ?_
  · obtain ⟨_,u⟩ := i.src
    obtain ⟨_,v⟩ := i.tgt
    exact (u.sale c v i.aug).admit
  · obtain ⟨_,u⟩ := j.src
    obtain ⟨_,v⟩ := j.tgt
    exact (u.sale c v j.aug).admit

theorem Growth.enter
    (h : x.Growth U a b)
    (i : (bareDepot K c).Gate U (x.resize a) p s F G m)
    (j : (bareDepot K c).Gate U (x.resize b) p s F G m) :
    x.enlarge U a b c F m ≫ (bareDepot K c).enter U (x.resize b) F G m =
      (bareDepot K c).enter U (x.resize a) F G m ≫ x.enlarge U a b c G m := by
  refine Enlarges.admission ⟨h,i.src,j.src⟩ ⟨h,i.tgt,j.tgt⟩ (r := 1) ?_ ?_
  · obtain ⟨_,u⟩ := i.src
    obtain ⟨_,v⟩ := i.tgt
    exact ⟨u.sale c v (.self m i.le i.slots), i.admits⟩
  · obtain ⟨_,u⟩ := j.src
    obtain ⟨_,v⟩ := j.tgt
    exact ⟨u.sale c v (.self m j.le j.slots), j.admits⟩

end Years

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
