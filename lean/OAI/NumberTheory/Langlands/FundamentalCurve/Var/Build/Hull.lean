module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Print


/-!
# A vessel carrying raw relations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Ctx Emb

variable {R : Arith} {x y : Ctx R.Bundle}
variable {I : Type} [Serre.Available.{0}] {U : UFrame I}
variable {W X Y Z : World R U}

open Filter Topology

omit [Serre.Available] in
lemma seq_monic {C : Ac} [Abel C] {A B D : C} {g : Mor A B} {f : Mor B D}
    (h : g.Monic) (l : Disjoint f.ker g.range) : (g ≫ₐ f).Monic := by
  rw [Mor.monic_iff_ker, Mor.ker_seq]
  apply h.push_injective
  rw [Mor.push_pull, Mor.push_bot]
  exact disjoint_iff.mp l

/-- Vessel inside raw source; also docks on payload. -/
structure Hull (p : Print X) where
  ship : World R U
  inc (i : I) : Mor (gen ship i) (p.src i).space.gen
  int i : (R.ofN (ship.rep i)).Integral (p.src i).space (inc i)
  mono i : (inc i).Monic
  dock : Mor ship X
  arrow : Arrow dock (fun i ↦ inc i ≫ₐ (p.tick i).pay)

variable {p : Print X} (H : Hull p)

namespace Hull

def load (i) := (H.inc i).range
def send (i) := H.inc i ≫ₐ (p.tick i).pay

lemma shows : p.Shows H.dock.range H.load := by
  rw [← Mor.push_top]
  exact ((Track.top _).push H.arrow).congr_all fun _ ↦
    (Mor.push_top _).trans (Mor.range_seq ..)

lemma monic (h : ∀ᶠ i in U.f, (H.send i).Monic) : H.dock.Monic := by
  rw [Mor.monic_iff_ker, ← Mor.pull_bot]
  refine ((Track.bot _).pull H.arrow).eq (.bot _) (h.mono fun i g ↦ ?_)
  exact (Mor.pull_bot _).trans g.ker

variable [Arith.NeutralTensor R]

lemma launch {s : p.Cuts} (h : ∀ i, (p.src i).space.Clear (s i))
    (safe : ∀ᶠ i in U.f, Disjoint (p.tick i).pay.ker (s i)) :
    ∃ H : Hull p, H.load = s := by
  choose t ht using fun i ↦
    (R.exists_sub_nGen_iff (p.tick i).clear.space.inN _).mpr (h i)
  let f i := R.nGen.map (t i).incl
  have m i : (f i).Monic := R.exact_nGen.map_monic (t i).incl_monic
  have r i : (f i).range = s i := ht i
  have b : ∃ c, ∀ᶠ i in U.f, len R.N (t i).obj ≤ c := by
    refine ⟨len _ X + 1, ?_⟩
    filter_upwards [(tendsto_len X).eventually (ge_mem_nhds (lt_add_one _)),safe] with i g s
    exact ((len _).monic_le (seq_monic (m i) (by rw [r]; exact s))).trans g
  let Y := (plan R U).obj _ b
  let g i := (t i).incl ≫ₐ (p.tick i).lift
  have a : Arrow ((plan R U).map Y X g) (fun i ↦ f i ≫ₐ (p.tick i).pay) :=
    ⟨_,rfl,funext fun i ↦ (R.nGen.map_seq ..).trans (congrArg (_ ≫ₐ ·) (p.tick i).map_lift)⟩
  exact ⟨⟨Y,f,fun i ↦ ⟨(t i).incl,rfl⟩,m,_,a⟩,funext r⟩

variable {q : Print Y} (J : Hull q)

@[instance_reducible]
def pair : Hull (p.pair q) where
  ship := H.ship ⊗ₒ J.ship
  inc i := H.inc i ⊗ₐ J.inc i
  mono i := (H.mono i).tensor (J.mono i)
  int i := (H.int i).tensor (J.int i)
  dock := H.dock ⊗ₐ J.dock
  arrow := by
    refine Eq.mp (congrArg (Arrow _) (funext fun _ ↦ tMap_seq ..)) (H.arrow.tensor J.arrow)

lemma load_pair (i) :
    (H.pair J).load i =
      cyl[inl (p.src i) (q.src i)] (H.load i) ⊓ cyl[inr (p.src i) (q.src i)] (J.load i) := by
  rw [insertA_inl,insertA_inr, ← Sb.tensor_eq_inf]
  exact Mor.range_tensor ..

@[instance_reducible]
def unit : Hull (Print.unit (U := U) (R := R)) where
  ship := tUnit _
  inc _ := aid _
  mono _ := (IsoA.refl _).hom_monic
  int _ := Arith.Bundle.integral_aid _
  dock := aid _
  arrow := by
    refine Eq.mp (congrArg (Arrow _) (funext fun _ ↦ (Mor.seq_aid (aid _)).symm)) (Arrow.id _)

lemma load_unit (i) : (unit (U := U) (R := R)).load i = ⊤ := Mor.range_aid _

end Hull
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
