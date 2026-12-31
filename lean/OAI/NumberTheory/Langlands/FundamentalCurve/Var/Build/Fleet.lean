module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Hull


/-!
# Aligning vessels
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Ctx Emb

variable {R : Arith} {x y : Ctx R.Bundle}

lemma align {A B D : R.N} {f : Mor (R.nGen A) (R.nGen D)}
    {g : Mor (R.nGen B) (R.nGen D)} (mf : f.Monic) (mg : g.Monic)
    (hf : (R.ofN A).Integral (R.ofN D) f) (hg : (R.ofN B).Integral (R.ofN D) g)
    (e : f.range = g.range) :
    ∃ l : IsoA A B, f = R.nGen.map l.hom ≫ₐ g := by
  obtain ⟨a,rfl⟩ : ∃ a : Mor A D, R.nGen.map a = f := hf
  obtain ⟨b,rfl⟩ : ∃ b : Mor B D, R.nGen.map b = g := hg
  have r : a.range = b.range :=
    R.faithful_nGen.sub_injective (by rw [R.exact_nGen.sub_range, R.exact_nGen.sub_range,e])
  exact ⟨(R.faithful_nGen.of_map_monic mf).iso (R.faithful_nGen.of_map_monic mg) r, by
    rw [← R.nGen.map_seq, Mor.Monic.iso_hom]⟩
variable {I : Type} [Serre.Available.{0}] {U : UFrame I}
variable {W X Y Z : World R U}

lemma Arrow.eq {f g : Mor X Y} {a b} (h : Arrow f a) (l : Arrow g b) (e : ∀ i, a i = b i) :
    f = g := by
  obtain ⟨_,rfl,rfl⟩ := h
  obtain ⟨_,rfl,rfl⟩ := l
  exact congrArg _ (funext fun i ↦ R.faithful_nGen (e i))

lemma Arrow.iso (X Y : World R U) (l : ∀ i, IsoA (X.rep i) (Y.rep i)) :
    Arrow ((plan R U).iso X Y l).hom (fun i ↦ R.nGen.map (l i).hom) :=
  ⟨_,rfl,rfl⟩

namespace Hull
variable [Arith.NeutralTensor R]
variable {p : Print X} {q : Print Y} (H : Hull p) (J : Hull q)

lemma match_route {f e} (r : p.Route q f e)
    (h : ∀ i, cyl[(e i).emb] (H.load i) = J.load i) :
    ∃ l : ∀ i, IsoA (H.ship.rep i) (J.ship.rep i),
      H.dock ≫ₐ f.hom = ((plan R U).iso H.ship J.ship l).hom ≫ₐ J.dock ∧
      ∀ i s, (R.nGen.map (l i).hom).push ((H.inc i).pull s) =
        (J.inc i).pull (cyl[(e i).emb] s) := by
  choose l square using fun i ↦ align (D := (q.tick i).clear.space.inN)
    ((H.mono i).seq ((e i).cohGen (fun a ↦ a)).hom_monic) (J.mono i)
    ((H.int i).seq ((e i).cohGen_integral _)) (J.int i)
    (by rw [Mor.range_seq]; exact (insertA_iso ..).symm.trans (h i))
  obtain ⟨_,a,_,z⟩ := r
  refine ⟨l, (H.arrow.seq a).eq ((Arrow.iso _ _ l).seq J.arrow) ?_, ?_⟩
  · intro i
    rw [Mor.seq_assoc,z,← Mor.seq_assoc,square,Mor.seq_assoc]
  · intro i s
    rw [insertA_iso]
    have lp := R.exact_nGen.map_epic (l i).hom_epic
    apply lp.pull_injective
    rw [(R.exact_nGen.map_monic (l i).hom_monic).pull_push, ← Mor.seq_pull,
      ← square, Mor.seq_pull, (IsoA.hom_monic _).pull_push]

end Hull
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
