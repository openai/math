module

public import OAI.NumberTheory.Transcendence.Geo.An.SFT
public import OAI.NumberTheory.Transcendence.Geo.An.Eval
public import OAI.NumberTheory.Transcendence.Geo.Point.Limits

/-! # Plots in SFT points -/

public section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence.Analytic Topology Filter

variable {S : Scheme.{0}} {P X Y Z : SFT S} {s : S.pt ℂ}
variable {k : Reg} {M : Type*} [TopologicalSpace M] [Plots M] {m : M}
    {x : M → X.pt s} {y : M → Y.pt s}

namespace AlgebraicGeometry.SFT

@[fun_prop] lemma Hom.regAt_pt (f : X ⟶ Y) (x : X.pt s) :
    RegAt k f.pt x :=
  f.hom.regAt_an f.over x

lemma Hom.regAt_pt_comp_iff (f : X ⟶ Y) [IsPreimmersion f.hom] :
    RegAt k (fun z => f.pt (x z)) m ↔ RegAt k x m :=
  f.hom.regAt_an_comp_iff f.over

lemma Hom.exists_regAt_lift (f : X ⟶ Y) [IsOpenImmersion f.hom]
    (hy : RegAt k y m) (hm : y m ∈ Set.range f.pt) :
    ∃ x, RegAt k x m ∧ ∀ᶠ z in 𝓝 m, f.pt (x z) = y z := by
  have h := hy.continuousAt.eventually ((f.isOpenEmbedding_pt _).isOpen_range.eventually_mem hm)
  have : Nonempty (X.pt s) := ⟨hm.choose⟩
  let x := fun z => Function.invFun f.pt (y z)
  have e : ∀ᶠ z in 𝓝 m, f.pt (x z) = y z :=
    h.mono fun _ hz => Function.invFun_eq hz
  exact ⟨x,f.regAt_pt_comp_iff.mp (hy.congr (e.mono fun _ hz => hz.symm)), e⟩

lemma regAt_prod_iff {u : M → (X.prod Y).pt s} :
    RegAt k u m ↔ RegAt k (fun z => (fst _ _).pt (u z)) m ∧
      RegAt k (fun z => (snd _ _).pt (u z)) m :=
  (prod_pb X Y).regAt_anPair_iff (fst _ _).over

lemma regAt_pairPt_iff :
    RegAt k (fun z => pairPt (x z) (y z)) m ↔ RegAt k x m ∧ RegAt k y m := by
  rw [regAt_prod_iff]; simp

@[fun_prop] lemma regAt_pairPt (hx : RegAt k x m) (hy : RegAt k y m) :
    RegAt k (fun z => pairPt (x z) (y z)) m :=
  regAt_pairPt_iff.mpr ⟨hx, hy⟩

@[fun_prop] lemma regAt_prodPtHomeo (p : (X.prod Y).pt s) :
    RegAt k (prodPtHomeo X Y s) p :=
  ((fst _ _).regAt_pt p).prodMk ((snd _ _).regAt_pt p)

@[fun_prop] lemma regAt_prodPtHomeo_symm (p : X.pt s × Y.pt s) :
    RegAt k (prodPtHomeo X Y s).symm p :=
  regAt_pairPt regAt_fst regAt_snd

end AlgebraicGeometry.SFT

namespace CategoryTheory.IsPullback

variable {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback a b f g)
include h

lemma regAt_sftPt_iff {p : M → P.pt s} :
    RegAt k p m ↔ RegAt k (fun z => a.pt (p z)) m ∧ RegAt k (fun z => b.pt (p z)) m := by
  rw [regAt_subtype,(SFT.isPullback_hom h).regAt_pt_iff, regAt_subtype, regAt_subtype]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma exists_regAt_sftPt (hx : RegAt k x m) (hy : RegAt k y m)
    (he : ∀ᶠ z in 𝓝 m, f.pt (x z) = g.pt (y z)) :
    ∃ p, RegAt k p m ∧ (fun z => a.pt (p z)) =ᶠ[𝓝 m] x ∧ (fun z => b.pt (p z)) =ᶠ[𝓝 m] y := by
  have ex z (hz : f.pt (x z) = g.pt (y z)) :
      ∃ p : P.pt s, a.pt p = x z ∧ b.pt p = y z :=
    ⟨⟨(SFT.isPullback_hom h).ptLift (x z).val (y z).val (congrArg Subtype.val hz),
       by erw [← a.over,Scheme.pt.pt_comp,ptLift_fst,(x z).property]⟩,
      Subtype.ext (by simp [SFT.pt_val]),Subtype.ext (by simp [SFT.pt_val])⟩
  have : Nonempty (P.pt s) := ⟨(ex _ he.self_of_nhds).choose⟩
  choose! p hp using ex
  have ex' : (fun z => a.pt (p z)) =ᶠ[𝓝 m] x := he.mono fun z hz => (hp z hz).1
  have ey' : (fun z => b.pt (p z)) =ᶠ[𝓝 m] y := he.mono fun z hz => (hp z hz).2
  exact ⟨p,h.regAt_sftPt_iff.mpr ⟨hx.congr ex'.symm,hy.congr ey'.symm⟩,ex',ey'⟩

end CategoryTheory.IsPullback
