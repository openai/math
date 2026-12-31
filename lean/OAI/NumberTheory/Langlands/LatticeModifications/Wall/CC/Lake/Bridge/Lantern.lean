module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Glide
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Lyrics

/-!
# Vertical charges from the marked shake
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}

open _root_.CategoryTheory AG Space Ordnance

variable {D : Ordnance S} {f : Fan S} {e : Season f F} {X : D.PeakBody f}
open Deck
namespace Lake.Bridge
variable (b : Bridge X) {A : R.Alg}

def projection : Special.Map (.refl _) b.deck.special X.farm.special :=
  ⟨snowProj X,rfl,b.cool⟩

def inclGD : GD.Map b.deck.special.gd X.farm.gd (snowProj X ≫ X.farm.spIncl) :=
  b.projection.gdMap.trans X.farm.gdSp

abbrev π : b.deck.space ⟶ X.farm.space := Lake.proj X

def discGD := X.farm.gd.fromDiscrete b.π

lemma away : b.deck.bareParam.Away X.farm.param b.π := fun _ _ h => h

lemma twig_eq (z : b.spar.space A) (x : b.deck.special.space A)
    (hx : b.spar.src.app z = b.deck.spIncl.app x) :
    ∃ h, Needle.twig ((jig X).app z) h =
      b.inclGD.arr.app (b.spar.arr.app ⟨(z,x),hx⟩) := by
  have eq : (time X).app (b.spar.src.app z) = (0 : R.Coord A) := by rw [hx]; exact melt_zero x
  refine ⟨eq,Subtype.ext (Prod.ext ?_ (congrArg b.π.app hx))⟩
  let C := f.air D.T X.pos
  have fits : z.a.a.Fits 0 := Needle.jolt_fits ((jig X).app z) eq
  change C.cast z.a.a fits = C.cast (Actor.lower le_rfl z.a.a) (fits.lower _)
  simp only [Actor.lower_refl]

variable {C : Scene S F} (ct : b.deck.Activation X.r C)

lemma beam (L : ELine X.farm.gd) (s : L.sheaf.val.Sec) (k : b.k.Carries L s)
    {fr map act}
    (h : (VLine.mk (t:=b.deck.bareParam) (L.pull b.discGD) fr map act).Extends (s.pull b.π)) :
    b.spar.Contributes ct
      (EPicR.pull b.projection.gdMap (EPicR.pull X.farm.gdSp (EPicR.cls L)))
      (ct.recite (RealCoeff.of
        (VLine.mk (t:=b.deck.bareParam) (L.pull b.discGD) fr map act).div)) := by
  obtain ⟨u,su,gu⟩ := k
  rw [EPicR.pull_cls,EPicR.pull_cls]
  refine Spar.Contributes.charge (P:=b.spar) ⟨⟨_,fr,map,act⟩, L.pull b.inclGD, Iso.refl _,
    (QC.pull (jig X)).mapIso u,?_,?_⟩
  · intro A z hx hy
    erw [← h, ← h]
    exact su _
  · intro A z x y hx hy edge m
    obtain ⟨p,e⟩ := b.twig_eq z x hx
    have g := L.sheaf.map_act (𝟙 _) (b.k.edge _ p) (edge.push b.inclGD)
      ((X.farm.space.map_id _).trans (congrArg b.π.app hx))
      ((X.farm.space.map_id _).trans (congrArg b.π.app hy))
      ((X.farm.gd.arr.map_id _).trans e) m
    erw [← gu] at g
    exact g

lemma contributes_sub {x y f g}
    (p : b.spar.Contributes ct x f) (q : b.spar.Contributes ct y g) :
    b.spar.Contributes ct (x-y) (f-g) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using p.add (q.smul (-1))

def torch := VDivR.pull b.discGD b.away

lemma spark (rows : X.farm.param.Rows) (hk : b.k.Exact) (d : VDivR X.farm.param) :
    b.spar.Contributes ct (EPicR.pull b.projection.gdMap (X.farm.cl d))
      (ct.recite (b.torch d)) := by
  induction d using RealCoeff.inductionOn with
  | add _ _ h g => simpa only [map_add] using h.add g
  | smul c _ h => simpa only [map_smul] using h.smul c
  | of' d =>
    have good (x : VDiv X.farm.param) (hx : x.Effective) :
        b.spar.Contributes ct (EPicR.pull b.projection.gdMap (X.farm.cl (RealCoeff.of x)))
          (ct.recite (b.torch (RealCoeff.of x))) := by
      obtain ⟨L,rfl,s,hs⟩ := hx
      have g := b.beam ct _ _ (hk.vertical _ hs) (hs.pull b.discGD b.away)
      rw [torch,VDivR.pull_of,Farm.cl,LinearMap.comp_apply,VDivR.cls_of]
      exact g
    obtain ⟨r,hr⟩ := (Set.finite_range (fun i => (rows.row i).val d)).bddAbove
    obtain ⟨n,hn⟩ := exists_nat_ge r
    let s := n • VDiv.scalar X.farm.param
    have eq i : (rows.row i).val s = n := by
      have unit : (rows.row i).val (VDiv.scalar _) = 1 := (VDiv.eval_scalar ..).trans (rows.row i).norm
      unfold s
      rw [map_nsmul,unit,nsmul_eq_mul,mul_one]
    rw [show d = s - (s - d) from (sub_sub_cancel ..).symm,
      map_sub,map_sub X.farm.cl,map_sub (EPicR.pull _),map_sub b.torch,map_sub ct.recite]
    refine b.contributes_sub ct (good _ (rows.detect _ (fun i => by rw [eq]; positivity)))
      (good _ (rows.detect _ (fun i => ?_)))
    rw [map_sub,eq]
    exact sub_nonneg.mpr ((hr ⟨i,rfl⟩).trans hn)

end Lake.Bridge
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
