module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge.Seal
public import OAI.NumberTheory.Langlands.LatticeModifications.Translate

/-!
# The pole of a badge
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


open Shape _root_.OAI.NumberTheory.Langlands.Witt Profile

variable {R : Roster} {S : Shape R} {A : R.Alg} [PerfectRing A R.p]

namespace Shape.Mark

variable {i : R.I} {x : S.atlas ⊤ A} {g : R.RatGauge A} (h : S.Mark x i g)

def land : S.pole i A :=
  (uBranch.result ..).app h.ticket

lemma land_path :
    h.land.val = (chain.ghostAc ..).act
      (ghostGauge.rat (R.ratF A g)) (S.fileSlot x i).path := by
  have e := (uBranch.full_witness h.ticket).path
  change h.land.val = (chain.ghostAc ..).act _ ((uBranch.atlas ..).app h.ticket).path at e
  rw [e,h.atlas_ticket,h.marker_ticket,← ghostGauge.rat_F]
  rfl

lemma land_tgt :
    h.land.val.tgt = (latSpace.ghostAc ..).act
      (ghostGauge.rat g) (latSpace.std R.p R.n R.E A) := by
  have e := (uBranch.full_witness h.ticket).endpoint
  change h.land.val.tgt = (latSpace.ghostAc ..).act _ ((uBranch.atlas ..).app h.ticket).base at e
  rw [e,h.atlas_ticket,h.marker_ticket,fileSlot_base]

lemma land_steps :
    h.land.val =
      Chain.pt ((VertexData.map (R.unjet A) (x i)).steps.gauge (Gauge.ghost (R.ratF A g))) := by
  rw [land_path]
  change (chain.ghostAc ..).act (ghostGauge.pt _)
    ((S.run S.fits_max ≫ S.locate ⊤ i).app x) = _
  rw [locate_top,chain.ghost_pt]

end Shape.Mark

lemma Ground.rat_ratConst (G : Ground) (A : G.Alg) [PerfectRing A G.p] (j : G.J) :
    ghostGauge.rat (G.ratConst A j) = J.point A j :=
  ghostGauge.rat_map (unitMap A) (J.gauge j)

namespace Shape.Mark

lemma land_shift {i : R.I} {x : S.atlas ⊤ A} {g : R.RatGauge A}
    (h : S.Mark x i g) (j : R.J) :
    (h.shift j).land = (marked.translate j _).app h.land := by
  refine Subtype.ext ?_
  change _ = (chain.ghostAc ..).act (J.point A j) h.land.val
  rw [land_path,land_path,map_mul,R.ratConst_F,map_mul,R.rat_ratConst,Gr.Ac.mul_act]

end Shape.Mark

namespace Shape

variable (S)

def translatePole (j : R.JAll) : S.poles ⟶ S.poles :=
  S.hallMap fun i => marked.translate (j i) _

@[simp]
lemma translatePole_one : S.translatePole 1 = 𝟙 _ := by simp [translatePole,marked.translate_one]

lemma translatePole_mul (j j' : R.JAll) :
    S.translatePole (j*j') = S.translatePole j' ≫ S.translatePole j := by
  simp [translatePole,marked.translate_mul,hallMap_comp]

instance (j : R.JAll) : IsIso (S.translatePole j) :=
  ⟨S.translatePole j⁻¹, by simp [← translatePole_mul], by simp [← translatePole_mul]⟩

end Shape

namespace Badge

variable (b : Badge S A)

lemma pole_land (i : R.I) : b.pole.1 i = (b.mark i).land := rfl

lemma pole_aux : b.pole.2 = ((S.run S.fits_max).app b.data).2 := rfl

lemma pole_smul (j : R.JAll) : (j • b).pole = (S.translatePole j).app b.pole :=
  Prod.ext (funext fun i => (b.mark i).land_shift (j i)) rfl

end Badge

namespace Shape

variable (S)

omit [PerfectRing A R.p]

def PoleBound (x : S.poles A) (a : ℕ) : Prop :=
  ∀ i, (S.coreSub a i).mem (x.1 i)

namespace PoleBound

variable {S} {x : S.poles A} {a b : ℕ}

lemma mono (h : S.PoleBound x a) (e : a ≤ b) : S.PoleBound x b :=
  fun i => Within.mono (h i) e

def lift (h : S.PoleBound x a) : S.cores a A :=
  (fun i => ⟨_,h i⟩,x.2)

lemma coreIncl_lift (h : S.PoleBound x a) :
    (S.coreIncl a).app h.lift = x := rfl

end PoleBound

lemma exists_poleBound (x : S.poles A) : ∃ a, S.PoleBound x a := by
  choose a ha using fun i => (marked.isMarked (x.1 i)).finite
  exact ⟨Finset.univ.sup a,fun i => Within.mono (ha i) (Finset.le_sup (Finset.mem_univ i))⟩

lemma withinCores_pt (f : pt R.k ⟶ S.poles) : ∃ a, S.WithinCores f a := by
  obtain ⟨a,h⟩ := S.exists_poleBound (f.app (A := baseAlg _) ())
  refine ⟨a, fun B _ => ?_⟩
  change S.PoleBound (f.app ((pt R.k).map (fromBase B) ())) a
  erw [Hom.naturality, ← h.coreIncl_lift, ← Hom.naturality]
  exact fun i => S.withinCores_incl a _ i

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
