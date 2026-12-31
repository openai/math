module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lighting
public import OAI.NumberTheory.Langlands.CubeGap
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Swap
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ConeCost
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Air

/-! Amplifying cuts on mixer batteries. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open PIT
open scoped Ac

variable {B : Bench} {p : Lamp B}

/-- Invariance via defect length difference for ν. -/
lemma amplified_monic {X Y : p.C} {f : Mor X Y} (h : f.Monic) (U V : Sb X) :
    p.ν ((f.push U).defect (f.push V)) = p.ν (U.defect V) := by
  have g (U : Sb X) :
      len _ ((f.push U).defect (f.push V)) = len _ (U.defect V) := by
    rw [Lamp.len_defect, Lamp.len_defect, ← h.push_inf,
      Length.sb_push_monic _ h, Length.sb_push_monic _ h]
  have e : f ≫ₐ p.τ.app Y = p.τ.app X ≫ₐ f := p.τ.natural f
  rw [Lamp.ν_defect, Lamp.ν_defect, ← Mor.seq_push, e, Mor.seq_push, g, g]

namespace Boost

variable {X Y E : B.N} (G : B.N)

/-- Whisker and reassociate (for cuts). -/
def cut (A : p.Cut (X ⊗ₒ E)) : p.Cut (X ⊗ₒ (E ⊗ₒ G)) :=
  (p.eval.map (tAssoc ..).hom).push (p.wr A G)

/-- Whisker and reassociate (for arrows). -/
def map (f : Mor (p.eval (X ⊗ₒ E)) (p.eval (Y ⊗ₒ E))) :
    Mor (p.eval (X ⊗ₒ (E ⊗ₒ G))) (p.eval (Y ⊗ₒ (E ⊗ₒ G))) :=
  p.eval.map (tAssoc ..).inv ≫ₐ p.eye.active.wr f G ≫ₐ p.eval.map (tAssoc ..).hom

variable (g : p.Good) (A U : p.Cut (X ⊗ₒ E))
include g

lemma price :
    p.ν ((cut G A).defect (cut G U)) = p.ν (A.defect U) * B.rank G :=
  (amplified_monic (p.eval.map_isIso (tAssoc ..).hom_isIso).monic _ _).trans
    (g.ν_defect_wr _ _ _)

lemma map_cut (f : Mor (p.eval (X ⊗ₒ E)) (p.eval (Y ⊗ₒ E))) :
    (map G f).push (cut G A) = cut G (f.push A) := by
  rw [cut, map, ← Mor.seq_push, ← Mor.seq_assoc, ← AF.map_seq]
  simp only [IsoA.hom_inv, AF.map_aid, Mor.aid_seq, Mor.seq_push, cut, g.bright.wr_push]

lemma cut_wr (P : p.Cut X) :
    cut G (p.wr P E) = p.wr P (E ⊗ₒ G) :=
  g.bright.wr_assoc P _ _

lemma sup : cut G (A ⊔ U) = cut G A ⊔ cut G U := by
  simp only [cut, g.bright.wr_sup, Mor.push_sup]

lemma net {ι : Type*} (F : ι → p.Cut (X ⊗ₒ E)) (s : Finset ι) :
    cut G (s.sup F) = s.sup (fun i => cut G (F i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cut, g.bright.wr_bot]
  | @insert _ _ _ ih => rw [Finset.sup_insert, Finset.sup_insert, sup G g, ih]

end Boost
end OAI.NumberTheory.Langlands.LatticeModifications.Clerk

/-!
# Carrying cuts by a battery to a speaker
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open PIT Supply Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} {L : Lamps M} (r : PIT.Station I)
variable (G : Battery M)

/-- Speaker built with boosted battery (mixer tensored with G). -/
def rider (E : Battery M) (A : I → Tokens) : Client M :=
  ⟨A, fun i => E i ⊗ₒ G i⟩

/-- G bought for mass c. -/
abbrev Sale (m : I → Marker) (c : ℝ) :=
  ∀ i, (M.bench i).rank (G i) * r.unit m i = c

variable {G r} {E : Battery M} {A B : I → Tokens} {m : I → Marker} {c : ℝ}

lemma Sale.speaking {x} (s : Sale r G m c) (a : OrdMark r x A m)
    (one : ∀ᶠ i in r.U.f, (M.bench i).rank (E i) = 1) :
    Speaking r x (rider G E A) m c where
  ord := a
  mass := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [one] with i hi
    change c = (M.bench i).rank (E i ⊗ₒ G i) * _
    rw [Bench.rank_tensor, hi, one_mul, s i]

variable [Serre.Available.{0}] (r G)

/-- Whisker plus fuse (for cuts). -/
def loft {A : I → Tokens}
    (P : ∀ i, (L i).Cut (M.V i (A i) ⊗ₒ E i)) :
    Sb (voice r L (rider G E A)) :=
  (room r L).fuse.cut (fun i => Boost.cut (G i) (P i))

/-- Whisker plus fuse (for the mixer edge). -/
abbrev haul (L : Lamps M) (r : PIT.Station I) (G : Battery M)
    {Y : I → Tokens} (o : StepOp Y E) (A B : I → Tokens) :
    Mor (voice r L (rider G E A)) (voice r L (rider G E B)) :=
  (room r L).fuse.map fun i => Boost.map (G i) (o.spin L i (A i) (B i))

variable (good : ∀ i, (L i).Good)
include good

/-- Extension of the loft from raw annual cuts:
gives back speaker cuts on plates. -/
lemma loft_heard (A : I → Tokens) (E : Battery M) (P : Plate L) :
    loft r G (fun i => P.wr i (A i) (E i)) = heard r (rider G E A) P := by
  refine congrArg (room r L).fuse.cut (funext fun i => ?_)
  exact Boost.cut_wr _ (good i) _

lemma loft_push {Y : I → Tokens} (o : StepOp Y E) (A B : I → Tokens) (P : Plate L) :
    loft r G (fun i => o.push P i (A i) (B i)) =
      (haul L r G o A B).push (heard r (rider G E A) P) := by
  rw [← loft_heard r G good]
  refine Eq.trans ?_ ((room r L).fuse.cut_push _ _)
  exact congrArg (room r L).fuse.cut (funext fun i => (Boost.map_cut _ (good i) ..).symm)

variable (P Q : ∀ i, (L i).Cut (M.V i (A i) ⊗ₒ E i))

lemma loft_sup :
    loft r G (fun i => P i ⊔ Q i) = loft r G P ⊔ loft r G Q :=
  (congrArg (room r L).fuse.cut (funext fun i => Boost.sup _ (good i) _ _)).trans
    ((room r L).fuse.cut_sup _ _)

lemma loft_net {ι : Type} (s : Finset ι)
    (F : ι → ∀ i, (L i).Cut (M.V i (A i) ⊗ₒ E i)) :
    loft r G (fun i => s.sup (fun j => F j i)) =
      s.sup (fun j => loft r G (F j)) :=
  (congrArg (room r L).fuse.cut (funext fun i => Boost.net _ (good i) _ _)).trans
    ((room r L).fuse.cut_finset_sup _ _)

variable {r G}

omit [Serre.Available] in
private lemma worth (s : Sale r G m c) (i : I) :
    (L i).ν ((Boost.cut (G i) (P i)).defect (Boost.cut (G i) (Q i))) =
      c * ((L i).ν ((P i).defect (Q i)) / r.unit m i) := by
  have u := (r.s i).unit_pos (m i)
  change 0 < r.unit m i at u
  rw [Boost.price _ (good i), ← s i]
  field_simp

/-- A defect dying in marker units dies after the loft. -/
lemma Sale.le (s : Sale r G m c) (le : Ble r L m P Q) :
    loft r G P ≤ loft r G Q := by
  apply (subtle_iff_air ..).mp
  unfold Subtle Thin
  unfold Ble PIT.Small at le
  rw [← mul_zero c]
  exact (le.const_mul c).congr (fun i => (worth good P Q s i).symm)

/-- An upper bound before taking years gives a bound on fused ν. -/
lemma Sale.cost_le (s : Sale r G m c) {ε}
    (le : ∀ᶠ i in r.U.f, c * ((L i).ν ((P i).defect (Q i)) / r.unit m i) ≤ ε) :
    (room r L).ν ((loft r G P).defect (loft r G Q)) ≤ ENNReal.ofReal ε := by
  erw [loft, loft, Fog.ν_cut_defect]
  apply (air r L).ν_le
  erw [haze.cost_eq r.U (fun i => (L i).film)]
  exact le.mono fun i h => (worth good P Q s i).le.trans h

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
