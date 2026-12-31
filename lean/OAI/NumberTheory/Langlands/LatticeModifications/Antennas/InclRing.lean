module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.InclLeg
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Knock
public import OAI.NumberTheory.Langlands.LatticeModifications.SlideView

/-! # Hearing inclusion -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

section

open Emission

variable {G H : Graph} (f : G.Map H) {T C : Type} [SmallCategory T] [SmallCategory C]
variable {R : Roll G T C} {S : Roll H T C}

def matchYoke (m : (S.pre f).Match R) : (straight f).Yoke R S where
  iso i t h _ := (m.iso i t h).symm
  natural i t u k h _ h' _ := by
    change _ ≫ (m.iso i u h').inv = (m.iso i t h).inv ≫ (S.pre f).map i k
    rw [← cancel_epi (m.iso i t h).hom, ← m.test_assoc i k h h', Iso.hom_inv_id_assoc,
      Iso.hom_inv_id, Category.comp_id]
  isIso _ _ _ _ _ _ _ := inferInstanceAs (IsIso (𝟙 _))
  commute {i j} e _ t h _ h' _ := by
    change 𝟙 _ ≫ (m.iso i t h).hom ≫ _ ≫ (m.iso j t h').inv = (S.pre f).stroke e t
    rw [Category.id_comp, ← m.edge_assoc e t h h', Iso.hom_inv_id, Category.comp_id]

def matchPre {Q : Roll H T C} (m : S.Match Q) : (S.pre f).Match (Q.pre f) where
  live := m.live
  iso i := m.iso (f.obj i)
  test i := m.test (f.obj i)
  edge e := m.edge (f.map e)

end

open PIT Probe Emission Supply

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
variable {F : Face} {m n : S.Records}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F}

namespace InclLeg

variable {α : house x U F m ⟶ house x U F n}
variable (g : InclLeg α) (l : InclDial x U F m n d s)

abbrev common (_g : InclLeg α) :=
  (bill x U F m).reader.heart

/-- The left pole with no override. -/
abbrev pole : Pole x U F m d s g.common := ⟨l.src,.id _⟩

lemma lit : (g.pole l).Lit := AF.scales_id _

abbrev rightFee : Roll (net x U F n) (Line ℚ d) g.common.C :=
  off x U F n l.tgt (stamp x U F m n)

/-- Yoke without any kick. -/
def yoke : (straight g.inc.graph).Yoke (g.pole l).log (g.rightFee l) :=
  let sl := (g.slider l).view ((g.atLeft l.src).loaded g.setup) (x.viewer m)
    (fun _ _ => id)
  let f := row x U F m
  let r := logbook (bill x U F m) l.src
  let q := (Abacus.mk (stamp x U F m n) l.tgt.ruler).roll (bill x U F n)
  matchYoke _ <| matchPre f (Q := r) (S := q.pre (g.inc.seeds F.plainHead.eff)) sl

abbrev RightKnock :=
  Knock x U F n l.tgt (stamp x U F m n) g.common (.id _)

variable (k : g.RightKnock l)
variable (ok : ∀ v, k.reel.ok (g.inc.graph.obj v))

abbrev contact : Contact (g.pole l).log k.pole.log :=
  ringContact (.id _) (Reel.refl _) k.reel (fun _ => trivial) ok (g.yoke l)

theorem contact_iso (v : (net x U F m).Obj) (t h j) :
    (g.contact l k ok).iso v t h j =
    (g.yoke l).iso v t h (k.reel.live (ok v) j) ≪≫
      (k.reel.iso (ok v) j).symm :=
  Iso.refl_trans _

theorem audible [PricingAPI] [PrismLaw]
    (e : Sunny s) (hx : Powered x U F m) (hy : Powered x U F n) :
    Audible α (g.contact l k ok) :=
  g.linked.audible e hx hy (g.lit l) k.lit _

open ULPlan Filter
include g

/-- Pointwise old-new raw values at the wing agree almost everywhere. -/
lemma sameYear (v : (net x U F m).Obj) (t) :
    ∀ᶠ i in U.f,
      (x.viewer m).obj
        (((bill x U F m).stamp.batch.mul v.val.box).mul (l.src.reel.packet t)) i =
      (x.viewer n).obj
        (((stamp x U F m n).batch.mul v.val.box).mul (l.tgt.reel.packet t)) i :=
  ((g.slider l).view_ae ((g.atLeft l.src).loaded g.setup) (x.viewer m)
    (v,0) t).mono fun _ => Eq.symm

lemma yoke_iso (v : (net x U F m).Obj) (t h j) :
    (g.yoke l).iso v t h j =
    jumpIso (rankedJump (g.sameYear l v t)) := rfl

end InclLeg

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
