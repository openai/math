module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rotary.Pitman
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPerfect
import OAI.NumberTheory.Langlands.LatticeModifications.ChainPerfect

/-! Over both suffixes, on a return. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rotary
open AG Space uBranch
open scoped Stroke

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type}

open returnLeg
namespace Ratchet

variable {v : List (Step n E)} {l m : ℕ} (r : Ratchet p k v l m)
variable (σ : E ≃ E) (u : List (Step n E)) [Finite E]

def post : uAtlas p k σ (roll σ u v) m ⟶ r.low.gd.arr :=
  pb.lift (clutch ..) (drop .. ≫ pilot ..)
    (by
      rw [Category.assoc,pilot_src,drop_snd]
      exact returnLeg.start)

def deck : uAtlas p k σ (roll σ u v) m ⟶ bed p k σ u v :=
  pb.lift (r.post σ u ≫ r.low.gd.tgt) (drop ..) (Space.hom_ext fun _ x =>
    (r.low.map.tgt ((r.post σ u).app x)).symm.trans x.finish)

abbrev shift := uAtlas.rotate p k σ u v r.room

variable {A : CommAlgCat.{0} k}

lemma pilot_shift (x : uAtlas p k σ (u++v) l A) :
    (r.shift σ u ≫ drop .. ≫ pilot ..).app x = uAtlas.turn r.room x := by
  change (inv (chain.F ..)).app ((uAtlas.rotate ..).app x).path.left = _
  rw [uAtlas.rotate_left,← comp_app,IsIso.hom_inv_id,id_app]

def peg : uAtlas p k σ (u++v) l ⟶ r.high.gd.arr :=
  pb.lift (clutch ..) (r.shift σ u ≫ drop .. ≫ pilot ..)
    (Space.hom_ext fun _ x => x.start.trans (by
      rw [comp_app,pilot_shift]
      exact (uAtlas.turn_tgt r.room x).symm))

open isoJet hiding comp_app

lemma peg_click : r.peg σ u ≫ r.click = r.shift σ u ≫ r.post σ u := by
  refine pb.hom_ext (Space.hom_ext fun _ x => ?_) rfl
  have : ZariskiSep (gd p k n E m).arr := inferInstanceAs (ZariskiSep (isoJet p k n E m))
  refine ZariskiSep.eq_of_locEq ((locally_gauge_src _ x.clutch x.start).mono ?_)
  rintro B φ ⟨g,h⟩
  rw [← Hom.naturality,← Hom.naturality]
  let y := (uAtlas ..).map φ x
  have e : y.clutch = ofGauge l y.base g := by rw [← map_clutch] at h; exact h.symm
  change isoJet.shift _ y.clutch ((r.shift .. ≫ drop .. ≫ pilot ..).app y).src _ =
    ((uAtlas.rotate ..).app y).clutch
  rw [uAtlas.rotate_clutch_ofGauge r.room y e]
  simp only [e,shift_ofGauge,pilot_shift,uAtlas.rotate_base]

lemma peg_tgt : r.peg σ u ≫ r.high.gd.tgt = path .. ≫ chain.right .. := by
  refine Space.hom_ext fun _ x => ?_
  change transport x.clutch ((r.shift .. ≫ drop .. ≫ pilot ..).app x) _ = x.path.right
  simp only [pilot_shift]

  have s : (gd p k n E l).src.app (uAtlas.backwards x) = x.path.right.tgt :=
    uAtlas.backwards_src x
  have e : (gd p k n E l).inv.app (uAtlas.backwards x) = x.clutch := by
    change (reverse ..).app ((reverse ..).app _) = _
    rw [← comp_app,reverse_reverse,id_app]
  simpa only [e] using!
    (r.high.inv_act (a := uAtlas.backwards x) (y := x.path.right) (h := s)
      (h' := by erw [r.high.app_act,GD.src_inv]))

abbrev upper := r.shift σ u ≫ r.deck σ u

lemma upper_right :
    r.upper σ u ≫ pb.fst .. = r.peg σ u ≫ r.high.gd.tgt := by
  change (r.shift .. ≫ r.post σ u) ≫ r.low.gd.tgt = _
  rw [← r.peg_click]
  exact Space.hom_ext fun _ _ => tgt_click _

lemma post_deck : r.post σ u ≫ r.low.gd.ends = r.deck σ u ≫ brow .. := rfl

lemma peg_upper : r.peg σ u ≫ r.high.gd.ends = r.upper σ u ≫ brow .. :=
  prod.hom_ext rfl (r.upper_right ..).symm

lemma upper_saddle : r.upper σ u ≫ saddle .. = drop .. := by
  refine pb.hom_ext (chain.append_ext ?_ ?_) ?_
  · change r.upper .. ≫ join .. ≫ chain.left .. = _
    erw [join,chain.append_left]
    exact Space.hom_ext fun _ x => uAtlas.rotate_right r.room x
  · rw [Category.assoc,Category.assoc,saddle_right,r.upper_right,r.peg_tgt]
    rfl
  · change r.shift .. ≫ drop .. ≫ pilot .. ≫ chain.tgt .. = _
    exact Space.hom_ext fun _ x => by
      change ((r.shift .. ≫ drop .. ≫ pilot ..).app x).tgt = x.base
      rw [r.pilot_shift,uAtlas.turn_tgt]

end OAI.NumberTheory.Langlands.LatticeModifications.Rotary.Ratchet
