module

public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesSwing
public import OAI.NumberTheory.Langlands.LatticeModifications.Rotate
import OAI.NumberTheory.Langlands.LatticeModifications.ChainPerfect
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPerfect

/-! Turn the suffix through a clutch. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rotary
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type}

structure Ratchet (_p : ℕ) (_k : Type) (v : List (Step n E)) (l m : ℕ) : Prop where
  room : uAtlas.Room v m l
  reaches : JetReaches m v
  pos : 0 < m

namespace Ratchet

variable {v : List (Step n E)} {l m : ℕ} (r : Ratchet p k v l m)

open isoJet hiding comp_app

variable {A B : CommAlgCat.{0} k}

include r in
omit [Fact p.Prime] [Field k] [ZeroCast k p] [PerfectRing k p] in
lemma high_reaches : JetReaches l v := r.reaches.trans r.room.le

include r in
lemma can {c : chain p k v A} {j : isoJet p k n E l A}
    (e : (src ..).app j = c.tgt) : CanTransport j c := by
  have s : CanTransport j ((chain.rev ..).app c) := canTransport e (by
    simpa using r.high_reaches)
  intro i
  by_cases h : v.length ≤ i
  · rw [c.v_last i h]; exact s.src
  have w := s (v.length-i)
  change CanCarry j (c.v (v.length-(v.length-i))) at w
  simpa only [Nat.sub_sub_self (show i ≤ v.length by omega)] using w

variable [Finite E]

def low : (gd p k n E m).Action (chain.src p k v) :=
  chain.jetAction p k r.reaches

def high : (gd p k n E l).Action (chain.tgt p k v) where
  act j c e := transport j c (r.can e)
  app_act j c e := (carry_congr rfl e.symm ..).trans (carry_src (canCarry_src j))
  act_map _ _ _ _ := (map_transport ..).symm
  act_id := by
    intro A L c e
    change transport ((isoJet.refl ..).app L) c _ = _
    simp only [← ofGauge_one,transport_ofGauge,Gr.Ac.one_act]
  act_comp _ _ _ _ _ := transport_follow ..

variable {r}

lemma can_shift (a : r.high.gd.arr A) :
    CanShift m a.val.1 a.val.2.src :=
  ⟨_,by rw [show (src ..).app _ = _ from a.property]; exact (chain.near _).symm,r.room⟩

variable (r)

def click : r.high.gd.arr ⟶ r.low.gd.arr where
  app a := ⟨(shift _ _ _ (can_shift a),a.val.2),src_shift ..⟩
  naturality _ _ := Subtype.ext (Prod.ext (map_shift ..).symm rfl)

variable {r}

set_option backward.isDefEq.respectTransparency.types false in
lemma tgt_click (a : r.high.gd.arr A) :
    r.low.gd.tgt.app (r.click.app a) = r.high.gd.tgt.app a := by
  change transport (shift _ _ _ (can_shift a)) _ _ = transport _ _ _
  refine ZariskiSep.eq_of_locEq ((locally_gauge a.val.1).mono ?_)
  rintro B φ ⟨_,_,x⟩
  simp only [map_transport,map_shift, ← x, shift_ofGauge, transport_ofGauge]
  rfl

variable (r)

set_option backward.isDefEq.respectTransparency.types false in
def tick : GD.Map r.high.gd r.low.gd (𝟙 _) where
  arr := r.click
  src _ := rfl
  tgt _ := tgt_click _
  comp a b e := by
    refine Subtype.ext (Prod.ext ?_ rfl)
    change shift _ (follow _ _ _) _ _ = follow (shift _ _ _ _) (shift _ _ _ _) _
    refine ZariskiSep.eq_of_locEq (((locally_gauge a.val.1).and (locally_gauge b.val.1)).mono ?_)
    rintro B φ ⟨⟨_,_,x⟩,⟨_,_,y⟩⟩
    simp only [map_follow,map_shift, ← x,← y,follow_ofGauge,shift_ofGauge]
    rfl

lemma surj : ZarSurj r.click := by
  intro A x
  refine (locally_gauge x.val.1).mono ?_
  rintro B φ ⟨L,g,y⟩
  let c := (chain ..).map φ x.val.2
  have e : c.src = L := by
    erw [← src_ofGauge (l := (m : ℕ∞)) L g,y,Hom.naturality]
    exact congrArg ((latSpace p k n E).map φ) x.property.symm
  exact ⟨⟨(ofGauge _ c.tgt g,c),src_ofGauge ..⟩,Subtype.ext (Prod.ext
    ((shift_ofGauge ..).trans (by rw [e]; exact y)) rfl)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Rotary.Ratchet
