/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Seal
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Caravan
public import OAI.NumberTheory.RankCircuits.SQ.Eng.Routes
public import OAI.NumberTheory.RankCircuits.Rectangle.LensOn
public import OAI.NumberTheory.RankCircuits.Assembly.Tilt

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096


namespace Cab
open SQ Eng Pas Collision

section
omit [PlaceAPI]
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y : C.Obj}

private lemma epi_bijective (a : X.Aut) {f : X ⟶ₕ Y} (e : f.Surjective) {b : Y.End}
    (h : b.comp f = f.comp a.hom) : b.Bijective := by
  have s : (b.comp f).Surjective := h ▸ e.comp a.surjective
  refine Hom.Surjective.bijective (Hom.surjective_iff.mpr fun y => ?_) le_rfl
  obtain ⟨x,rfl⟩ := Hom.surjective_iff.mp s y
  exact ⟨f x,(Hom.comp_apply ..).symm⟩

private lemma polar_move (v : X.Aut) (d e) (A B S T : X.Flag) :
    Board.polar d e (v.move A).unitPt (v.move B).unitPt (v.move S).unitPt (v.move T).unitPt =
    Board.polar d e A.unitPt B.unitPt S.unitPt T.unitPt := by
  simp only [Board.polar, ← view_unitPt, ← Arena.Obj.Iso.map_shift,
    Arena.Obj.Iso.d,Arena.Obj.Iso.d₁]

end

variable {I : Type} {Q : Board z.main I} {k : Setup z.main}

omit [PlaceAPI] in
lemma rate_mast (e : Q.Edge k) (hp : TestPrime z.E e.p) (T : Torch z)
    {w : Steps z} (h : LoadsRaw w) (y L : Q.Flags) (r) :
    e.rate (fun i => T.mast (Q.s i) w • y i) (fun i => T.mast (Q.s i) w • L i) r =
    e.rate y L r := by
  have mode : z.main.PilotMode .canon := by
    simp [Station.PilotMode]; trop
  have d : Landing z (Q.s e.low) e.p .canon := ⟨e.lowLive,e.has,hp,mode⟩
  have f : Landing z (Q.s e.high) e.p .canon := ⟨e.highLive,e.has,hp,mode⟩
  have ls := z.main.loOn_surj (e.pair r) d.slot (e.sub_lo r).le
  have hs := z.main.hiOn_surj (e.pair r) f.slot (e.sub_hi r).le
  have ok : z.main.OkLocal (z.main.vertical e.p (T.vertical (T.flag w))) := by
    have g := ((T.flag_cooled hp w).unitLocal T hp).1
    rw [Torch.branch_uniform] at g
    exact g
  obtain ⟨v,l,g⟩ : ∃ v : (e.node r).Aut,
        Across (z.main.loOn (e.lo r) (e.hi r) _ e.p) (d.deck.mast T w) v ∧
        Across (z.main.hiOn (e.lo r) (e.hi r) _ e.p) (f.deck.mast T w) v := by
    obtain ⟨a,b⟩ := z.main.beam_commOn (e.pair r) d.slot (e.sub_lo r).le
      f.slot (e.sub_hi r).le ok ok (z.main.coherent_vertical ..)
      (z.main.coherent_vertical ..) (by standardize; intros; rfl)
    let A := z.main.vertical e.p (T.vertical (T.flag w))
    let b₀ := z.main.beam (e.lo r) (e.hi r) e.p A A
    let q := z.main.loOn (e.lo r) (e.hi r) (Q.s e.low) e.p
    have low : b₀.comp q = q.comp (d.deck.mast T w).hom := by
      rw [Deck.mast_hom]; exact a
    refine ⟨⟨b₀, epi_bijective _ ls low⟩, low.symm, ?_⟩
    rw [Across,Deck.mast_hom]; exact b.symm
  have low (A) : (e.readLow r).map (T.mast (Q.s e.low) w • A) =
      v.move ((e.readLow r).map A) := by
    have eqn (B) : (e.readLow r).map B = ls.push (z.main.dyHome (Q.s e.low) e.p .canon B) := by
      ext1
      rw [CutMap.cut_map,Hom.Surjective.cut_push,z.main.cut_dyHome _ e.has]
      rfl
    rw [eqn,eqn,(d.taxi_mast T h).dy]
    exact l.push ls _
  have high (A) : (e.readHigh r).map (T.mast (Q.s e.high) w • A) =
      v.move ((e.readHigh r).map A) := by
    have eqn (B) : (e.readHigh r).map B = hs.push (z.main.dyHome (Q.s e.high) e.p .canon B) := by
      ext1
      rw [CutMap.cut_map,Hom.Surjective.cut_push,z.main.cut_dyHome _ e.has]
      rfl
    rw [eqn,eqn,(f.taxi_mast T h).dy]
    exact g.push hs _
  rw [Board.Edge.rate,low,high,low,high,polar_move]
  rfl

lemma reward_seal {E} [Fintype E] (r : Q.Routes k E)
    (hp : ∀ i, TestPrime z.E (r.edge i).p) (y L : Q.Flags)
    (F : Cab z) (d : Recipe) (q : Strip) (j : d.Reg) {ε} (pe : Eps ε) :
    r.reward ((F.seal d q j pe).localFlags y) ((F.seal d q j pe).localFlags L)
    = r.reward y L := by
  unfold Board.Routes.reward
  refine Finset.sum_congr rfl fun i _ => ?_
  have g : (r.edge i).rate ((F.seal d q j pe).localFlags y) ((F.seal d q j pe).localFlags L)
      = (r.edge i).rate y L :=
    funext (rate_mast (r.edge i) (hp i) F.torch (F.word_load _ _ _ _ pe) y L)
  rw [Board.Edge.reward,Board.Edge.reward,g]
