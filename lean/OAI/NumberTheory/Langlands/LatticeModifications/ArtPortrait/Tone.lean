module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Filter
public import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.MarginPlan
public import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Margin

import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-! Ampleness tests for rational classes. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait

open AG Space _root_.CategoryTheory

section
variable {k : Type} [Field k] {X Y : Space k} {y : PrismHue Y}
variable [AmpleAPI]

lemma Bright.ample (h : Bright y) {L : ELine (GD.discrete Y)}
    {n : ℕ} (hn : 0 < n) (e : EPicR.cls L = n • y) : Ample L.val := by
  obtain ⟨m,hm,M,a,f⟩ := h
  have eq : RealCoeff.of (n • M.cls) = RealCoeff.of (m • L.cls) := by
    rw [map_nsmul, map_nsmul]
    unfold EPicR.cls at e f
    rw [e,f,smul_comm]
  obtain ⟨t,ht,r⟩ := RealCoeff.of_eq_of.mp eq
  rw [← mul_smul, ← mul_smul] at r
  have pic := congrArg (EPic.forget _) r
  have line : (M.val.pow ↑(t*n : ℕ)).cls = (L.val.pow ↑(t*m : ℕ)).cls := by
    simpa only [QC.Line.cls_pow,natCast_zsmul,map_nsmul,EPic.forget_cls] using pic
  obtain ⟨i⟩ := (QC.Line.cls_eq_iff ..).mp line
  exact ((a.pow (by positivity)).of_iso i).of_pow (by positivity)

lemma Bright.pull (h : Bright y) {f : X ⟶ Y} (c : ClosedImm f) : Bright (tint f y) := by
  obtain ⟨n,hn,L,a,e⟩ := h
  exact ⟨n,hn,L.pull (GD.fromDiscrete _ f),a.pull c.affine.quasiAffine,
    by rw [tint,← map_nsmul,← e,EPicR.pull_cls]⟩

lemma bright_components (g : Glue)
    (n : ℕ) [Fact n.Prime] [IsAlgClosed k] [CharP k n] [PerfectRing k n]
    (p : House Y) (r : RealCoeff.Rational y)
    (h : ∀ Z ∈ irreducibleComponents Y.Pt, Bright (tint (Y.red Z).ι y)) : Bright y := by
  obtain ⟨m,hm,b,e⟩ := r
  have t : EPicR.cls b.rep = m • y := by rw [EPicR.cls,EPic.cls_rep,e]
  refine ⟨m,hm,b.rep,g (p := n) p.qcSep p.closed (p.charted n) _ ?_,t⟩
  intro Z hz
  exact (h Z hz).ample (L := b.rep.pull (GD.fromDiscrete _ (Y.red Z).ι)) hm (by
    rw [tint,← map_nsmul,← t,EPicR.pull_cls])

end

open Wall Shape

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S}
variable {Y : Special O} {A B : R.Alg}

variable {p : Scene Y D} {x : EPicR p.s.gd} {y : PrismHue p.Plate}

lemma Matches.rational (m : Matches p x y) (h : Display p) (r : RealCoeff.Rational x) :
    RealCoeff.Rational y := by
  have t : RealCoeff.Rational (EPicR.pull (relay p.piece.gd) y) := by
    rw [m]
    exact r.map _
  obtain ⟨n,hn,b,e⟩ := t
  obtain ⟨a,rfl⟩ := h.pic.2 b
  exact ⟨n,hn,a,h.picR.1 (by rw [map_nsmul,EPicR.pull_of,e])⟩

lemma Matches.sunny (m : Matches p x y) (h : Bright y) : Sunny p x := by
  obtain ⟨n,hn,L,a,e⟩ := h
  exact ⟨n,hn,L,a,by rw [e,map_nsmul,m]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait
