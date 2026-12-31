module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Rind
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Halo
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Soil

/-!
# Template ideals matching on test links, final harvest proof
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Crewed

variable {R : Roster} {S : Shape R} {O P : Layer S}

namespace Crewed
open QIdeal.Stamp

section
variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
  {t : Parameter G}

lemma ideal_ext_zero {I J : QIdeal X}
    (h : ∀ ⦃A⦄ (x : X A), I.val x = ⊥ ↔ J.val x = ⊥) : I = J := by
  refine QIdeal.ext fun {A} x => ?_
  have t (K : Ideal A) : I.val x ≤ K ↔ J.val x ≤ K := by
    let f : A ⟶ CommAlgCat.of k (A ⧸ K) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k K)
    have e : RingHom.ker f.hom = K := Ideal.Quotient.mkₐ_ker k K
    specialize h (X.map f x)
    rwa [I.naturality,J.naturality,Ideal.map_eq_bot_iff_le_ker,
      Ideal.map_eq_bot_iff_le_ker,e] at h
  exact le_antisymm ((t _).mpr le_rfl) ((t _).mp le_rfl)

lemma pattern_unique (r : t.Regular)
    {L M : VLine t} {s : L.Sec} {u : M.Sec}
    (hs : L.Extends s) (hu : M.Extends u)
    (e : L.div = M.div) :
    (ofSec L.line.val s).ideal = (ofSec M.line.val u).ideal := by
  obtain ⟨i,hi⟩ := (VLine.div_eq_iff ..).mp e
  obtain rfl := (hs.map i.hom hi).unique hu r
  refine ideal_ext_zero fun {A} x => ?_
  let j := (EQC.forget _).mapIso i
  have inj : Function.Injective (j.hom.appL x) :=
    Function.LeftInverse.injective (QC.inv_hom_app j x)
  rw [val_ofSec_bot,val_ofSec_bot]
  exact (map_eq_zero_iff (j.hom.appL x) inj).symm

structure Pattern (d : VDiv t) (I : QIdeal X) : Prop where
  image : ∃ L : VLine t, L.div = d ∧ ∃ s : L.Sec,
    L.Extends s ∧ (ofSec L.line.val s).ideal = I

lemma pattern {d : VDiv t} (h : d.Effective) : ∃ I, Pattern d I := by
  induction d using VDiv.inductionOn with
  | div L =>
    obtain ⟨s,hs⟩ := VDiv.effective_div.mp h
    exact ⟨_,⟨L,rfl,s,hs,rfl⟩⟩

namespace Pattern
variable {d : VDiv t} {I : QIdeal X} (p : Pattern d I)
include p

lemma pull {u : Parameter H} {f : Y ⟶ X} (a : H.Map G f) (h : u.Away t f) :
    Pattern (VDiv.pull a h d) (I.pull f) := by
  obtain ⟨L,rfl,s,hs,rfl⟩ := p.image
  exact ⟨⟨_,(VDiv.pull_div ..).symm,_,hs.pull a h,rfl⟩⟩

lemma barePull {u : Parameter H} {f : Y ⟶ X} (h : u.Away t f) :
    Pattern (VDiv.barePull h d) (I.pull f) := p.pull ..

lemma unique {e} {J} (r : t.Regular) (q : Pattern e J) (h : d = e) : I = J := by
  obtain ⟨L,rfl,s,hs,rfl⟩ := p.image
  obtain ⟨M,rfl,u,hu,rfl⟩ := q.image
  exact pattern_unique r hs hu h

lemma height : VHeight.ofIdeal t I = VHeight.ofDiv t d := by
  obtain ⟨L,rfl,s,hs,rfl⟩ := p.image
  exact VHeight.ofIdeal_stamp hs

lemma fg : I.FG := by
  obtain ⟨L,rfl,s,hs,rfl⟩ := p.image
  exact QIdeal.Stamp.fg _

lemma vanishing (r : t.Regular) : I.vanishing ⊆ t.sec.zeroSet := by
  obtain ⟨L,rfl,s,hs,rfl⟩ := p.image
  have e : (ofSec L.line.val s).ideal.vanishing = L.div.supp := by
    rw [hs.supp r,s.zeroSet_eq, ← good_ofSec L.line.val s]
    exact (compl_compl _).symm
  rw [e]
  exact (VDiv.effective_div.mpr ⟨s,hs⟩).subset r

end Pattern
end

variable [ClimateAPI S] [LinkAPI R.toGround] [ChartedAPI R.k] {M : Farm O}

lemma Pattern.matching (m : M.Climate) {d : VDiv M.param} {I}
    (p : Pattern d I) {L} (h : M.Test L) :
    I.pull L.src = I.pull L.dst := by
  have e := (m.joint h).agree m.toClean (VDiv.bare d)
  have pb : Pattern (VDiv.bare d) I := p.barePull (f := 𝟙 _) (fun _ _ => id)
  exact (pb.barePull L.away).unique ⟨h.charted.reduced,h.dense⟩
    (pb.barePull h.toFine.away) e

lemma proveRind [StampAPI] [RakeAPI R.toGround] [TinyAPI R.k] [AmpleAPI] [GD.TileAPI R.k] :
    Rind S where
  split {B} h i d e hd he := by
    obtain ⟨I,p⟩ := pattern hd
    obtain ⟨J,q⟩ := pattern he
    have m := h.climate i
    have r := m.good.toRegular
    have hI : (B.M i).job.nz ⊆ I.good :=
      Set.compl_subset_compl.mpr (p.vanishing r)
    have w : Weed (B.M i).job (I ⊔ J) :=
      ⟨p.fg.sup q.fg,hI.trans (QIdeal.good_mono le_sup_left)⟩
    obtain ⟨s, -, t, rise⟩ := exchange h i
    obtain ⟨j,f,a,D,b⟩ := rise w (by
      intro L l
      rw [QIdeal.pull_sup,QIdeal.pull_sup,p.matching m (t L l),q.matching m (t L l)])
    exact ⟨j,_,a,f.ok (h.climate j).good.toRegular r,
      _,b.vert.effective,fee_min f p.fg (p.vanishing r) q.fg (q.vanishing r)
        b.height p.height q.height⟩
  tiny h day i J l := by
    obtain ⟨j,_,g,_,_,p,e⟩ := trace_win h i l
    exact ⟨j,_,g,_,p.vert.effective,p.claims (day j).good.toRegular e,
      p.virtue (h.climate i) (h.climate j) (day i)⟩

lemma proveHarvestAPI [StampAPI] [RakeAPI R.toGround] [TinyAPI R.k] [AmpleAPI] [GD.TileAPI R.k] :
    HarvestAPI S where
  policy h fil pos day tr := {
    toFiltered := fil
    positive := pos
    day := day
    transfer := fun m => tr m
    split i := split_integer h i (proveRind.split h i)
    tiny i J l :=
      let ⟨j,_,g,_,_,c,v⟩ := proveRind.tiny h day i J l
      ⟨j,_,g,_,c,v⟩
    tuple := by
      intro i _ _ l U hl
      obtain ⟨a,rfl,rfl⟩ := lantern hl
      obtain ⟨j,_,g,_,_,p,⟨s⟩⟩ := illuminate h i a
      exact ⟨j,_,g,_,_,_,s.fractions p (h.climate j),
        p.virtue (h.climate i) (h.climate j) (day i)⟩
  }

end Crewed
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
