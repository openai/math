module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedGrowth
import OAI.NumberTheory.Langlands.SpacePullback

/-! # Both descriptions of the branch over the root -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch
open AG Space isoJet

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {w : List (Step n E)}
  {X Y : Space k} {A B : CommAlgCat.{0} k} {a : ℕ} {t l m : ℕ∞}

private lemma inj {G : Space k} [Gr G] (α : Gr.Ac G X) (x : G A) :
    Function.Injective (α.act x) :=
  Function.LeftInverse.injective (g := α.act x⁻¹) (fun _ => by
    rw [← α.mul_act, inv_mul_cancel, α.one_act])

private lemma cartesian {Y P Z : Space k} {p : P ⟶ X} {q : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z}
    [ZariskiSep X] [ZariskiSep Y] [Zariski P]
    (rel : ∀ {A}, X A → Prop)
    (enough : ∀ {A} (x : X A), ZLocal A fun φ => rel (X.map φ x))
    (comm : p ≫ f = q ≫ g)
    (ext : ∀ ⦃A⦄ ⦃a b : P A⦄, p.app a = p.app b → q.app a = q.app b →
      rel (p.app a) → a = b)
    (lift : ∀ ⦃A⦄ (x : X A) (y : Y A), f.app x = g.app y → rel x →
      ∃ a : P A, p.app a = x ∧ q.app a = y) :
    IsPullback p q f g := by
  have H {A} {a b : P A} (hp : p.app a = p.app b) (hq : q.app a = q.app b) : a = b :=
    ZariskiSep.eq_of_locEq ((enough (p.app a)).mono fun φ h => ext
      (by rw [p.naturality,p.naturality,hp])
      (by rw [q.naturality,q.naturality,hq]) (by rwa [p.naturality]))
  refine isPullback_of_app comm @H ?_
  intro A x y hp
  have cover := (enough x).mono fun φ h => lift _ (Y.map φ y)
    (by rw [f.naturality,g.naturality,hp]) h
  obtain ⟨a,ha⟩ := Zariski.exists_point _ (by
    rintro _ _ ψ _ _ ⟨i,j⟩; rw [p.naturality,q.naturality,i,j]; simp)
    (fun i j => H (i.1.trans j.1.symm) (i.2.trans j.2.symm)) cover
  refine ⟨a,ZariskiSep.eq_of_locEq (cover.mono ?_),ZariskiSep.eq_of_locEq (cover.mono ?_)⟩
  · rintro _ φ ⟨v,h⟩; rw [← p.naturality, ha _ v h]; exact h.1
  · rintro _ φ ⟨v,h⟩; rw [← q.naturality, ha _ v h]; exact h.2

end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {w : List (Step n E)}
  {X Y : Space k} {A B : CommAlgCat.{0} k} {a : ℕ} {t l m : ℕ∞}

namespace bounded
variable (p k σ w a)

def last : bounded p k σ w a ⟶ (ball p k n E a).space :=
  (ball ..).lift ((marked.piece ..).ι ≫ marked.forget .. ≫ chain.tgt ..)
    (fun y => y.property)

end bounded

instance : ZariskiSep (oak p k n σ a t l) := by
  delta oak
  constructor
  intro A x y h
  refine Subtype.ext (ZariskiSep.eq_of_locEq ?_)
  exact h.mono fun _ e => congrArg Subtype.val e

namespace uBranch
variable (r : MarkRange w a t l)

namespace piece

include r
lemma path (d : piece p k σ w a t l A) {x b}
    (g : oak.Lifts ((oak.clutch ..).app ((root p k σ r).app d))
      ((oak.key ..).app ((root p k σ r).app d)) x b) :
    ((pb.snd ..).app d).val.val =
      (chain.ghostAc ..).act (fx σ x) ((project ..).app d).path := by
  change d.val.2.val.val = _
  rw [← result_eq]
  exact (witness r (mem d) (bound d) g).path

lemma ext {d d' : piece p k σ w a t l A}
    (ehr : (root p k σ r).app d = (root p k σ r).app d')
    (ep : ((project ..).app d).path = ((project ..).app d').path)
    (ey : ((pb.snd ..).app d).val.val = ((pb.snd ..).app d').val.val) : d = d' := by
  have ec : ((project ..).app d).clutch = ((project ..).app d').clutch :=
    congrArg (oak.clutch ..).app ehr
  have eb : ((project ..).app d).base = ((project ..).app d').base :=
    (((project ..).app d).start.symm.trans (congrArg _ ec)).trans ((project ..).app d').start
  exact over_ext (returnLeg.ext eb ep ec) (congrArg (oak.key ..).app ehr)
    (Subtype.ext (Subtype.ext ey))

end piece

include r

lemma node (o : oak p k n σ a t l A) {x b}
    (g : oak.Lifts ((oak.clutch ..).app o) ((oak.key ..).app o) x b)
    (v : uAtlas p k σ w l A) (y : bounded p k σ w a A)
    (ec : (oak.clutch ..).app o = v.clutch)
    (ey : y.val.val = (chain.ghostAc ..).act (fx σ x) v.path) :
    ∃ d, (root p k σ r).app d = o ∧ (project ..).app d = v ∧ (pb.snd ..).app d = y := by
  have h : Witness ((v,y.val,(oak.key ..).app o) : dataSpace p k σ w t l A) x b := by
    refine ⟨?_,g.key,(oak.fits o).lang g,ey,?_⟩
    · simpa only [ec,v.start] using! g.clutch
    · change y.val.val.tgt = (latSpace.ghostAc ..).act x v.base
      have h := (oak.fits o).tip_tgt r.room g
      rw [(oak.fits o).tip_eq r.room g.key, ec, v.start,v.finish] at h
      rw [ey]; exact h
  exact ⟨⟨(⟨_,h.mem⟩,y),rfl⟩,Subtype.ext (Prod.ext ec.symm rfl),rfl,rfl⟩

variable (p k σ)
open isoJet

lemma root_pb :
    IsPullback (root p k σ r) (project ..) (oak.clutch ..) (returnLeg.clutch ..) := by
  refine cartesian
    (fun o => ∃ x b, oak.Lifts ((oak.clutch ..).app o) ((oak.key ..).app o) x b)
    (fun o => (oak.fits o).local_lift) rfl ?_ ?_
  · rintro A d d' hr hv ⟨x,b,g⟩
    have h := piece.path r d g
    rw [hr] at g
    exact piece.ext r hr (by rw [hv]) (by rw [h,hv,piece.path r _ g])
  · rintro A o v ec ⟨x,b,g⟩
    change (oak.clutch ..).app o = v.clutch at ec
    let q := (chain.ghostAc ..).act (fx σ x) v.path
    have es := (oak.fits o).tip_src r.room g
    have et := (oak.fits o).tip_tgt r.room g
    conv_lhs at es => rw [ec,v.start, Space.id_app, ← v.src]
    conv_lhs at et => rw [ec,v.finish]
    change q.tgt = _ at et
    have bq : (ball p k n E a).mem q.tgt := et.symm ▸ (oak.fits o).tip_ball r.room
    let y : bounded p k σ w a A :=
      ⟨⟨q,⟨es.trans (congrArg _ et.symm),a,bq⟩⟩,bq⟩
    obtain ⟨d,h,hv,_⟩ := node r o g v y ec rfl
    exact ⟨d,h,hv⟩

lemma root_tip_pb :
    IsPullback (root p k σ r) (pb.snd ..)
      (oak.tip p k n σ a t l r.room) (bounded.last ..) := by
  refine cartesian
    (fun o => ∃ x b, oak.Lifts ((oak.clutch ..).app o) ((oak.key ..).app o) x b)
    (fun o => (oak.fits o).local_lift) ?_ ?_ ?_
  · refine Space.hom_ext fun _ d => Subtype.ext ?_
    change _ = d.val.2.val.val.tgt
    rw [← piece.result_eq]
    exact (path_target r (piece.mem d) (piece.bound d)).symm
  · rintro A d d' hr hv ⟨x,b,g⟩
    refine piece.ext r hr ?_ (by rw [hv])
    have h := piece.path r d g
    rw [hr] at g
    rw [hv,piece.path r _ g] at h
    exact inj (chain.ghostAc ..) _ h.symm
  · rintro A o y e ⟨x,b,g⟩
    have et : (oak.fits o).tip r.room = y.val.val.tgt := congrArg Subtype.val e
    let q := (chain.ghostAc ..).act (fx σ x)⁻¹ y.val.val
    have eq : y.val.val = (chain.ghostAc ..).act (fx σ x) q := by
      simp [q, ← Gr.Ac.mul_act,Gr.Ac.one_act]
    let c := (oak.clutch ..).app o
    have t : (latSpace.ghostAc ..).act (fx σ x) ((tgt ..).app c) =
        (latSpace.ghostAc ..).act (fx σ x) q.tgt :=
      ((oak.fits o).tip_tgt r.room g).trans (et.trans (congrArg (·.tgt) eq))
    have s : (latSpace.ghostAc ..).act (fx σ x) q.src =
        (latSpace.ghostAc ..).act (fx σ x)
          ((latSpace.F p k n 1 σ).app ((src ..).app c)) :=
      (congrArg (·.src) eq.symm).trans ((marked.isMarked _).equation.trans
        ((congrArg _ et.symm).trans ((oak.fits o).tip_src r.room g).symm))
    let v : uAtlas p k σ w l A :=
      ⟨(src ..).app c,q,c,inj _ _ s,rfl,inj _ _ t⟩
    obtain ⟨d,hr,-,hy⟩ := node r o g v y rfl eq
    exact ⟨d,hr,hy⟩

end uBranch
end OAI.NumberTheory.Langlands.LatticeModifications
