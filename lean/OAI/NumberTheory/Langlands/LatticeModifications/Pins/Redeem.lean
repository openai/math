module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pins.Redemption
import OAI.NumberTheory.Langlands.LatticeModifications.Pins.Gift
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.GraphSquare
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Proof of Redemption

Use the amplified weft into the target, with label behavior computed
by passing the conjugating isomorphism through the graph writer.
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pins
open scoped Ac
open WireSys Amplifier
attribute [local instance_reducible] PackOn.after

section
variable {A B : Ac.{0}} [Tensor A] [Tensor B] [Abel B] [Measured B] [TensorMeasured B]
    {S T : Store.{0}} {D : ChartBook S} {K : PackOn D A} {Q : Stock B T}
    [Reamp.{0}] {j : TFun A B}
    (H : (ofCategory B).Amplifier (K.after j) Q.sys)
    {d : T.Region} {R : B}
    (h : (ofCategory B).mass R = 1) (p : Q.Pad d R)


section word

variable (j)

private def introUnit : IsoA R (R ⊗ₒ j (tUnit A)) :=
  (tRUnit _).symm.trans ((tLeft _).iso j.unit)

omit [Reamp.{0}] [Abel B] [Measured B] [TensorMeasured B] in
private theorem intro_nat (a : Mor R R) :
    a ≫ₐ (introUnit j).hom = (introUnit j).hom ≫ₐ a ▷ₐ j (tUnit A) := by
  have e : (introUnit j (R := R)).hom = (tRUnit _).inv ≫ₐ R ◁ₐ j.unit.hom := rfl
  rw [e,← Mor.seq_assoc,tRUnit_inv_nat,Mor.seq_assoc,Mor.seq_assoc,wr_seq_wl,wl_seq_wr]

private def stamp : IsoA (Q.F R) (Q.F (j (tUnit A))) :=
  (Q.F.iso (introUnit j)).trans (p.rho _)

private def echo (a : Mor R R) : Q.arr (j (tUnit A)) (j (tUnit A)) :=
  (p.rho _).inv ≫ₐ Q.F.map (a ▷ₐ j (tUnit A)) ≫ₐ (p.rho _).hom

omit [Reamp.{0}] [Abel B] [Measured B] [TensorMeasured B]

private theorem echo_rho (a : Mor R R) :
    (p.rho _).hom ≫ₐ echo j p a =
      Q.F.map (a ▷ₐ j (tUnit A)) ≫ₐ (p.rho _).hom :=
  (p.rho _).hom_inv_seq _

private theorem echo_stamp (a : Mor R R) :
    Q.F.map a ≫ₐ (stamp j p).hom = (stamp j p).hom ≫ₐ echo j p a := by
  have e : (stamp j p).hom = Q.F.map (introUnit j).hom ≫ₐ (p.rho _).hom := rfl
  rw [e,← Mor.seq_assoc,← Q.F.map_seq,intro_nat,Q.F.map_seq,
      Mor.seq_assoc,Mor.seq_assoc,echo_rho]

private theorem echo_key (a : Mor R R) :
    Q.F.map (key j a) ≫ₐ (p.rho _).hom = (p.rho _).hom ≫ₐ
      (Q.F.map (j.map bip.fst) ≫ₐ echo j p a - Q.F.map (j.map bip.snd)) := by
  rw [key,← wl_seq_wr,Q.F.map_sub,Q.F.map_seq,Mor.sub_seq,Mor.seq_sub,
      Mor.seq_assoc,← echo_rho,← Mor.seq_assoc,p.nat,Mor.seq_assoc,p.nat]

end word

private theorem gift_label (a : Mor R R) :
    (gift H h p).base (label (ofCategory B) j h a) =
      (j.toAF.seq Q.F).graphSb (echo j p a) := by
  rw [gift_base,label,code,H.base.app_pre,H.base.app_bot,AF.graphSb_as_ker]
  change (p.rho _).hom.push ((Q.F.map _).pull ⊥) = _
  rw [Stock.Pad.square_pull _ _ (echo_key j p a),Mor.push_bot,Mor.pull_bot]
  rfl

end

public theorem redeem [Reamp.{0}] : Redemption := by
  intro A B _ _ _ _ _ _ _ _ Λ j x y S T D K W G κ Z E g F full c v I U ci R m w z ok Q sound H d hd
  obtain ⟨p⟩ : Nonempty (∀ i, Q.Pad d (R i)) :=
    ⟨fun i => (Q.exists_pad hd (H.mass (m i))).some⟩
  let L := fun i => gift H (m i) (p i)
  refine ⟨I,U,ci,w.amp F L full, ?_, ?_, ?_⟩
  · rintro k n a b X _ _ ⟨t,r,s,hs,rfl,rfl⟩
    obtain ⟨t',u⟩ := D.exists_sends k t
    refine ⟨t',K.relocate E.sys u r,_,w.map _ hs,?_,?_⟩
    · change _ = Z.slide (1,k) _
      rw [c 1 u,E.slide_one]
    · exact funext fun i => (gift_move H (m i) (p i) a b u _).symm
  · rintro X _ q ⟨t,Y,f,rfl,e⟩ h
    rw [liftEmb_close,v.app_map,v.app_top]
    exact ⟨t,_,_,w.map f w.top,rfl,funext fun i => gift_plain H (m i) (p i) t f e h⟩
  intro σ
  obtain ⟨a,f,b,h,many⟩ := ok σ
  refine ⟨fun i l => echo j (p i) (f i l), ?_, ?_⟩
  · intro l
    simpa only [b,L,gift_label] using w.amp_base F L full (h l)
  exact many.mono fun i ⟨P,e,y⟩ => ⟨P,_,stamp j (p i),e,y,
    (Q.stored.supports_passive d (introUnit j).hom).seq ((p i).here_rho (j (tUnit A))),
    fun l => echo_stamp j (p i) (f i l)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pins
