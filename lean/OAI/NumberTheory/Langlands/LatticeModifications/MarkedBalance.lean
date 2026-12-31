module

public import OAI.NumberTheory.Langlands.LatticeModifications.OakLift
import OAI.NumberTheory.Langlands.LatticeModifications.LatPerfect
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPerfect

/-! Key stabilization. A lift of a key transports a clutch to a frame.
Stabilized frame jets and stabilized clutch-key pairs are equivalent. -/

@[expose] public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.oak
noncomputable section
open AG Space isoJet

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E}
  {A B : CommAlgCat.{0} k} {a : ℕ} {t l u : ℕ∞}

variable {c z : isoJet p k n E l A} {i : isoJet p k n E u A}
  {j : isoJet p k n E t A}
  {L : latSpace p k n E A} {x b : ghostGauge p k n E A}
  (rt : (a : ℕ∞) + a ≤ t)
  (r : l + a + a ≤ u)
  (e : t ≤ u) (ei : (lower e).app i = j)

private lemma cast_src {s} (i : isoJet p k n E s A) (h) :
    (src ..).app (castAfter c i h) = (src ..).app c := src_follow _ _ _

private lemma cancel {s} (i : isoJet p k n E s A) (h h') :
    castAfter (castAfter c i h) ((reverse ..).app i) h' = c := by
  refine ZariskiSep.eq_of_locEq (((locally_gauge c).and (locally_gauge i)).mono ?_)
  rintro B φ ⟨⟨_,_,a⟩,⟨_,_,b⟩⟩
  simp only [map_castAfter, ← Hom.naturality,← a,← b,reverse_ofGauge,castAfter_ofGauge,
    inv_mul_cancel_left]

structure Balance (σ : Equiv.Perm E) (c : isoJet p k n E l A)
    (i : isoJet p k n E u A) (z : isoJet p k n E l A) : Prop where
  room : CanShift l ((reverse ..).app ((isoJet.F p k n u 1 σ).app i)) ((tgt ..).app c)
  eq : z = castAfter c _ room

namespace Balance
variable (h : Balance σ c i z)
include h

lemma map (φ : A ⟶ B) : Balance σ ((isoJet ..).map φ c) ((isoJet ..).map φ i)
    ((isoJet ..).map φ z) where
  room := by rw [Hom.naturality,Hom.naturality,Hom.naturality]
             exact h.room.map _
  eq := by simp only [h.eq,map_castAfter,← Hom.naturality]

lemma unique {z'} (h' : Balance σ c i z') : z = z' := h.eq.trans h'.eq.symm

lemma src_eq : (src ..).app z = (src ..).app c := by rw [h.eq,cast_src]

lemma gauge (hc : c = ofGauge l L b) {M}
    (hi : i = ofGauge u M x⁻¹) :
    z = ofGauge l L ((ghostGauge.F p k n 1 σ).app x * b) := by
  simp only [h.eq,hc,hi,F_ofGauge,reverse_ofGauge,castAfter_ofGauge,(ghostGauge.isHom_F ..).inv, inv_inv]

lemma undo (hr) : castAfter z ((isoJet.F p k n u 1 σ).app i) hr = c := by
  have e2 : (reverse ..).app ((reverse ..).app ((isoJet.F p k n u 1 σ).app i)) =
      (isoJet.F p k n u 1 σ).app i := by rw [← Space.comp_app,reverse_reverse,id_app]
  have m := cancel (c := c) _ h.room (by rw [e2, ← h.eq]; exact hr)
  simpa only [e2, ← h.eq] using m

end Balance

omit [Finite E] in
include ei in
private lemma frameRoom
    (hz : Within a ((tgt ..).app z) (latSpace.std p n E A))
    (hj : (src ..).app j = latSpace.std p n E A)
    (r : l + a + a ≤ u) :
    CanShift l ((isoJet.F p k n u 1 σ).app i) ((tgt ..).app z) := by
  refine ⟨a,?_,r⟩
  rw [← ei,src_lower_app] at hj
  rw [← Space.comp_app,F_src, Space.comp_app,hj,latSpace.F_std]
  exact hz.symm

include r ei
lemma Fits.balanceRoom (h : Fits σ a c j) :
    CanShift l ((reverse ..).app ((isoJet.F p k n u 1 σ).app i)) ((tgt ..).app c) := by
  refine ⟨a,?_,r⟩
  rw [src_reverse_app, ← Space.comp_app,F_tgt, Space.comp_app,← tgt_lower_app i e,ei,
    ← Space.comp_app,← F_tgt,Space.comp_app,h.twist,castAfter,tgt_follow,tgt_shift]
  have w := within_carry h.bound.symm h.room.canCarry (canCarry_src _)
  rwa [carry_src] at w


omit r ei
omit [Finite E] in
/-- Room for the reverse key on frame side. -/
lemma frame_key_room (hz : Within a ((tgt ..).app z) (latSpace.std p n E A))
    (hl : t + a + a ≤ l) :
    CanShift t ((reverse ..).app z) (latSpace.std p n E A) :=
  ⟨a,by rwa [src_reverse_app],hl⟩

include ei
private lemma localPair (hj : (src ..).app j = latSpace.std p n E A) :
    ZLocal A fun φ => ∃ x b, Lifts ((isoJet ..).map φ c) ((isoJet ..).map φ i) x b := by
  rw [← ei,src_lower_app] at hj
  refine ((locally_gauge_src _ c rfl).and (locally_gauge_src _ i hj)).mono ?_
  rintro B φ ⟨⟨b,hb⟩,⟨x,hx⟩⟩
  exact ⟨x⁻¹,b,by rw [Hom.naturality,hb],by rw [latSpace.map_std] at hx; rw [inv_inv,hx]⟩

private lemma on_key (φ : A ⟶ B) {x b}
    (g : Lifts ((isoJet ..).map φ c) ((isoJet ..).map φ i) x b) :
    Lifts ((isoJet ..).map φ c) ((isoJet ..).map φ j) x b where
  clutch := g.clutch
  key := by rw [←ei,← Hom.naturality,g.key, lower_ofGauge]

lemma Fits.tgt_balance (h : Fits σ a c j) (w : Balance σ c i z) :
    (tgt ..).app z = h.tip rt := by
  refine ZariskiSep.eq_of_locEq ((localPair (c := c) e ei h.std).mono ?_)
  rintro B φ ⟨_,_,g⟩
  rw [← Hom.naturality,(w.map φ).gauge g.clutch g.key,tgt_ofGauge,h.tip_map,
    Fits.tip_eq _ _ ((h.map φ).lang (on_key e ei φ g))]


lemma Fits.shift_balance (h : Fits σ a c j) (w : Balance σ c i z) (hz) :
    j = shift t ((reverse ..).app z) (latSpace.std p n E A) hz := by
  refine ZariskiSep.eq_of_locEq ((localPair (c := c) e ei h.std).mono ?_)
  rintro B φ ⟨_,_,g⟩
  simp only [map_shift,latSpace.map_std,← Hom.naturality,(w.map φ).gauge g.clutch g.key,
    reverse_ofGauge,shift_ofGauge]
  exact (h.map φ).lang (on_key e ei φ g)

include r
lemma Balance.clutch {b' : (isoJet p k n E l).obj A} (w : Balance σ c i z) (h : Fits σ a c j)
    (w' : Balance σ b' i z)
    (hz : Within a ((tgt ..).app z) (latSpace.std p n E A)) : c = b' :=
  (w.undo (frameRoom e ei hz h.std r)).symm.trans (w'.undo _)

lemma of_frame (σ : Equiv.Perm E)
    (hz : Within a ((tgt ..).app z) (latSpace.std p n E A))
    (hl : t + a + a ≤ l)
    (key : j = shift t ((reverse ..).app z) (latSpace.std p n E A) (frame_key_room hz hl)) :
    ∃ c, Fits σ a c j ∧ Balance σ c i z := by
  have std : (src ..).app j = latSpace.std p n E A := by rw [key,src_shift]
  let c := castAfter z _ (frameRoom (σ := σ) e ei hz std r)
  have bound : Within a ((src ..).app c) ((tgt ..).app j) := by
    rw [cast_src,key,tgt_shift]
    have m := within_carry (j := (reverse ..).app z)
      (by rw [src_reverse_app]; exact hz) (canCarry_src _) (frame_key_room hz hl).canCarry
    rwa [carry_src,tgt_reverse_app] at m
  have fit : Fits σ a c j := by
    refine ⟨std,bound,⟨a,bound,hl⟩,ZariskiSep.eq_of_locEq
      ((localPair (c := z) e ei std).mono ?_)⟩
    rintro B φ ⟨x,b,g⟩
    erw [← Hom.naturality,map_castAfter]
    obtain ⟨M,hM⟩ : ∃ M, (isoJet ..).map φ z = ofGauge l M b := ⟨_,g.clutch⟩
    have ec : (isoJet ..).map φ c = ofGauge _ M ((((ghostGauge.F p k n 1 σ).app x)⁻¹ * b)) :=
      (map_castAfter ..).trans (by
        simp only [← Hom.naturality,g.key,F_ofGauge,(ghostGauge.isHom_F ..).inv,hM,castAfter_ofGauge])
    rw [twist_eq ec (on_key e ei φ g).key, mul_inv_cancel_left,key,map_shift]
    simp only [← Hom.naturality,latSpace.map_std]
    simp [hM]
  exact ⟨c,fit,fit.balanceRoom r e ei,(cancel _ _ _).symm⟩

end
end OAI.NumberTheory.Langlands.LatticeModifications.oak
