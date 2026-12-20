/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.STA.Deck

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj Yard Curve Curve.Bundle

set_option synthInstance.maxSize 4096

open scoped CastFees

namespace Station.Ticket

variable {z : Station} {s t : Slot} {x y : ℝˢ} {i j : ℕˢ}
  (a : z.Ticket s x i) {p : HPrime} {M N : Swatch}

include a

private theorem root_via (b : z.Ticket s y j) {A} (h : z.Pass x y A)
    (f : z.X s ⟶ₕ z.X s)
    (sq : (z.ver s (z.powMat z.q (-j))).comp (z.ver s A) =
      f.comp (z.ver s (z.powMat z.q (-i)))) :
    a.root.label.Arrow b.root.label f (fun p => z.ver₂ s p A) := by
  have cold : (z.perron s y j).comp (z.vx x y A) = f.comp (z.perron s x i) := by
    rw [perron,perron,Hom.comp_assoc,z.ev_vx a.live h,← Hom.comp_assoc,sq,Hom.comp_assoc]
  exact ⟨z.track A,
    z.maps_vx (z.perron s x i) (z.perron s y j) (f := f) h cold,
    fun {p} hp => z.maps_vy (z.ey₂ s p x) (z.ey₂ s p y)
      (f := z.ver₂ s p A) h hp (z.ey₂_vy₂ a.live hp h)⟩

theorem arrow_ver (b : z.Ticket s y i) (hm : z.Worn M) (hn : z.Worn N)
    {A} (ha : z.OK A) (hxy : x + z.ht A ≤ₐ[z.sharp.v] y)
    (k : ∀ p, z.Has p → z.FliesV s p (M p) (N p) A) :
    (a.deck M).Arrow (b.deck N) (z.ver s A)
      (fun p => z.verY s p (M p) (N p) A) := by
  have h : z.Pass x y A := ⟨a.wide.width,b.wide.width,ha,hxy⟩
  exact a.arrow b _ (a.root_via b h _ (z.ver_scalar_comm a.live a.seat.cheapNeg h.cheap).symm)
    (fun p hp => z.pour_ver a.live hp a.seat (hm p hp) (hn p hp) ha (k p hp))

section
variable (b : z.Ticket s y j) (hij : i ≤ j) (hxy : x + (z.fare z.q j - z.fare z.q i) ≤ₐ[z.sharp.v] y)
include b hij hxy

private theorem root_ascend :
    a.root.label.Arrow b.root.label (Hom.id _)
      (fun p => z.ver₂ s p (z.powMat z.q (j-i))) := by
  have h : z.Pass x y (z.powMat z.q (j-i)) := by
    have e : ((j-i:ℕˢ) : ℤˢ) = j - i := by standardize with hij; exact Int.ofNat_sub hij
    rw [← z.fare_sub_exp, ← e] at hxy
    rw [← e]
    exact ⟨a.wide.width,b.wide.width,z.ok_powMat ..,by trop⟩
  refine a.root_via b h _ ?_
  rw [← z.ver_mul a.live b.seat.cheapNeg h.cheap,
    ← z.powMat_add, ← add_sub_assoc, neg_add_cancel, zero_sub, Hom.id_comp]

theorem ascend (hm : z.Worn M) :
    (a.deck M).Arrow (b.deck M) (Hom.id _) (fun _ => Hom.id _) :=
  a.arrow b _ (a.root_ascend b hij hxy)
    (fun p hp => z.pour_more a.live hp a.seat b.seat (hm p hp) hij)

theorem spec_ascend (hp : z.Has p) (hm : z.Valid (M p)) :
    (a.deck M).Spec (b.deck M) p (Hom.id _) (Hom.id _) :=
  a.spec b hp _ (a.root_ascend b hij hxy) (z.pour_more a.live hp a.seat b.seat hm hij)
end

theorem arrow_ev (hy : z.Width y) (h : y + z.fare z.q i ≤ₐ[z.sharp.v] x) :
    (z.sec y).Arrow (a.deck .canon) (z.ev s y) (fun p => z.ey s p y) := by
  have ha : z.Pass y x (z.powMat z.q i) :=
    ⟨hy,a.wide.width,z.ok_powMat ..,by trop⟩
  have cold : (z.perron s x i).comp (z.vx y x (z.powMat z.q i)) =
      (z.ev s y).comp (Hom.id _) := by
    rw [perron,Hom.comp_assoc,z.ev_vx a.live ha,← Hom.comp_assoc,
      ← z.ver_mul a.live a.seat.cheapNeg ha.cheap, ← z.powMat_add, neg_add_cancel,
      z.powMat_zero, z.ver_one a.live, Hom.id_comp, Hom.comp_id]
  refine ⟨fun p => (z.ver₂ s p (z.powMat z.q i)).comp (z.ey₂ s p y), ?_, ?_⟩
  · refine ⟨z.track (z.powMat z.q i),
      z.maps_vx (Hom.id (z.V y)) (z.perron s x i) (f := z.ev s y) ha cold, ?_⟩
    intro p hp
    exact z.maps_vy (Hom.id (z.V₂ y p)) (z.ey₂ s p x)
      (f := (z.ver₂ s p (z.powMat z.q i)).comp (z.ey₂ s p y)) ha hp
      (by rw [Hom.comp_id,z.ey₂_vy₂ a.live hp ha])
  · intro p hp
    exact (z.pour_ey a.live hp a.seat hy).maps

section
variable (b : z.Ticket t x i) (ht : t ≤ s)
include b ht

private theorem root_res :
    a.root.label.Arrow b.root.label (z.res s t) (fun p => z.res₂ s t p) := by
  have cold : z.perron t x i = (z.res s t).comp (z.perron s x i) := by
    rw [perron,perron,← Hom.comp_assoc,z.res_ver a.live ht a.seat.cheapNeg,
      Hom.comp_assoc,z.res_ev a.live ht a.wide.width]
  exact ⟨Knobs.id z.w, Stage.maps_via_id cold, fun {p} hp =>
    Stage.maps_via_id (z.res₂_ey₂ a.live ht hp a.wide.width).symm⟩

theorem arrow_res (hm : z.Worn M) :
    (a.deck M).Arrow (b.deck M) (z.res s t) (fun p => z.resY s t p (M p)) :=
  a.arrow b _ (a.root_res b ht) (fun p hp => z.pour_res a.live ht hp a.seat (hm p hp))

theorem spec_res' (hp : z.Has p) (hm : z.Valid (M p)) :
    (a.deck M).Spec (b.deck M) p (z.res s t) (z.resY s t p (M p)) :=
  a.spec b hp _ (a.root_res b ht) (z.pour_res a.live ht hp a.seat hm)
end

theorem spec_id (b : z.Ticket s y j) (hp : z.Has p) (hm : z.Valid (M p)) :
    (a.deck M).Spec (b.deck M) p (Hom.id _) (Hom.id _) := by
  obtain ⟨k,hk,hi,hj⟩ : ∃ k, z.Seat k ∧ i ≤ k ∧ j ≤ k := by
    rcases le_total i j with h|h
    · exact ⟨j,b.seat,h,le_rfl⟩
    · exact ⟨i,a.seat,le_rfl,h⟩
  have c : z.Ticket s (x+y+z.fare z.q k) k := ⟨a.live,by trop,hk⟩
  apply (b.spec_ascend c hj (by trop) hp hm).via_mono
  · intro _ _ _; simp
  · rw [Hom.id_comp,Hom.id_comp]
    exact a.spec_ascend c hi (by trop) hp hm

theorem spec_res (b : z.Ticket t y j) (ht : t ≤ s) (hp : z.Has p) (hm : z.Valid (M p)) :
    (a.deck M).Spec (b.deck M) p (z.res s t) (z.resY s t p (M p)) := by
  have c : z.Ticket t x i := ⟨b.live,a.wide,a.seat⟩
  simpa only [Hom.id_comp] using (c.spec_id b hp hm).comp (a.spec_res' c ht hp hm)

theorem spec_ev (hy : z.Width y) (hp : z.Has p) :
    (z.sec y).Spec (a.deck .canon) p (z.ev s y) (z.ey s p y) := by
  have b : z.Ticket s (x+y+z.fare z.q i) i := ⟨a.live,by trop,a.seat⟩
  have h := (b.arrow_ev hy (by trop)).spec hp
  simpa only [Hom.id_comp] using
    (b.spec_id a hp (z.worn_canon p hp)).comp h

end Station.Ticket
end OAI.NumberTheory.RankCircuits.Square
