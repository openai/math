module

public import OAI.NumberTheory.Langlands.LatticeModifications.TempoBand
public import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Travel

/-!
# Travel independent of valid band
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Theme.Farm
open Supply Travel CategoryTheory

variable {I : Type} {U : UFrame I} {S : Theme I} {P : Type*} [Canvas P] [Preorder P]
  {C : Type*} [Category* C] {T : Tram S.Records C}
  {a : S.Farm U P} {β γ : TempoBand U}
  {x y : Stop U P S.Records}

lemma retime (h : (a.zone β).Apt x) (t : γ.time x.tempo) : (a.zone γ).Apt x :=
  ⟨{ h.toLayout with
      time := by
        intro b hb
        obtain rfl := Finset.mem_singleton.mp hb
        exact t }, h.works⟩

private lemma widen (h : β ≤ γ) {d p} (l : (a.zone β).Layout d p) :
    (a.zone γ).Layout d p :=
  {l with time := fun _ m => h (l.time _ m)}

lemma zone_sub (h : β ≤ γ) : (a.zone β).Sub (a.zone γ) where
  station x := ⟨widen h x.toLayout,x.works⟩
  agree := id

private lemma inc (h : β ≤ γ) {d e p q m n} (i : (a.zone β).Inc d p m e q n) :
    (a.zone γ).Inc d p m e q n :=
  ⟨(zone_sub h).station i.src,(zone_sub h).station i.tgt,i.deck,i.pal,i.agree⟩

private lemma active {d p b} (i : (a.zone β).Active d p b) :
    (a.zone γ).Active d p b :=
  ⟨i.pal,i.le,i.covers⟩

lemma zone_valid (v : T.Valid (a.zone γ)) (h : β ≤ γ) : T.Valid (a.zone β) where
  valid := {
    joined := v.valid.joined
    shape_mono := v.valid.shape_mono
    tempo := β.valid
    mix := β.mix
    equiv := v.valid.equiv
    extend l Z i e := by
      obtain ⟨m,s,g⟩ := v.valid.extend (widen h l) Z (fun x b =>
        let ⟨d,q,u,t⟩ := i x b
        ⟨d,q,u,(zone_sub h).station t⟩) e
      exact ⟨m,⟨l,s.works⟩,g⟩
  }
  incl_comp i j p q r := v.incl_comp (inc h i) (inc h j) (active p) (active q) (active r)
  incl_iso i p q := v.incl_iso (inc h i) (active p) (active q)
  enter_comp s p q r := v.enter_comp ((zone_sub h).station s) (active p) (active q) (active r)
  enter_iso s p q := v.enter_iso ((zone_sub h).station s) (active p) (active q)
  comm i p q r s := v.comm (inc h i) (active p) (active q) (active r) (active s)

lemma ride_eq (v : T.Valid (a.zone γ))
    (p : (a.zone γ).Apt x) (q : (a.zone γ).Apt y) (l : x.tempo ≤ y.tempo) :
    a.ride T x y = T.travel (a.zone γ) x y := by
  have h : TempoBand.between x.tempo y.tempo ≤ γ :=
    fun _ t => t.2 γ p.in_time q.in_time
  exact (zone_valid v h).travel_mono v (zone_sub h)
    (retime p ⟨γ.valid p.in_time,fun _ u _ => u⟩)
    (retime q ⟨γ.valid q.in_time,fun _ _ u => u⟩) l

end OAI.NumberTheory.Langlands.LatticeModifications.Theme.Farm
