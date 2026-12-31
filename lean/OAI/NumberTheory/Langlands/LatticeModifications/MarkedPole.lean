module

public import OAI.NumberTheory.Langlands.LatticeModifications.Actor

/-! # Tautological marker as an orbit representative -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch
open AG Space isoJet

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} [Finite E] {σ : E ≃ E}
    {w : List (Step n E)} {X : Space k}
    {A : CommAlgCat.{0} k} {a : ℕ} (t l : ℕ∞) (f : X ⟶ marked p k σ w)

def plain : X ⟶ uAtlas p k σ w l :=
  let c := f ≫ marked.forget ..
  let v := c ≫ chain.tgt ..
  returnLeg.lift v c (v ≫ isoJet.refl ..)
    (Space.hom_ext fun _ _ => (marked.isMarked _).equation)
    (Space.hom_ext fun _ _ => src_refl_app ..) (Space.hom_ext fun _ _ => tgt_refl_app ..)

def taut : X ⟶ over t l f :=
  pb.lift (lift (plain l f) f (toPt _ ≫ latSpace.stdHom .. ≫ isoJet.refl ..)
    (fun {B} x => Witness.mem (x := 1) (b := 1) (by
      have e : fx σ (A := B) (p := p) (n := n) 1 = 1 := (ghostGauge.isHom_F ..).one _
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [e,inv_one,mul_one,ofGauge_one,Gr.Ac.one_act] <;>
        rfl))) (𝟙 _) rfl

@[reassoc] lemma taut_snd : taut t l f ≫ pb.snd .. = 𝟙 _ := rfl


abbrev origin := project t l f ≫ returnLeg.base ..
abbrev axle := tagKey t l f ≫ reverse ..

variable {t l f} {m : ℕ∞} (hf : marked.MapsBounded f a) (h : m + a + a ≤ t)

include hf h in
lemma span (d : over t l f A) :
    CanShift m ((axle ..).app d) ((origin ..).app d) := by
  refine ⟨a,?_,h⟩
  rw [axle,Space.comp_app,src_reverse_app]
  symm
  refine key_bound _ d.val.1.property ?_
  change (marked.piece ..).mem ((result ..).app d.val.1)
  rw [d.property]
  exact hf _

def pole : over t l f ⟶ isoJet p k n E m where
  app d := shift _ _ _ (span hf h d)
  naturality φ d := by simp only [Hom.naturality,map_shift]

lemma pole_src_app (d) : (src ..).app ((pole (l:=l) hf h).app (A:=A) d) =
    (origin ..).app d := src_shift ..

@[reassoc] lemma pole_src : pole (l:=l) hf h ≫ src .. = origin .. :=
  Space.hom_ext fun _ _ => pole_src_app ..

abbrev Seen (d : over t l f A) := Witness d.val.1.val
lemma locally_seen (d : over t l f A) :
    ZLocal A fun φ => ∃ x b, Seen ((over ..).map φ d) x b :=
  locally_witness d.val.1.property

lemma pole_key (d : over t l f A) (x : ghostGauge p k n E A)
    (hk : (tagKey ..).app d = ofGauge t (latSpace.std p n E A) x⁻¹) :
    (pole hf h).app d = ofGauge m ((origin ..).app d) x := by
  simp only [Space.comp_app] at hk
  simp only [pole,axle,Space.comp_app,hk,reverse_ofGauge,shift_ofGauge,inv_inv]

variable {t' l' : ℕ∞}
  (r : MarkRange w a t' l') (u : uAtlas.Room w l' m)
  (ht : t' ≤ t) (hl : l' ≤ l)

private lemma seen_move (d : over t l f A) {x b} (s : Seen d x b) :
    move r hf u ((pole hf h).app d) ((lowerOver f ht hl).app d) (pole_src_app ..) =
      (taut t' l' f).app d.val.2 := by
  let y := f.app d.val.2
  have e : y = _ := d.property.symm
  have pj := pole_key hf h d x s.key
  have ey : (tgt ..).app ((pole hf h).app d) = y.val.tgt := by
    rw [pj,tgt_ofGauge,e]
    exact s.endpoint.symm
  refine over_ext ?_ ?_ rfl
  · erw [project_move]
    apply returnLeg.ext
    · exact ey
    · erw [uAtlas.path_move_ofGauge _ _ _ pj]
      change _ = y.val
      rw [e]; exact s.path.symm
    · have ec :
          ((project ..).app ((lowerOver f ht hl).app d)).clutch =
            ofGauge l' ((origin ..).app d) b :=
        (congrArg (isoJet.lower hl).app s.clutch).trans (lower_ofGauge ..)
      erw [uAtlas.clutch_move_ofGauge _ _ _ pj ec,ey]
      have he : latSpace.SameJet t (latSpace.std p n E A) x⁻¹ (fx σ x * b)⁻¹ :=
        s.key.symm.trans s.mark
      have hw : Within a (latSpace.std p n E A) y.val.tgt :=
        (Within.symm (hf _))
      have hb := he.nearby hw ((add_le_add_left (add_le_add_left u.le _) _).trans h)
      have hi := hb.mul (.refl _ _ (fx σ x * b))
      rw [mul_inv_cancel] at hi
      exact Eq.trans hi (ofGauge_one ..)
  · erw [tagKey_move]
    have ek :
        (tagKey ..).app ((lowerOver f ht hl).app d) =
          ofGauge t' (latSpace.std p n E A) x⁻¹ :=
      (congrArg (isoJet.lower ht).app s.key).trans (lower_ofGauge ..)
    simp only [pj,ek, castAfter_ofGauge,mul_inv_cancel,ofGauge_one]
    rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma move_pole (d : over t l f A) :
    move r hf u ((pole hf h).app d) ((lowerOver f ht hl).app d) (pole_src_app ..) =
      (taut t' l' f).app d.val.2 := by
  refine Subtype.ext (Prod.ext (ZariskiSep.eq_of_locEq ((locally_seen d).mono ?_)) rfl)
  rintro B φ ⟨x,b,s⟩
  suffices
      (over ..).map φ (move r hf u ((pole hf h).app d) ((lowerOver f ht hl).app d)
        (pole_src_app ..)) = (over ..).map φ ((taut t' l' f).app d.val.2)
    from congrArg (·.val.1) this
  simp only [map_move,← (pole hf h).naturality,← (lowerOver ..).naturality,
    ← (taut ..).naturality]
  exact seen_move hf h r u ht hl _ s

variable {q : ℕ∞} (rt : MarkRange w a t l) (room : uAtlas.Room w l q)
    (lm : m ≤ q) (j : isoJet p k n E q A)

lemma pole_link (d : over t l f A) (e) :
    (tgt ..).app ((isoJet.lower lm).app j) =
      (src ..).app ((pole hf h).app (move rt hf room j d e)) := by
  rw [pole_src_app]
  exact congrArg (·.app j) (lower_tgt _)


private lemma seen_follow (d : over t l f A) (e) {x b} (s : Seen d x b)
    {M g} (hj : j = ofGauge q M g) :
    follow ((isoJet.lower lm).app j) ((pole hf h).app (move rt hf room j d e))
      (pole_link ..) = (pole hf h).app d := by
  subst j
  have hs := moveData_witness room _ _ e (canShift rt hf room (ofGauge q M g) d e) s rfl
  simp only [pole_key hf h d x s.key,pole_key hf h (move rt hf room _ d e) _ hs.key,
    lower_ofGauge,follow_ofGauge,mul_assoc,inv_mul_cancel,mul_one]
  exact congrArg (fun L => ofGauge m L x) ((src_ofGauge ..).symm.trans e)

lemma pole_move (d : over t l f A) (e) :
    follow ((isoJet.lower lm).app j) ((pole hf h).app (move rt hf room j d e))
      (pole_link ..) = (pole hf h).app d := by
  refine ZariskiSep.eq_of_locEq (((locally_seen d).and (locally_gauge j)).mono ?_)
  rintro B φ ⟨⟨x,b,s⟩,⟨M,g,hj⟩⟩
  simp only [map_follow,← (isoJet.lower ..).naturality, ← (pole hf h).naturality,map_move]
  exact seen_follow _ _ _ _ _ _ _ _ s hj.symm

end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
