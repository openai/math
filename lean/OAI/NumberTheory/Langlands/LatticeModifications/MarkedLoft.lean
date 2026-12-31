module

public import OAI.NumberTheory.Langlands.LatticeModifications.Root
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedBalance
public import OAI.NumberTheory.Langlands.LatticeModifications.Bounded
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedOrientation
public import OAI.NumberTheory.Langlands.LatticeModifications.Calibration

/-! The stabilization square. -/

@[expose] public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch

open Langlands
open Langlands.AG Space
noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E}
  {w : List (Step n E)} {a : ℕ} {t l u : ℕ∞} {X : Space k} {A : CommAlgCat.{0} k}

variable {f : X ⟶ marked p k σ w}
    (r : MarkRange w a t l) (hf : marked.MapsBounded f a)

def stalk : over t l f ⟶ oak p k n σ a t l :=
  map t l (bounded.lift hf) (bounded.lift_ι hf) ≫ root p k σ r

lemma stalk_pb : IsPullback (stalk r hf) (pb.snd ..) (oak.tip _ _ _ _ _ _ _ r.room)
    (bounded.lift hf ≫ bounded.last ..) :=
  (pb_map ..).paste_horiz (root_tip_pb ..)

variable (f) in
abbrev finish := f ≫ marked.forget .. ≫ chain.tgt ..

variable (t l f) in
abbrev clasp := project t l f ≫ returnLeg.clutch ..

variable (l f) in
abbrev hut := jetContext l (finish f)

variable (l f) in
abbrev loft (e : t ≤ u) := pb (isoJet.lower e) (tagKey t l f)


open isoJet hiding lower comp_app

include r hf
lemma fitOver (d : over t l f A) :
    oak.Fits σ a ((clasp ..).app d) ((tagKey ..).app d) :=
  oak.fits ((stalk r hf).app d)

variable (s : l + a + a ≤ u) (e : t ≤ u)
include s

def beam : loft l f e ⟶ isoJet p k n E l where
  app y := castAfter _ _ ((fitOver r hf y.val.2).balanceRoom s e y.property)
  naturality φ y := by
    symm
    rw [map_castAfter]
    simp only [← Hom.naturality]
    rfl

lemma balance (y : loft l f e A) :
    oak.Balance σ ((clasp ..).app y.val.2) y.val.1 ((beam r hf s e).app y) :=
  ⟨(fitOver r hf _).balanceRoom s e y.property,rfl⟩

def pane : loft l f e ⟶ hut l f :=
  isoBundle.lift (pb.snd .. ≫ portal ..) (beam r hf s e)
    (Space.hom_ext fun _ y => (balance r hf s e y).src_eq.trans
      (((project ..).app y.val.2).start))
    (Space.hom_ext fun _ y =>
      ((fitOver r hf _).tgt_balance r.room e y.property (balance r hf s e y)).trans
        (congrArg Subtype.val ((stalk_pb r hf).w_app y.val.2)))

omit s
omit r [Finite E] in
lemma close_hut (y : hut l f A) :
    Within a ((tgt ..).app y.val.2) (latSpace.std p n E A) := by
  have v : _ = _ := congrArg Prod.snd y.property
  change _ = (tgt ..).app y.val.2 at v
  rw [← v]
  exact hf y.val.1.1


def sill : hut l f ⟶ isoJet p k n E t where
  app y := shift _ _ _ (oak.frame_key_room (close_hut hf y) r.clutch)
  naturality φ y := by simp only [map_shift,← Hom.naturality,latSpace.map_std]; rfl

include s

lemma loft_pb :
    IsPullback (pb.fst ..) (pane r hf s e) (isoJet.lower e) (sill r hf) := by
  refine isPullback_of_app (Space.hom_ext fun _ y =>
    y.property.trans ((fitOver r hf _).shift_balance e y.property (balance r hf s e y) _)) ?_ ?_
  · rintro A x y i z
    have bx := balance r hf s e x
    have by' := balance r hf s e y
    have v : (beam r hf s e).app x = (beam r hf s e).app y := congrArg (fun y => y.val.2) z
    rw [v] at bx
    change x.val.1 = y.val.1 at i
    rw [←i] at by'
    have eq := bx.clutch s e x.property (fitOver r hf _) by' (close_hut hf ((pane r hf s e).app y))
    have k : (tagKey ..).app x.val.2 = (tagKey ..).app y.val.2 := by rw [← x.property,i]; exact y.property
    exact Subtype.ext (Prod.ext i ((stalk_pb r hf).app_ext
      (Subtype.ext (Prod.ext eq k)) (congrArg (fun y => y.val.1.1) z)))
  · rintro A i z m
    obtain ⟨c,h,w⟩ := oak.of_frame s e m σ (close_hut hf z) r.clutch rfl
    obtain ⟨d,v,b⟩ := (stalk_pb r hf).exists_app ⟨(_, _),h⟩ z.val.1.1
      (Subtype.ext ((h.tgt_balance r.room e m w).symm.trans (congrArg Prod.snd z.property.symm)))
    have c' : (clasp ..).app d = c := congrArg (fun y => y.val.1) v
    subst c
    let y : loft l f e A := ⟨(i,d),m.trans (congrArg (fun y => y.val.2) v.symm)⟩
    have eq := (balance r hf s e y).unique w
    exact ⟨y,rfl,Subtype.ext (Prod.ext (Prod.ext b ((((project ..).app d).start).symm.trans
      (w.src_eq.symm.trans (congrArg Prod.fst z.property.symm)))) eq)⟩

@[reassoc (attr := simp)] lemma pane_jet :
    pane r hf s e ≫ isoBundle.jet .. = beam r hf s e := rfl

@[reassoc (attr := simp)] lemma pane_base :
    pane r hf s e ≫ isoBundle.base .. = pb.snd .. ≫ portal .. := rfl

end
end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
