module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Bridge
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Climb

/-!
# Spans for both kinds of moves

On lens spans, any two shadows permit lifted fractions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Emission Filter
open scoped Ac

open Projector

section
variable [Serre.Available.{0}]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {A : I → Heart} {b : U.Branch V} {D : J → Heart} {F : Flash A b D}
variable {X : ∀ i, (A i).C} {Y : ∀ j, (D j).C}

private theorem place_congr {x y : F.Place X Y}
    (h : ∀ᶠ i in U.f, x.row i = y.row i) (hx : (Heart.plan U A).ok X) :
    x.total hx = y.total hx := by
  have e : x.Rel y (fun _ => aid _) (fun _ => aid _) := by
    filter_upwards [h,x.eq] with i f hi
    unfold Flash.Place.Midd
    rw [← f]
    exact ⟨_,(x.row i).clasp.rel_aid,hi.mono fun j g => by rw [g]⟩
  have u := (e.total hx hx).symm
  rw [ULPlan.totalMap_aid, ULPlan.totalMap_aid, AF.map_aid, AF.map_aid,
    Mor.seq_aid, Mor.aid_seq] at u
  exact IsoA.ext u

end

section
variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {x : Lot K I} {y : Lot K J}

variable {b : x.U.Branch y.U} {P : Projector x y b}
variable {u v : P.Band} {a c : Batch x.M.N} {p q : Batch y.M.N}

private def joint (u v : P.Band) : P.Band where
  atRow i := u.atRow i ∧ v.atRow i
  good i f := u.good i f.1
  large := u.large.and v.large

private def trimStrip (l : ∀ i, v.atRow i → u.atRow i)
    (s : Strip u a p) : Strip v a p where
  pkt i h := s.pkt i (l i h)
  left i h := s.left i (l i h)
  right i h := s.right i (l i h)

private def trimShadow (l : ∀ i, v.atRow i → u.atRow i)
    (s : Shadow u a p) : Shadow v a p :=
  {s with strip := trimStrip l s.strip}

variable (h : P.Plugged)

private theorem compare_trimShadow (l : ∀ i, v.atRow i → u.atRow i)
    (s : Shadow u a p) (w : Holds x a) :
    (trimShadow l s).compare h w = s.compare h w := by
  have e : ∀ᶠ i in x.U.f, ((trimStrip l s.strip).place h).row i = (s.strip.place h).row i := by
    filter_upwards [v.large] with i f
    rw [Strip.place_row _ _ i f, Strip.place_row _ _ i (l i f)]
    rfl
  exact congrArg (IsoA.trans _) (place_congr e _)

private def lensAux (f : Follow x.hedge.st y.hedge.st b.base)
    (sp : Spans x) (r : ∀ j, (y.rod j).eye.Rich) :
    Bridge (Bight.lens h) where
  link a p i := ∃ (u : P.Band) (s : Shadow u a p) (w : Holds x a), i = s.compare h w
  left := h.flash.left_scales
  right := Flash.right_scales ..
  follow := f
  has := by
    rintro _ _ _ _ ⟨_,s,w,rfl⟩
    exact ⟨_,shadow s,w,(IsoA.ext (Shadow.compare_shadow h s w)).symm⟩
  full := by
    intro a ha
    let u : P.Band := ⟨_,fun _ => id,h.whole⟩
    obtain ⟨_,⟨s⟩⟩ := exists_shadow u sp a
    exact ⟨_,_,_,s,ha.1,rfl⟩
  over := by
    rintro _ _ _ _ ⟨_,s,w,_⟩
    exact ⟨s.holds h w,s.same.mono fun _ e => e.subset⟩
  base t ha := by
    let u : P.Band := ⟨_,fun _ => id,h.whole⟩
    exact ⟨_, u,t.strip u,ha.1,rfl⟩
  lift := by
    rintro a p c q _ _ _ _ ⟨u,s,w,rfl⟩ ⟨v,t,z,rfl⟩ g
    rw [← compare_trimShadow (v := joint u v) h (fun _ a => a.1) s,
      ← compare_trimShadow (v := joint u v) h (fun _ a => a.2) t]
    let k : MX x.M a c := fun i _ => g.val i
    obtain ⟨d,e,l,r1,r2,_⟩ :=
      (trimShadow (v := joint u v) (fun _ a => a.1) s).cross_edge
        (trimShadow (fun _ a => a.2) t) h w z r k
    exact ⟨d.tape y.v.mask,e.tape y.v.mask,l,r1,r2⟩

end

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I : Type} {S : Theme I} {x : Years K S}

variable {U : UFrame I} {p : x.Buttons} {s : ℕ → ℕ}
variable {F G : Face} {m : S.Records}

section
variable {J : Type} {T : Theme J} {y : Years K T} {n : T.Records}
variable {V : UFrame J} {q : y.Buttons}
variable {b : U.Branch V} {k : Calendar x b y}

theorem follow_calendar (F : Face) (e : k.Match m n) :
    Follow (m.station U F) (n.station V F) b.base := by
  refine ⟨b.tendsto, ?_, le_rfl, rfl, le_rfl, rfl⟩
  exact e.tray.mono fun _ h => (congrArg Tray.kit h).ge

theorem bridge_lens (hx : Primed U p s F m) (hy : Primed V q s F n)
    (e : k.Match m n) (h : (k.harbor F m n).Plugged) :
    Nonempty (Bridge (Bight.lens h)) :=
  ⟨lensAux h (follow_calendar F e) hx.wide (fun j => (hy.balance j).rich)⟩

end

theorem bridge_rise {n : S.Records} (hx : Primed U p s F m) (hy : Primed U p s G n)
    (r : Rise U F m G n) :
    Nonempty (Bridge (Bight.rise x U F m G n)) := by
  have c := r.collars hx hy
  exact ⟨{
    link := (Bight.rise x U F m G n).spots
    left := AF.scales_id _
    right := AF.scales_id _
    follow := r.follow hy
    has := fun _ => id
    full := fun ha => ⟨_,_,.climb (c.climbs ha.2)⟩
    over := by
      rintro a _ _ ha ⟨e⟩
      exact ⟨ULPlan.ranked_ok_congr e ha.1, .of_forall fun _ => Set.Subset.refl _⟩
    base := fun _ ha => ⟨_,.climb (c.climbs ha.2)⟩
    lift := by
      rintro a _ d _ _ _ ha hd ⟨_⟩ ⟨_⟩ f
      obtain ⟨g,t⟩ := c.clone ha.2 hd.2 f
      let y := x.harbor U G n
      refine ⟨(MX.id y.M a).tape y.v.mask,g,IsoA.refl _,gm_id y a,?_⟩
      rw [show (IsoA.refl _).inv = aid (meal y.U y.v.lamp a) by rfl,Mor.aid_seq]
      exact c.square ha.2 hd.2 t
  }⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
