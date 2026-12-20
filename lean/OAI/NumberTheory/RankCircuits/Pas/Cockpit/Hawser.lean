/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Vertical
import OAI.NumberTheory.RankCircuits.Place.Basic
public import OAI.NumberTheory.RankCircuits.Rectangle.FlightPage
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Pilot
public import OAI.NumberTheory.RankCircuits.Pas.Block.Inside
public import OAI.NumberTheory.RankCircuits.Pas.Board.Tune

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth Square

set_option synthInstance.maxSize 4096

/-- Spectator integer strand. -/
structure Strand (k : Square.NF) (S L : Obj.{0}) [HIdx S] [HFinite L] where
  map : zMat S → k.mat L L
  legal_map : Legal map
  map_add (P Q) : map (P+Q) = map P + map Q
  map_mul (P Q) : map (P*Q) = map P * map Q
  map_one : map 1 = 1
  ok (P) : NF.OK (map P)
  height (P) : NF.ht (map P) ≤ zHt P

def strandProduct (k : NF) (S I : Obj.{0}) [HIdx S] [HFinite I] :
    Strand k S (S ×ᵢ I) :=
  ⟨k.hawser I, by legal, k.hawser_add I,k.hawser_mul I,k.hawser_one I,
    k.hawser_ok I,k.hawser_ht I⟩


attribute [legal] Strand.legal_map

structure Hawser (z : Station) (S : Obj.{0}) [HIdx S]
    extends Strand z.k S z.L

namespace Hawser

variable {z : Station} {S : Obj.{0}} [HIdx S]
variable (w : Hawser z S)

lemma ht (P : zMat S) : z.ht (w.map P) ≤ zHt P / z.n :=
  div_le_div_of_nonneg_right (w.height P) (by trop)

lemma price (P : zMat S) : z.price (w.map P) ≤ zHt P / z.n :=
  (z.price_le (w.ok _)).trans (w.ht P)

@[trop_unfold] def FitsSeat (z : Station) (P : zMat S) : Prop :=
  zHt P / z.n ≤ z.d.v

lemma cheap {P : zMat S} (h : FitsSeat z P) : z.Cheap (w.map P) := by trop [w.price P]

omit [HIdx S] in
lemma fits_of_loads {P : zMat S}
    (hu : z.u.Mod pasFuel) (hn : Igneous.pencilWidth ≼ₐ[z.u.v] z.n) (h : LoadsMat P) :
    FitsSeat z P := by trop

lemma full {P Q : zMat S} (h : Q * P = 1) : z.Full (w.map P) := by
  have e : w.map Q * w.map P = 1 := by rw [← w.map_mul,h,w.map_one]
  generalize w.map Q = M at e
  have zz := z.finite
  standardize with e zz
  classical
  let := @Fintype.ofFinite _ zz
  apply Function.LeftInverse.injective (g := M.mulVec)
  intro v
  rw [Matrix.mulVec_mulVec,e,Matrix.one_mulVec]


private lemma vert_mul (p) (A B : z.mat) :
    z.vertical p (A*B) = z.vertical p A * z.vertical p B := by standardize; rfl

private lemma vert_one (z : Station) (p) : z.vertical p 1 = 1 := by standardize; rfl


section

def cold (s : Slot) : Board S (z.X s) where
  seat P := z.ver s (w.map P)
  mount P _ := z.pilot s (z.vert (w.map P))
  seat_legal := by legal
  mount_legal := by legal

@[legal] theorem legal_cold : Legal w.cold := by unfold cold; legal

lemma cold_covers {s : Slot} (hs : z.Live s) : (w.cold s).Covers (FitsSeat z) where
  cheap := by intros; trop
  add {P Q} hp hq := by
    dsimp only [cold]
    rw [w.map_add,z.ver_add hs (w.cheap hp) (w.cheap hq)]
  mul {P Q} hp hq := by
    dsimp only [cold]
    rw [w.map_mul,z.ver_mul hs (w.cheap hp) (w.cheap hq)]
    rfl
  one := by dsimp only [cold]; rw [w.map_one,z.ver_one hs]; rfl
  mount {P Q} hp _ _ h := by
    refine z.pilot_hom hs ⟨?_,fun σ => ?_⟩
    · rw [z.priceB_vert]
      exact (w.price P).trans hp
    · rw [z.vert_apply]
      exact w.full h

lemma cold_fueled {s : Slot}
    (hu : z.u.Mod pasFuel) (hn : Igneous.pencilWidth ≼ₐ[z.u.v] z.n)
    (hs : z.Live s) : (w.cold s).Fueled :=
  ⟨(w.cold_covers hs).weaken LoadsMat.of_limited (fits_of_loads hu hn)⟩

end


lemma flies (s p m) (P : zMat S) : z.FliesV s p m m (w.map P) := by
  apply z.flies_coherent _ _ le_rfl le_rfl
  · have h := w.ok P
    standardize with h
    intro v σ i j
    exact finEmb_norm_le_one v ⟨_,(h i j).map σ⟩
  · standardize; intros; rfl


def hot (s : Slot) (p : HPrime) (m : Mode) : Board S (z.Y s p m) where
  seat P := z.verY s p m m (w.map P)
  mount P _ := z.pilotY s p m (z.vertical p (w.map P))
  seat_legal := by legal
  mount_legal := by legal

@[legal] theorem legal_hot : Legal w.hot := by unfold hot; legal

variable {s : Slot} {p : HPrime} {m : Mode}

lemma hot_covers (hs : z.Live s) (hp : z.Has p) (hm : z.PilotMode m) :
    (w.hot s p m).Covers (fun _ => True) where
  cheap := by intros; trivial
  add {P Q} _ _ := by
    dsimp only [hot,Plates.verY]
    rw [← z.fly_add hs hp hm.valid hm.valid (w.flies ..) (w.flies ..),w.map_add]
    congr 1; standardize; rfl
  mul {P Q} _ _ := by
    dsimp only [hot,Plates.verY]
    rw [w.map_mul,vert_mul]
    exact z.fly_mul hs hp hm.valid hm.valid hm.valid (w.flies ..) (w.flies ..)
  one := by dsimp only [hot,Plates.verY]; rw [w.map_one, vert_one]; exact z.fly_one hs hp hm.valid
  mount {P Q} _ _ h _ := by
    refine z.pilotY_hom hs hp hm ⟨w.flies ..,_,w.flies _ _ _ Q,?_⟩
    rw [← vert_mul, ← w.map_mul, h, w.map_one, vert_one]


lemma hot_fueled (hs : z.Live s) (hp : z.Has p) (hm : z.PilotMode m) :
    (w.hot s p m).Fueled :=
  ⟨(w.hot_covers hs hp hm).weaken LoadsMat.of_limited (fun _ => trivial)⟩

end Hawser
end OAI.NumberTheory.RankCircuits.Pas
