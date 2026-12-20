/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Tuning
public import OAI.NumberTheory.RankCircuits.Collision.Playlist

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Pas
variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {κD : HX.Sig G} {D : HX G κD} {V : C.Obj} {W : D.Obj}
variable {S : NSA.Obj.{0}} [HIdx S] [Testable S] [Nonempty S]
variable {b : Board S V}

lemma Solo.fold {b' : Board S W} {X Y} {L H T} {fee}
    (v : Venue g b) (w : Venue g b')
    (x : Book g b X) (y : Book g b Y)
    (l : Book g b' L) (h : Book g b' H) (t : Book g b' T)
    (sc : ∀ i, let j := iconst S i; Solo fee (X j) (Y j) (L j) (H j) (T j)) :
    let j := iid S; Solo fee (X j) (Y j) (L j) (H j) (T j) := by
  have a := (v.ntr y).eq (v.ntr x) (fun i => (sc i).in_tr)
  have b := (w.ntr t).eq (w.ntr l) (fun i => (sc i).temp_tr)
  have c := (w.nowe h t).le (.const fee) (fun i => (sc i).owing)
  have d := (v.sq x y).eq (w.sq l t) (fun i => (sc i).level)
  exact ⟨a,b,c,d⟩

lemma Resonant.fold {X Y L H} {t err}
    (v : Venue g b)
    (x : Book g b X) (l : Book g b L) (h : Book g b H) (y : Book g b Y)
    (sc : ∀ i, let j := iconst S i; Resonant t err (X j) (L j) (H j) (Y j)) :
    let j := iid S; Resonant t err (X j) (L j) (H j) (Y j) := by
  have g := l.seg h (std t)
  have p : 1-G.ofReal t ≼ 1 := by trop [HasSt.ofReal G t]
  have q := (HasSt.ofReal G t).bdd
  have r : G.ofReal t*(1-G.ofReal t) ≼ 1 := by trop
  have m : Track (fun j => miss (X j) (L j) (H j) t) :=
    ((((v.sq x l).mul p).add ((v.sq x h).mul q)).sub ((v.sq l h).mul r)).sub (v.sq x g)
  have a := m.eq (.const 0) (fun i => (sc i).gap)
  have b := (v.sq g (x.add y)).le (.const (G.ofReal err ^ 2)) (fun i => (sc i).bleed)
  exact ⟨a,b⟩

end OAI.NumberTheory.RankCircuits.Collision
