module

public import OAI.NumberTheory.Langlands.AG.Cup.Stage
public import OAI.NumberTheory.Langlands.AG.GD.FF
import OAI.NumberTheory.Langlands.AG.GD.Composition

/-!
Cartesian stages along pullbacks.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shuttle

open Langlands
open Cup GD

variable {k : Type} [Field k] {X Y O O' Z : Space k} {G : GD O} {G' : GD O'}
variable {H : GD X} {I : GD Y} {f : X ⟶ O} {p : Y ⟶ O'} {u : Y ⟶ X} {r : O' ⟶ O}
    (s : IsPullback p u r f)
variable {F : Map H G f} (c : Cart F) (R : Map G' G r)

include s c in
theorem launch : ∃ (I : GD Y) (P : Map I G' p) (U : Map I H u),
    Cart P ∧ P.arr ≫ R.arr = U.arr ≫ F.arr := by
  obtain ⟨w,w₁,w₂⟩ := c.pb.exists_lift (pb.fst G'.src p ≫ R.arr) (pb.snd .. ≫ u)
    (by ext1 A a; simp only [comp_app,R.src]; rw [(pb.isPullback ..).w_app, s.w_app])
  have ran {A} (a : pb G'.src p A) :
      F.arr.app (w.app a) = R.arr.app a.val.1 := congrArg (·.app a) w₁
  have src {A} (a : pb G'.src p A) :
      H.src.app (w.app a) = u.app a.val.2 := congrArg (·.app a) w₂
  obtain ⟨v,v₁,v₂⟩ := s.exists_lift (pb.fst G'.src p ≫ G'.tgt) (w ≫ H.tgt)
    (by
      ext1 A a
      simp only [comp_app, ← R.tgt, ← F.tgt, ran]
      rfl)
  have proj {A} (a : pb G'.src p A) :
      p.app (v.app a) = G'.tgt.app a.val.1 := congrArg (·.app a) v₁
  have target {A} (a : pb G'.src p A) :
      u.app (v.app a) = H.tgt.app (w.app a) := congrArg (·.app a) v₂
  have link {A} {a b : pb G'.src p A} (h : v.app a = b.val.2) :
      H.tgt.app (w.app a) = H.src.app (w.app b) := by rw [src, ← target,h]
  have comp {A} (a b d : pb G'.src p A) (h : v.app a = b.val.2) (g)
      (l : d.val.1 = G'.comp a.val.1 b.val.1 g) (e : d.val.2 = a.val.2) :
      w.app d = H.comp (w.app a) (w.app b) (link h) := by
    apply c.pb.app_ext
    · rw [ran,l,F.comp,R.comp]
      exact G.comp_congr (ran _).symm (ran _).symm
    · rw [H.src_comp,src,src,e]
  let D : G'.Action p := {
    act a y e := v.app ⟨(a,y),e⟩
    app_act _ _ _ := proj _
    act_map φ a y e := v.naturality φ ⟨(a,y),e⟩
    act_id x y e := by
      have ey := (G'.src_id x).symm.trans e
      apply s.app_ext
      · exact (proj _).trans ((G'.tgt_id x).trans ey)
      · erw [target, show w.app _ = H.id.app (u.app y) from
          c.pb.app_ext ((ran _).trans ((R.map_id _).trans (by rw [F.map_id,ey,s.w_app])))
            ((src _).trans (H.src_id _).symm),
          H.tgt_id]
    act_comp a b y h e := by
      apply s.app_ext
      · erw [proj,proj]; exact G'.tgt_comp a b h
      · erw [target,target]
        let a' : pb G'.src p _ := ⟨(a,y),e⟩
        let b' : pb G'.src p _ := ⟨(b,v.app a'), h.symm.trans (proj a').symm⟩
        exact (congrArg H.tgt.app (comp a' b' ⟨(_,y), (G'.src_comp _ _ h).trans e⟩
          rfl h rfl rfl)).trans (H.tgt_comp ..) }
  exact ⟨D.gd,D.map, ⟨w,src,fun _ => (target _).symm,fun a b h => comp a b _ h _ rfl rfl⟩,.action D,w₁.symm⟩

variable {R} {P : Map I G' p} {U : Map I H u}
    (cp : Cart P) (e : P.arr ≫ R.arr = U.arr ≫ F.arr)
include s c cp e

lemma bow : IsPullback P.arr U.arr R.arr F.arr := by
  refine isPullback_of_app e ?_ ?_
  · intro A a b h k
    apply cp.pb.app_ext h
    exact s.app_ext (by rw [← P.src, ← P.src,h]) (by rw [← U.src, ← U.src,k])
  · intro A b d h
    obtain ⟨y,hy,ry⟩ := s.exists_app (G'.src.app b) (H.src.app d)
      (by rw [← R.src,← F.src,h])
    obtain ⟨a,ha,sa⟩ := cp.pb.exists_app b y hy.symm
    exact ⟨a,ha,c.pb.app_ext (((congrArg (·.app a) e).symm.trans (congrArg R.arr.app ha)).trans h)
      (by rw [U.src,sa,ry])⟩

lemma climb {J : GD Z} {a : Z ⟶ O'} {b : Z ⟶ X} (A : Map J G' a) (B : Map J H b)
    (d : Z ⟶ Y) (ha : d ≫ p = a) (hb : d ≫ u = b)
    (g : A.arr ≫ R.arr = B.arr ≫ F.arr) :
    ∃ D : Map J I d, D.arr ≫ P.arr = A.arr ∧ D.arr ≫ U.arr = B.arr := by
  have t := bow s c cp e
  obtain ⟨w,r,v⟩ := t.exists_lift _ _ g
  have l {T} (z : J.arr T) : P.arr.app (w.app z) = A.arr.app z := congrArg (·.app z) r
  have k {T} (z : J.arr T) : U.arr.app (w.app z) = B.arr.app z := congrArg (·.app z) v
  subst a b
  let D : Map J I d := {
    arr := w
    src z := s.app_ext (by rw [← P.src,l,A.src];rfl) (by rw [← U.src,k,B.src];rfl)
    tgt z := s.app_ext (by rw [← P.tgt,l,A.tgt];rfl) (by rw [← U.tgt,k,B.tgt];rfl)
    comp a b h := t.app_ext
      (by rw [l,A.comp,P.comp]; exact G'.comp_congr (l _).symm (l _).symm)
      (by rw [k,B.comp,U.comp]; exact H.comp_congr (k _).symm (k _).symm) }
  exact ⟨D,r,v⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shuttle
