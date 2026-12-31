module

public import OAI.NumberTheory.Langlands.Cube.Total
public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.View
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps
import OAI.NumberTheory.Langlands.TriCat.TriAPI
import OAI.NumberTheory.Langlands.Cube.Triangle
import OAI.NumberTheory.Langlands.Cube.LayerEff
import OAI.NumberTheory.Langlands.DG.EffTri

/-!
# Cutting a cube in a thin index category
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Ribbon

open _root_.CategoryTheory Functor DG Cube

universe u
variable {n : ℕ} {D : Type u} [Category.{0} D] [Preadditive D] [Linear ℚ D]
  {J : Type} [Preorder J]

structure Cut (i : Fin (n+1)) (left right whole : Vtx (n+1) ⥤ J) : Prop where
  low s : left.obj (face i false s) = whole.obj (face i false s)
  high s : right.obj (face i true s) = whole.obj (face i true s)
  mid s : left.obj (face i true s) = right.obj (face i false s)

variable {i : Fin (n+1)} {L R W : Vtx (n+1) ⥤ J} (X : J ⥤ D)

private lemma boundary {a b : Vtx n ⥤ J}
    (p : a = faceF i false ⋙ W) (q : b = faceF i true ⋙ W) :
    ∃ f : a ⟶ b, ∃ g : _ ⟶ tot (W ⋙ X),
      (cpx D).Tri ((totFunctor n D).map (whiskerRight f X)) g := by
  subst a b
  exact ⟨whiskerRight (link i) W,Cube.tri i (W ⋙ X)⟩

private lemma match_face {u v : Bool}
    (p : ∀ s, L.obj (face i u s) = R.obj (face i v s)) :
    faceF i u ⋙ L = faceF i v ⋙ R :=
  CategoryTheory.Functor.ext p (fun _ _ _ => Subsingleton.elim ..)

theorem Cut.ext (c : Cut i L R W) :
    (cpx D).triCat.ext (tot (L ⋙ X)) (tot (W ⋙ X)) (tot (R ⋙ X)) := by
  obtain ⟨f,_,s⟩ := boundary X (match_face c.low).symm rfl
  obtain ⟨g,_,t⟩ := boundary X (match_face c.mid) (match_face c.high).symm
  obtain ⟨k,_,u⟩ := boundary (i := i) (W := W) X rfl rfl
  rw [Subsingleton.elim k (f ≫ g),whiskerRight_comp,map_comp] at u
  exact TriCat.tri.oct_ext s t u

abbrev Box (t : Fin n → ℚ) := Set.Icc 0 t

def corner (a b : Fin n → ℚ) (s : Vtx n) : Fin n → ℚ :=
  fun j => if s j then b j else a j

lemma corner_mono {a b : Fin n → ℚ} (h : a ≤ b) : Monotone (corner a b) := by
  intro s t l j
  unfold corner
  split
  · rw [ite_eq_left ((l j) (by assumption))]
  split
  · exact h j
  · exact le_rfl

lemma corner_bot (a b : Fin n → ℚ) : corner a b ⊥ = a := rfl
lemma corner_top (a b : Fin n → ℚ) : corner a b ⊤ = b := rfl

def corners {t : Fin n → ℚ} {a b : Box t} (h : a ≤ b) : Vtx n ⥤ Box t where
  obj s := ⟨corner a.val b.val s, a.2.1.trans (corner_mono h bot_le),
    (corner_mono h le_top).trans b.2.2⟩
  map f := homOfLE (corner_mono h (Cube.le f))
  map_id _ := Subsingleton.elim ..
  map_comp _ _ := Subsingleton.elim ..

variable {t : Fin (n+1) → ℚ} {a b : Box t}

lemma corner_cut (h : a ≤ b) {p q : Box t} (l : a ≤ p) (r : q ≤ b)
    (hp : ∀ j, j ≠ i → p.val j = b.val j)
    (hq : ∀ j, j ≠ i → q.val j = a.val j)
    (m : p.val i = q.val i) :
    Cut i (corners l) (corners r) (corners h) where
  low s := by
    refine Subtype.ext (funext fun j => ?_)
    simp only [corners,corner]
    obtain rfl | e := eq_or_ne j i
    · rw [face_i]; rfl
    · rw [hp j e]
  high s := by
    refine Subtype.ext (funext fun j => ?_)
    simp only [corners,corner]
    obtain rfl | e := eq_or_ne j i
    · rw [face_i]; rfl
    · rw [hq j e]
  mid s := by
    refine Subtype.ext (funext fun j => ?_)
    simp only [corners,corner]
    obtain rfl | e := eq_or_ne j i
    · rw [face_i,face_i]; exact m
    · rw [hp j e,hq j e,(face_step _ _).same j e]

open Function

section
variable {α : Type} [Preorder α] {f g : Fin (n+1) → α} {x : α}

private lemma update_le (l : f ≤ g) (h : x ≤ g i) : update f i x ≤ g :=
  fun j => by
    obtain rfl | e := eq_or_ne j i
    · rwa [update_self]
    · rw [update_of_ne e]; exact l j

private lemma le_update (l : f ≤ g) (h : f i ≤ x) : f ≤ update g i x :=
  update_le (α := αᵒᵈ) l h

private lemma update_lt (l : f ≤ g) (h : x < g i) : update f i x < g :=
  Pi.lt_def.mpr ⟨update_le l h.le,i,by rwa [update_self]⟩
end

/-- If all cubes with equal edge lengths are in an extension-closed
class, then so are all cuboids with positive integral multiples of
that length. -/
theorem subdivide (X : Box t ⥤ D) {P : (cpx D).Obj → Prop}
    (ext : ∀ {x y z}, (cpx D).triCat.ext x y z → P x → P z → P y)
    {d : ℚ} (d0 : 0 < d)
    (cell : ∀ {p q : Box t} (l : p ≤ q), (∀ j, q.val j - p.val j = d) →
      P (tot (corners l ⋙ X)))
    (h : a ≤ b) {m : Fin (n+1) → ℕ}
    (span : ∀ j, b.val j - a.val j = (m j + 1 : ℚ) * d) :
    P (tot (corners h ⋙ X)) := by
  induction m using (wellFounded_lt (α := Fin (n+1) → ℕ)).induction generalizing a b with
  | h m ih =>
    by_cases u : ∀ i, m i = 0
    · exact cell h (fun j => by simp [span,u])
    obtain ⟨i,mi⟩ := not_forall.mp u
    let c := a.val i + d
    have ca : a.val i ≤ c := le_add_of_nonneg_right d0.le
    have bc : c ≤ b.val i := by
      have : d ≤ b.val i - a.val i := by
        rw [span]
        exact le_mul_of_one_le_left d0.le (le_add_of_nonneg_left (Nat.cast_nonneg _))
      exact add_le_of_le_sub_left this
    have ap : a.val ≤ update b.val i c := le_update h ca
    have qb : update a.val i c ≤ b.val := update_le h bc
    let p : Box t := ⟨_,a.2.1.trans ap,(update_le le_rfl bc).trans b.2.2⟩
    let q : Box t := ⟨_,a.2.1.trans (le_update le_rfl ca),qb.trans b.2.2⟩
    refine ext ((corner_cut (i := i) h (show a ≤ p from ap) (show q ≤ b from qb)
      (fun _ e => update_of_ne e _ _) (fun _ e => update_of_ne e _ _)
      (by simp [p,q])).ext X) ?_ ?_
    · refine ih (update m i 0) (update_lt le_rfl (Nat.pos_of_ne_zero mi)) _ ?_
      intro j
      simp only [p]
      obtain rfl | e := eq_or_ne j i
      · simp [c]
      · rw [update_of_ne e,update_of_ne e,span]
    · refine ih (update m i (m i-1)) (update_lt le_rfl (by omega)) _ ?_
      intro j
      simp only [q]
      obtain rfl | e := eq_or_ne j i
      · rw [update_self,update_self,Nat.cast_sub (by omega),Nat.cast_one,sub_add_cancel]
        unfold c
        rw [← sub_sub,span,add_mul,one_mul,add_sub_cancel_right]
      · rw [update_of_ne e,update_of_ne e,span]

def ends {t : Fin n → ℚ} (u : 0 ≤ t) : Vtx n ⥤ Box t :=
  corners (a := (⟨0,le_rfl,u⟩ : Box t)) (b := ⟨t,u,le_rfl⟩) u

open Supply Filter

theorem of_squares {t : Fin n → ℚ} (X : Box t ⥤ D) {P : (cpx D).Obj → Prop}
    (ext : ∀ {x y z}, (cpx D).triCat.ext x y z → P x → P z → P y)
    (t0 : ∀ j, 0 < t j)
    (cell : ∀ {p q : Box t} (l : p ≤ q) {d : ℚ}, 0 < d →
      (∀ j, q.val j - p.val j = d) → P (tot (corners l ⋙ X))) :
    P (tot (ends (fun j => (t0 j).le) ⋙ X)) := by
  cases n with
  | zero => exact cell _ one_pos fun j => Fin.elim0 j
  | succ n =>
    have e : ∀ᶠ k in atTop, ∀ j, Aligned k (t j) :=
      eventually_all.mpr fun _ => Aligned.eventually_aligned _
    obtain ⟨k,g⟩ := e.exists
    refine subdivide X ext (mesh_pos k) (fun l => cell l (mesh_pos k)) _
      (m := fun j => ⌊t j * k.factorial⌋₊ - 1) (fun j => ?_)
    have h := (g j).floor (t0 j).le
    simp only [Pi.zero_apply,sub_zero]
    cases w : ⌊t j * k.factorial⌋₊ with
    | zero => exact ((t0 j).ne (by simpa [w] using h)).elim
    | succ i => rw [w,Nat.cast_succ] at h; exact h.symm

end Ribbon

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest

/-!
# Concatenation criteria for tester positivity
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Ribbon

open _root_.CategoryTheory DG Cube PIT Supply Stock Filter

variable {I : Type} {M : Machine I} {S : Stock M} {n : ℕ}

section
variable {J : Type} [Preorder J]

theorem cut_positive [Serre.Available.{0}] (b : S.BrightL)
    {i : Fin (n+1)} {L R W : Vtx (n+1) ⥤ J} (c : Cut i L R W)
    {X : J ⥤ S.PacketL}
    (l : S.PositiveL (L ⋙ X)) (r : S.PositiveL (R ⋙ X))
    (convex : ∀ {m u},
      (∀ s, GlintL S.s m (u * (X.obj (W.obj s)).val)) →
      ∀ j, GlintL S.s m (u * (X.obj j).val)) :
    S.PositiveL (W ⋙ X) := by
  intro m u _ v g D h d
  have f j := b (convex g j)
  let Y : J ⥤ S.reader.heart.C :=
    { obj := fun j => S.reader.obj (u * (X.obj j).val)
      map := fun s => seeL u (X.map s)
      map_id := fun j => by rw [X.map_id,seeL_id (f j)]
      map_comp := fun _ _ => by rw [X.map_comp,seeL_comp _ _ (f _) (f _) (f _)] }
  change cpx.Acyclic (tot (W ⋙ Y))
  let D' := fun p : S.PacketL => S.Fit (u * p.val)
  exact cpx.thick_acyclic.mid (c.ext Y)
    (l v (fun _ => convex g _) D' (fun _ x => x) (fun _ => f _))
    (r v (fun _ => convex g _) D' (fun _ x => x) (fun _ => f _))

end

/-- A raw pre-diagram. -/
structure Pattern (M : Machine I) (J : Type) [Preorder J] where
  obj : J → Sheet M.N Idle
  map {s t} : s ≤ t → MX M (obj s).box (obj t).box

namespace Pattern

variable {J : Type} [Preorder J] (X : Pattern M J)

@[implicit_reducible]
def board (B : Vtx n ⥤ J) : Board M Idle n where
  obj s := X.obj (B.obj s)
  map l := X.map (B.map (Cube.hom l)).le

structure Comm (U : UFrame I) : Prop where
  id s : (X.map (le_refl s)).Same U (MX.id _ _)
  seq {s t u} (l : s ≤ t) (r : t ≤ u) :
    ((X.map l).seq (X.map r)).Same U (X.map (l.trans r))

variable {X}

lemma Comm.board {U} (c : X.Comm U) (B : Vtx n ⥤ J) : (X.board B).Comm U :=
  ⟨fun _ => c.id _,fun _ _ => c.seq _ _⟩

@[implicit_reducible]
def wl (X : Pattern M J) (u : Sheet M.N Idle) : Pattern M J where
  obj j := u * X.obj j
  map l := (X.map l).wl u.box

lemma wl_board (u : Sheet M.N Idle) (B : Vtx n ⥤ J) :
    (X.wl u).board B = (X.board B).wl u := rfl

lemma Comm.wl {U} (c : X.Comm U) (u : Sheet M.N Idle) : (X.wl u).Comm U :=
  ⟨fun s => by simpa only [MX.wl_id] using! (c.id s).wl u.box,
    fun l r => by simpa only [MX.wl_seq] using! (c.seq l r).wl u.box⟩

variable [Serre.Available.{0}]

lemma see_same {p q f g} (h : MX.Same S.U f g) : S.see p q f = S.see p q g :=
  see_eq (Null.same (h.mono fun _ e j => sub_eq_zero.mpr (e j)))

variable (c : X.Comm S.U) (f : ∀ j, S.Fit (X.obj j))

@[implicit_reducible]
def Comm.view : J ⥤ S.reader.heart.C where
  obj j := S.reader.obj (X.obj j)
  map h := S.see _ _ (X.map h.le)
  map_id j := (see_same (c.id j)).trans (see_id (f j))
  map_comp h k :=
    ((see_comp (f _) (f _) (f _) _ _).trans (see_same (c.seq h.le k.le))).symm

lemma exact_iff (B : Vtx n ⥤ J) :
    S.reader.Exact (X.board B) ↔ cpx.Acyclic (tot (B ⋙ c.view f)) := by
  rw [acyclic_tot_iff]
  rfl

include c f in
theorem cut_exact {i : Fin (n+1)} {L R W : Vtx (n+1) ⥤ J}
    (k : Cut i L R W) (l : S.reader.Exact (X.board L)) (r : S.reader.Exact (X.board R)) :
    S.reader.Exact (X.board W) := by
  rw [exact_iff c f] at l r ⊢
  exact cpx.thick_acyclic.mid (k.ext _) l r

variable {t : Fin n → ℚ} {Y : Pattern M (Box t)}

theorem exact_of_squares (t0 : ∀ j, 0 < t j)
    (c : Y.Comm S.U) (f : ∀ j, S.Fit (Y.obj j))
    (cell : ∀ {p q : Box t} (l : p ≤ q) {d : ℚ}, 0 < d →
      (∀ j, q.val j - p.val j = d) → S.reader.Exact (Y.board (corners l))) :
    S.reader.Exact (Y.board (ends (fun j => (t0 j).le))) := by
  rw [exact_iff c f]
  exact of_squares _ (fun e => cpx.thick_acyclic.mid e) t0 fun l _ pd hd =>
    (exact_iff c f _).mp (cell l pd hd)

theorem marked_of_squares (t0 : ∀ j, 0 < t j)
    (c : Y.Comm S.U) (b : S.BrightL)
    (cell : ∀ {p q : Box t} (l : p ≤ q) {d : ℚ}, 0 < d →
      (∀ j, q.val j - p.val j = d) → S.MarkedPositive (Y.board (corners l)))
    (convex : ∀ {m u},
      (∀ s, GlintL S.s m (u * Y.obj ((ends (fun j => (t0 j).le)).obj s))) →
      ∀ j, GlintL S.s m (u * Y.obj j)) :
    S.MarkedPositive (Y.board (ends (fun j => (t0 j).le))) := by
  intro m u _ v g
  have gg : ∀ j, GlintL S.s m (u * Y.obj j) := convex g
  rw [← wl_board]
  refine exact_of_squares t0 (c.wl u) (fun j => b (gg j)) ?_
  intro _ _ l d pd hd
  rw [wl_board]
  exact cell l pd hd v (fun _ => gg _)

end Pattern

end Ribbon

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
