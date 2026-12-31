module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Action.Model
public import OAI.NumberTheory.Langlands.AG.Grass.API
import OAI.NumberTheory.Langlands.LatticeModifications.IncSpace
import OAI.NumberTheory.Langlands.LatticeModifications.ChainPerfect
import OAI.NumberTheory.Langlands.LatticeModifications.ChainProper
import OAI.NumberTheory.Langlands.LatticeModifications.Modify
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.LatticeModifications.Distance
import OAI.NumberTheory.Langlands.AG.PerfectionClosed

/-! # Panel tower for Hasse graph model -/

section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Action
open AG Space _root_.CategoryTheory

variable {p : ℕ} [Fact p.Prime] {n b D : ℕ}
    {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
    {X : Space k} {G : GD X} {s : GhostSystem p G n}
    {F : Action s D} {L : s.Lat} {σ : Sig b n}
    {A B : CommAlgCat.{0} k}

namespace Tower

/-- Lattice family, on perfect tests. -/
structure Row (p : ℕ) [Fact p.Prime] [ZeroCast k p] (n : ℕ) (X : Space k) where
  atPt {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) : Lat p n A
  map {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
    (φ : A ⟶ B) (x : X A) :
    (atPt x).map φ.hom.toRingHom = atPt (X.map φ x)

namespace Row

def pull {Y : Space k} (f : Y ⟶ X) (r : Row p n X) : Row p n Y where
  atPt y := r.atPt (f.app y)
  map _ _ := by rw [r.map, f.naturality]

def ofLat (r : s.Lat) : Row p n X := ⟨r.atPt,r.map⟩

variable [PerfectLocal p X]

private def toLat (r : Row p n X) : X ⟶ lat p k n :=
  PerfectLocal.lift p (fun x => (r.atPt x).pt)
    (fun _ _ => by rw [← r.map, Lat.pt_map])

private lemma app (r : Row p n X) [PerfectRing A p] (x : X A) :
    r.toLat.app x = (r.atPt x).pt :=
  by rw [toLat,PerfectLocal.lift_app]; exact fun _ _ => by rw [← r.map,Lat.pt_map]

end Row

/-- Condition on perfect tests given by a closed subset. -/
def Closed (p : ℕ) (P : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p], X A → Prop) : Prop :=
  ∃ T : Set X.Pt, IsClosed T ∧ ∀ {A : CommAlgCat.{0} k} [PerfectRing A p]
    (x : X A), P x ↔ ∀ t, point x t ∈ T

lemma Row.closed_le [PerfectLocal p X] (r s : Row p n X)
    (h : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A), Commens (r.atPt x) (s.atPt x)) :
    Closed p (fun x => r.atPt x ≤ s.atPt x) := by
  have : lat.Close r.toLat s.toLat := by
    intro A _ x
    rw [r.app,s.app,Lat.pt_commens]
    exact h x
  obtain ⟨_,ht,e⟩ := this.closed_le
  exact ⟨_,ht,fun x => by rw [← e,r.app,s.app,Lat.pt_le]⟩


def Edge (d : ℕ) (down : Bool) (L M : Lat p n A) : Prop :=
  if down then L.Down d M else M.Down d L

private structure Pane (r : Row p n X) (d : ℕ) (down : Bool) where
  Y : Space k
  f : Y ⟶ X
  rep : Representable f
  uc : UniversallyClosed f
  per : PerfectLocal p Y
  row : Row p n Y
  edge {A : CommAlgCat.{0} k} [PerfectRing A p] (y : Y A) :
    Edge d down (r.atPt (f.app y)) (row.atPt y)
  lift {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) (L : Lat p n A)
    (h : Edge d down (r.atPt x) L) :
    ∃ y : Y A, f.app y = x ∧ row.atPt y = L
  uniq {A : CommAlgCat.{0} k} [PerfectRing A p] {y z : Y A}
    (e : f.app y = f.app z) (h : row.atPt y = row.atPt z) : y = z

private lemma pane [PerfectLocal p X] [Grass.API] (r : Row p n X) (d : ℕ)
    (hd : d ≤ n) (down : Bool) : Nonempty (Pane r d down) := by
  rcases d.eq_zero_or_pos with rfl | pos
  · have e {A : CommAlgCat.{0} k} [PerfectRing A p] (L M : Lat p n A) :
        Edge 0 down L M ↔ L = M := by cases down <;> simp [Edge,Lat.down_zero, eq_comm]
    exact ⟨⟨X,𝟙 _, CompStable.id _, CompStable.id _, inferInstance,r,
      fun _ => (e ..).mpr rfl, fun x _ h => ⟨x,rfl,(e ..).mp h⟩, fun h _ => h⟩⟩
  let s : Step n Unit := ⟨(),down,d,pos,hd⟩
  let g : X ⟶ latSpace p k n Unit := pi.lift (fun _ => r.toLat)
  let u := chain.src p k [s]
  let R : Row p n (pb u g) := {
    atPt y := lat.lattice (y.val.1.tgt ())
    map φ _ := lat.map_lattice φ _
  }
  refine ⟨⟨pb u g,pb.snd _ _,(chain.src_representable ..).pb_snd _,
    (chain.src_universallyClosed ..).pb_snd _,inferInstance,R,?_,?_,?_⟩⟩
  · rintro A _ ⟨⟨z,x⟩,e⟩
    change Edge d down (r.atPt x) (lat.lattice (z.tgt ()))
    have src : z.src () = (r.atPt x).pt := (congrFun e ()).trans (r.app x)
    by_cases h : down = true
    · rw [Edge,ite_eq_left h,← Lat.pt_down,lat.pt_lattice, ← src]
      exact z.edge_single.down h
    · rw [Edge,ite_eq_right h,← Lat.pt_down,lat.pt_lattice, ← src]
      exact z.edge_single.up (Bool.eq_false_iff.mpr h)
  · intro A _ x L h
    have e : latSpace.Edge s (g.app x) (fun _ => L.pt) := by
      refine ⟨?_, fun _ hn => (hn rfl).elim⟩
      change if down then lat.Down d (r.toLat.app x) _ else lat.Down d _ (r.toLat.app x)
      rw [r.app,Lat.pt_down,Lat.pt_down]
      exact h
    refine ⟨⟨⟨Path.single _ _ _ e,x⟩,rfl⟩,rfl,Lat.pt_injective ?_⟩
    exact lat.pt_lattice _

  · rintro A _ ⟨⟨z,x⟩,e⟩ ⟨⟨z',x'⟩,e'⟩ xe t
    obtain rfl : x = x' := xe
    change lat.lattice (z.tgt ()) = lat.lattice (z'.tgt ()) at t
    have src : z.src = z'.src := e.trans e'.symm
    have tgt : z.tgt = z'.tgt := by
      funext ⟨⟩
      rw [← lat.pt_lattice (z.tgt ()), t, lat.pt_lattice]
    have he : z = z' := by
      rw [z.eq_single,z'.eq_single]
      congr
    cases he; rfl

abbrev Slot (σ : Sig b n) := σ.State × Fin (2*b+1)

def arg {α : Sort*} (root : α) (C : Slot σ → α) (w : Slot σ) : α :=
  Fin.cases root (fun j => C (w.1,j.castSucc)) w.2

def down (w : Slot σ) : Bool := Fin.cases false (fun _ => true) w.2

def rank (w : Slot σ) : ℕ :=
  Fin.cases (σ.rank w.1) (fun j => σ.rank (σ.go w.1 j)) w.2

def Link (root : Lat p n A) (C : Slot σ → Lat p n A) (w : Slot σ) : Prop :=
  Edge (rank w) (down w) (arg root C w) (C w)

private lemma rank_le (w : Slot σ) : rank w ≤ n := by
  obtain ⟨i,j⟩ := w
  cases j using Fin.cases <;> simp [rank, σ.rank_le]

private lemma arg_map {α β : Type*} (f : α → β) (r : α)
    (C : Slot σ → α) (w) : f (arg r C w) = arg (f r) (f ∘ C) w := by
  obtain ⟨i,j⟩ := w
  cases j using Fin.cases <;> simp [arg]

private lemma arg_congr {α : Sort*} {r r' : α} {C C' : Slot σ → α} (e : r = r') (w)
    (h : ∀ v, v.2 < w.2 → C v = C' v) : arg r C w = arg r' C' w := by
  obtain ⟨i,j⟩ := w
  cases j using Fin.cases with
  | zero => exact e
  | succ j => simpa [arg] using h (i,j.castSucc) (Nat.lt_succ_self _)

/-- Tower grown over an initial segment of slots. -/
structure Stage (r : Row p n X) (S : Finset (Slot σ)) where
  Y : Space k
  f : Y ⟶ X
  rep : Representable f
  uc : UniversallyClosed f
  per : PerfectLocal p Y
  C : Slot σ → Row p n Y
  link {A : CommAlgCat.{0} k} [PerfectRing A p] (y : Y A)
    (w) (hw : w ∈ S) :
    Link (r.atPt (f.app y)) (fun v => (C v).atPt y) w
  lift {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) (c : Slot σ → Lat p n A)
    (h : ∀ w, Link (r.atPt x) c w) :
    ∃ y : Y A, f.app y = x ∧ ∀ v ∈ S, (C v).atPt y = c v
  uniq {A : CommAlgCat.{0} k} [PerfectRing A p] {y z : Y A}
    (e : f.app y = f.app z) (h : ∀ v ∈ S, (C v).atPt y = (C v).atPt z) : y = z

open Finset
open scoped Classical in
private lemma advance [Grass.API] {r : Row p n X} {S : Finset (Slot σ)}
    (t : Stage r S) (w) (hw : w ∉ S)
    (h : ∀ u ∈ S, u.2 ≤ w.2) (hall : ∀ u, u.2 < w.2 → u ∈ S) :
    Nonempty (Stage r (insert w S)) := by
  have := t.per
  let a := arg (r.pull t.f) t.C w
  have ae {A : CommAlgCat.{0} k} [PerfectRing A p] (y : t.Y A) : a.atPt y =
      arg (r.atPt (t.f.app y)) (fun v => (t.C v).atPt y) w :=
    arg_map (fun q : Row p n t.Y => q.atPt y) (r.pull t.f) t.C w
  obtain ⟨z⟩ := pane a _ (rank_le w) (down w)
  let C (v) := if v = w then z.row else (t.C v).pull z.f
  have cw : C w = z.row := ite_eq_left rfl
  have co (v) (hv : v ∈ S) : C v = (t.C v).pull z.f :=
    ite_eq_right (by rintro rfl; contradiction)
  refine ⟨⟨z.Y,z.f ≫ t.f,z.rep.comp t.rep,z.uc.comp t.uc,z.per,C,?_,?_,?_⟩⟩
  · intro A _ y v hv
    have le : v.2 ≤ w.2 := (mem_insert.mp hv).elim (by rintro rfl; exact le_rfl) (h _)
    have e : arg (r.atPt ((z.f ≫ t.f).app y)) (fun u => (C u).atPt y) v =
        arg (r.atPt (t.f.app (z.f.app y))) (fun u => (t.C u).atPt (z.f.app y)) v := by
      refine arg_congr rfl _ (fun u hu => ?_)
      rw [co u (hall u (hu.trans_le le))]; rfl
    rw [Link,e]
    rcases mem_insert.mp hv with rfl | hv
    · rw [cw,← ae]; exact z.edge y
    · rw [co v hv]; exact t.link (z.f.app y) v hv

  · intro A _ x c hc
    obtain ⟨y,rfl,hy⟩ := t.lift _ _ hc
    have e : a.atPt y = arg (r.atPt (t.f.app y)) c w := by
      rw [ae]
      exact arg_congr rfl _ (fun v hv => hy v (hall v hv))
    obtain ⟨y,rfl,ey⟩ := z.lift y (c w) (by rw [e]; exact hc w)
    refine ⟨y,rfl,?_⟩
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · rw [cw]; exact ey
    · rw [co v hv]; exact hy v hv
  · intro A _ y y' e g
    apply z.uniq
    · refine t.uniq e fun v hv => ?_
      have := g v (mem_insert_of_mem hv)
      rw [co v hv] at this; exact this
    · rw [← cw]; exact g _ (mem_insert_self ..)


lemma stage [PerfectLocal p X] [Grass.API] (r : Row p n X) (σ : Sig b n) :
    Nonempty (Stage r (univ : Finset (Slot σ))) := by
  classical
  suffices ∀ S : Finset (Slot σ), (∀ u ∈ S, ∀ v, v.2 < u.2 → v ∈ S) →
      Nonempty (Stage r S) from this _ (by simp)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
  intro h
  rcases S.eq_empty_or_nonempty with rfl|hne
  · exact ⟨⟨X,𝟙 _,CompStable.id _,CompStable.id _,inferInstance,fun _ => r,
      fun _ v hv => (notMem_empty v hv).elim, fun x _ _ => ⟨x,rfl,by simp⟩,fun e _ => e⟩⟩
  obtain ⟨w,hw,m⟩ := S.exists_max_image Prod.snd hne
  have hall (u : Slot σ) (hu : u.2 < w.2) : u ∈ S.erase w :=
    mem_erase.mpr ⟨fun e => ne_of_lt hu (congrArg _ e), h w hw u hu⟩
  have le (u) (hu : u ∈ S.erase w) : u.2 ≤ w.2 := m u (mem_of_mem_erase hu)
  obtain ⟨t⟩ := ih (S.erase w) (erase_ssubset hw) (fun u hu v hv => hall v (hv.trans_le (le u hu)))
  rw [← insert_erase hw]
  exact advance t w (notMem_erase _ _) le hall

end Tower
end OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Action

end

/-! # Incidence subspace of panel tower -/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Action.Tower
open AG Space _root_.CategoryTheory

variable {k : Type} [CommRing k] {p : ℕ} {X : Space k}

lemma Closed.and
    {P Q : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p], X A → Prop}
    (h : Closed p P) (g : Closed p Q) :
    Closed p (fun x => P x ∧ Q x) := by
  obtain ⟨T,h,e⟩ := h
  obtain ⟨U,g,f⟩ := g
  exact ⟨_,h.inter g,fun x => (and_congr (e x) (f x)).trans forall_and.symm⟩

lemma Closed.all {ι : Sort*} {P : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p], X A → ι → Prop}
    (h : ∀ i, Closed p (fun x => P x i)) :
    Closed p (fun x => ∀ i, P x i) := by
  choose T t e using h
  refine ⟨_,isClosed_iInter t,fun x => ?_⟩
  simp only [e,Set.mem_iInter]
  exact forall_comm

variable [Fact p.Prime] [ZeroCast k p] [PerfectRing k p] {n b D : ℕ}
    {G : GD X} {s : GhostSystem p G n}
    (F : Action s D) {L : s.Lat} {σ : Sig b n}
    {A : CommAlgCat.{0} k} [PerfectRing A p]

lemma Row.closed_eq [PerfectLocal p X] (r s : Row p n X)
    (h : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A), Commens (r.atPt x) (s.atPt x)) :
    Closed p (fun x => r.atPt x = s.atPt x) := by
  simpa only [← le_antisymm_iff] using
    (r.closed_le s h).and (s.closed_le r (fun x => (h x).symm))

abbrev Scaffold (L : s.Lat) (σ : Sig b n) :=
  Stage (Row.ofLat (L.shrink 1)) (Finset.univ : Finset (Slot σ))

namespace Stage

variable (t : Scaffold L σ)

def M : Row p n t.Y := (Row.ofLat L).pull t.f
def foot : Row p n t.Y := (Row.ofLat (L.shrink 1)).pull t.f

def rail (j : Fin (2*b+1)) : Row p n t.Y where
  atPt y := (F.pair L (t.f.app y)).rail b j
  map _ _ := by rw [Pair.map_rail,F.pair_map,t.f.naturality]

def R (i) := t.C (i,0)

def U (i : σ.State) (j : Fin (2*b)) : Row p n t.Y where
  atPt y := (F.pair L (t.f.app y)).lift j ((t.R (σ.go i j)).atPt y)
  map _ _ := by rw [Pair.map_lift,F.pair_map,t.f.naturality,Row.map]

variable (y : t.Y A)

lemma R_step (i) : ((t.R i).atPt y).Down (σ.rank i) (t.foot.atPt y) :=
  t.link y (i,0) (Finset.mem_univ _)

lemma C_step (i) (j : Fin (2*b)) :
    ((t.C (i,j.castSucc)).atPt y).Down (σ.rank (σ.go i j)) ((t.C (i,j.succ)).atPt y) := by
  have h := t.link y (i,j.succ) (Finset.mem_univ _)
  simpa [Link,Edge,rank,arg,down] using h

lemma foot_near : Commens (t.foot.atPt y) (t.M.atPt y) :=
  Commens.shrink_self 1 _

lemma R_near (i) : Commens ((t.R i).atPt y) (t.M.atPt y) :=
  (t.R_step y i).within.commens.trans (t.foot_near y)

lemma C_near (i j) : Commens ((t.C (i,j)).atPt y) (t.M.atPt y) := by
  induction j using Fin.induction with
  | zero => exact t.R_near y i
  | succ j ih => exact (t.C_step y i j).within.commens.symm.trans ih

variable {F}

lemma N_near (h : F.Margin L b) : Commens (F.pair L (t.f.app y)).N (t.M.atPt y) := by
  obtain ⟨_,e⟩ := h.near
  exact (e (t.f.app y)).commens.symm

lemma rail_near (h : F.Margin L b) (j) :
    Commens ((t.rail F j).atPt y) (t.M.atPt y) :=
  (Commens.shrink_self _ _).trans (t.N_near y h)


lemma U_near (h : F.Margin L b) (i j) :
    Commens ((t.U F i j).atPt y) (t.M.atPt y) := by
  refine (Commens.shrink_self _ _).trans (Commens.trans ?_ (t.N_near y h))
  exact ((t.R_near y _).map (Lat.shrinkHom_map _)).map (Lat.shrinkHom_gauge _)

def Good (F : Action s D) (y : t.Y A) : Prop :=
  (t.R ⊤).atPt y = t.M.atPt y ∧
  (t.R ⊥).atPt y = t.foot.atPt y ∧
  (∀ i k, i ≤ k → (t.R i).atPt y ≤ (t.R k).atPt y) ∧
  (∀ i, (t.C (i,Fin.last _)).atPt y = (t.rail F (Fin.last _)).atPt y) ∧
  (∀ i j, (t.C (i,j)).atPt y ≤ (t.rail F j).atPt y) ∧
  (∀ i (j : Fin (2*b)), (t.C (i,j.castSucc)).atPt y ≤ (t.U F i j).atPt y)

lemma closed (h : F.Margin L b) : Closed p (t.Good F) := by
  have := t.per
  unfold Good
  refine Closed.and (Row.closed_eq _ _ (fun y => t.R_near y _)) ?_
  refine Closed.and (Row.closed_eq _ _ (fun y => (t.R_near y _).trans (t.foot_near y).symm)) ?_

  apply Closed.and
  · apply Closed.all; intro i; apply Closed.all; intro k
    apply Closed.all; intro _
    exact Row.closed_le _ _ (fun y => (t.R_near y _).trans (t.R_near y _).symm)
  apply Closed.and
  · apply Closed.all; intro i
    exact Row.closed_eq _ _ (fun y => (t.C_near y ..).trans (t.rail_near y h _).symm)
  apply Closed.and
  · apply Closed.all; intro i; apply Closed.all; intro j
    exact Row.closed_le _ _ (fun y => (t.C_near y ..).trans (t.rail_near y h _).symm)
  · apply Closed.all; intro i; apply Closed.all; intro j
    exact Row.closed_le _ _ (fun y => (t.C_near y ..).trans (t.U_near y h ..).symm)

def graph (hy : t.Good F y) : (F.pair L (t.f.app y)).Graph σ where
  R i := (t.R i).atPt y
  R_top := hy.1
  R_bot := hy.2.1
  R_mono := fun _ _ => hy.2.2.1 _ _
  R_step := t.R_step y
  C i j := (t.C (i,j)).atPt y
  C_zero _ := rfl
  C_last := hy.2.2.2.1
  C_le := hy.2.2.2.2.1
  C_step := t.C_step y
  enter := hy.2.2.2.2.2


lemma obtain_good (x : X A) (z : (F.pair L x).Graph σ) :
    ∃ y : t.Y A, t.f.app y = x ∧ t.Good F y ∧ ∀ i j, (t.C (i,j)).atPt y = z.C i j := by
  obtain ⟨y,rfl,hy⟩ := t.lift x (fun w => z.C w.1 w.2) (by
    rintro ⟨i,j⟩
    cases j using Fin.cases with
    | zero =>
        change Lat.Down (σ.rank i) (z.C i 0) _
        rw [z.C_zero]
        exact z.R_step i
    | succ j =>
        simpa [Link,rank,arg,Edge,down] using z.C_step i j)
  have e (i j) : (t.C (i,j)).atPt y = z.C i j := hy (i,j) (Finset.mem_univ _)
  have er (i) : (t.R i).atPt y = z.R i := (e ..).trans (z.C_zero _)
  refine ⟨y,rfl,?_,e⟩
  simp only [Good,e,er]
  refine ⟨z.R_top,z.R_bot,fun _ _ h => z.R_mono h,z.C_last,z.C_le,?_⟩
  intro i j
  change _ ≤ (F.pair L _).lift j ((t.R _).atPt y)
  rw [er]
  exact z.enter ..

lemma build (h : F.Margin L b) (t : Scaffold L σ) : Nonempty (F.Model L σ) := by
  have := t.per
  obtain ⟨T,ht,e⟩ := t.closed h
  let S := t.Y.red T
  have hc : ClosedImm S.ι := PerfectLocal.red_closedImm p ht
  have eq {A : CommAlgCat.{0} k} [PerfectRing A p] (y : t.Y A) :
      S.mem y ↔ t.Good F y :=

    have := isReduced_of_pfrob_bij p A
    (mem_red_iff _).trans (e y).symm
  exact ⟨{
    Y := S.space
    f := S.ι ≫ t.f
    rep := hc.representable.comp t.rep
    uc := hc.universallyClosed.comp t.uc
    per := PerfectLocal.red p ht
    graph y := t.graph y.val ((eq _).mp y.property)
    map φ y i j := (t.C (i,j)).map φ y.val
    uniq h g := Subtype.ext (t.uniq h (by rintro ⟨i,j⟩ _; exact g i j))
    lift x z := by
      obtain ⟨y,rfl,hy,e⟩ := t.obtain_good x z
      exact ⟨⟨y,(eq _).mpr hy⟩,rfl,e⟩
  }⟩

end Stage

public theorem modelAPI [Grass.API] : ModelAPI p k := by
  intro n b D X G _ s F L h σ
  exact Stage.build h (stage _ σ).some

end OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Action.Tower
