module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Mill.Gold
public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Carbon
import OAI.NumberTheory.Langlands.Cube.Sign
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Pricing a singleton-overlap problem

Its row set is bigger than the second layer (two orientations),
but we may use a subset. The cubical differential factors through
the overlap problem by projecting rows and changing signs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fire

open Cube Finset
open Dust (Mill)
open scoped Ac

variable {n : ℕ}

namespace Base

def supp (s : Vtx n) := univ.filter fun i => s i = true

lemma card (s : Vtx n) : (supp s).card = level s := by
  rw [level, ← sum_filter]; simp [supp]

lemma inj : Function.Injective (supp (n := n)) := by
  intro s t h
  funext i
  exact Bool.eq_iff_iff.mpr (by simpa [supp] using show i ∈ supp s ↔ i ∈ supp t from h ▸ Iff.rfl)

lemma step {s t : Vtx n} {j} (h : Step s t j) :
    supp t = insert j (supp s) := by
  ext i; by_cases e : i = j
  · simp [supp,e,h.tgt]
  · simp [supp,h.same i e,e]

private def point (i : Fin n) : Vtx n := fun j => decide (i=j)

private lemma root (i : Fin n) : Step ⊥ (point i) i :=
  ⟨rfl,by simp [point],fun j e => by change false = _; simp [point,e.symm]⟩

private lemma empty : supp (⊥ : Vtx n) = ∅ := by
  simp [supp]

private lemma pt (i : Fin n) : supp (point i) = {i} := by
  rw [step (root i),empty]; rfl

private abbrev seed (i : Fin n) : Layer n 1 :=
  ⟨point i,by simp [← card,pt]⟩

private lemma seed_bij : Function.Bijective (seed (n := n)) := by
  constructor
  · intro i j e
    have h : point i = point j := congrArg Subtype.val e
    simpa [pt] using congrArg supp h
  · rintro ⟨s,hs⟩
    obtain ⟨i,e⟩ := card_eq_one.mp ((card s).trans hs)
    exact ⟨i, Subtype.ext (inj ((pt i).trans e.symm))⟩

variable {t : Layer n 2} {i j : Fin n}

private lemma wing (h : supp t.val = {i,j}) (ne : i ≠ j) :
    Step (point i) t.val j := by
  have m k : t.val k = true ↔ k=i ∨ k=j := by
    simpa [supp] using show k ∈ supp t.val ↔ _ from
      (show k ∈ supp t.val ↔ k ∈ ({i,j} : Finset _) by rw [h])
  exact ⟨by simp [point,ne], (m _).mpr (.inr rfl), fun k nk =>
    Bool.eq_iff_iff.mpr (by simp [point,m,nk,eq_comm (a:=i)])⟩

private structure Wings (t : Layer n 2) (i j : Fin n) : Prop where
  ne : i ≠ j
  pair : supp t.val = {i,j}
  a : Step (point i) t.val j
  b : Step (point j) t.val i

private lemma birds (t : Layer n 2) : ∃ i j, Wings t i j := by
  obtain ⟨i,j,ne,h⟩ := card_eq_two.mp ((card _).trans t.prop)
  exact ⟨_,_,ne,h,wing h ne,wing (h.trans (pair_comm ..)) ne.symm⟩

private lemma Wings.path (h : Wings t i j) {s : Vtx n} (e : Edge s t.val) :
    s = point i ∨ s = point j := by
  have one : level s = 1 := by have := e.level; rw [t.prop] at this; omega
  obtain ⟨k,eq⟩ := seed_bij.2 ⟨s,one⟩
  have sv : s = point k := congrArg Subtype.val eq.symm
  have mem : k ∈ supp t.val :=
    mem_filter.mpr ⟨mem_univ _, top_unique (by simpa [sv,point] using e.le k)⟩
  rw [h.pair, mem_insert, mem_singleton] at mem
  rcases mem with rfl|rfl
  · left; exact sv
  · right; exact sv

private lemma Wings.cancel (h : Wings t i j) :
    sign ⊥ (point i) * sign (point i) t.val =
      -(sign ⊥ (point j) * sign (point j) t.val) := by
  have ne : point i ≠ point j :=
    fun eq => seed_bij.1.ne h.ne (Subtype.ext eq)
  apply eq_neg_of_add_eq_zero_left
  rw [← sign_sign (s := ⊥) (t := t.val)]
  rw [← sum_subset (s₁ := {point i,point j}) (subset_univ _) (by
    intro u _ nm
    rw [sign_zero (s := u),mul_zero]
    intro ed
    exact nm (by simpa using h.path ed))]
  simp [ne]

private lemma zleft {N : Ac} {X Y Z : N} (f : Mor X Y) (g : Mor Y Z) (r : ℤ) :
    (r • f) ≫ₐ g = r • (f ≫ₐ g) := map_zsmul (Mor.postHom g) ..

private lemma zright {N : Ac} {X Y Z : N} (f : Mor X Y) (g : Mor Y Z) (r : ℤ) :
    f ≫ₐ (r • g) = r • (f ≫ₐ g) := map_zsmul (Mor.preHom f) ..

private lemma row {N : Ac} (X : Vtx n → N)
    (f : ∀ s t, Edge s t → Mor (X s) (X t)) (h : Wings t i j) :
    diff X f 1 ≫ₐ bipro.proj _ t =
      sign (point i) t.val •
        (bipro.proj _ (seed i) ≫ₐ f (seed i) t h.a.edge) +
      sign (point j) t.val •
        (bipro.proj _ (seed j) ≫ₐ f (seed j) t h.b.edge) := by
  have ne := seed_bij.1.ne h.ne
  apply bipro.ext_out
  intro s
  rw [← bipro.entry,entry_diff,Mor.seq_add,zright,zright]
  by_cases l : s = seed i
  · subst s
    rw [inc_edge h.a.edge,bipro.incl_proj_seq,
      bipro.incl_proj_ne_seq _ ne,smul_zero,add_zero]
  by_cases r : s = seed j
  · subst s
    rw [inc_edge h.b.edge,bipro.incl_proj_ne_seq _ ne.symm,bipro.incl_proj_seq,
      smul_zero,zero_add]
  rw [inc_zero,bipro.incl_proj_ne_seq _ l,bipro.incl_proj_ne_seq _ r,
    smul_zero,smul_zero,add_zero]
  exact fun ed => (h.path ed).elim (fun e => l (Subtype.ext e)) (fun e => r (Subtype.ext e))

variable (A : Badges) (Y : Fin n → Badges)

def node (s : Vtx n) : Badges := A ∪ (supp s).biUnion Y

lemma node_bot : node A Y ⊥ = A := by simp [node,empty]

private lemma node_seed (k : Fin n) : node A Y (point k) = A ∪ Y k := by simp [node,pt]

variable {N : Ac.{0}} [Tensor N] (m : Mill N Badge) (H : Finset Badges)

private abbrev bed (s : Vtx n) := m.term (node A Y s) H

private abbrev arc (s t : Vtx n) (e : Edge s t) : Mor (bed A Y m H s) (bed A Y m H t) :=
  bolt m.b (node A Y) (m.solos H Y (fun _ => false)) _ _ e

private def trans {B C : Badges} (e : B = C) : Mor (m.term B H) (m.term C H) :=
  e ▸ aid _

private lemma hop {B B' C C' : Badges} (e : B = B') (f : C' = C) (P) :
    trans m H e ≫ₐ m.emit B' C' H P false ≫ₐ trans m H f = m.emit B C H P false := by
  subst B'; subst C'
  exact (Mor.aid_seq _).trans (Mor.seq_aid _)

private def preload :
    Mor (bipro fun s : Layer n 1 => bed A Y m H s) (m.square A H Y).col :=
  bipro.lift fun k => sign ⊥ (point k) •
    (bipro.proj _ (seed k) ≫ₐ trans m H (node_seed A Y k))

private lemma leg {k l} {D} (e : D = node A Y t.val)
    (st : Step (point k) t.val l) :
    preload A Y m H ≫ₐ bipro.proj _ k ≫ₐ m.emit (A ∪ Y k) D H (Y l) false ≫ₐ
      trans m H e =
    sign ⊥ (point k) • (bipro.proj _ (seed k) ≫ₐ arc A Y m H _ _ st.edge) := by
  have chosen : st.edge.step.choose = l := by
    by_contra ne
    exact st.edge.step.choose_spec.ne (st.same _ ne)
  unfold preload
  erw [bipro.lift_proj_seq,zleft,Mor.seq_assoc]
  congr 1
  apply congrArg (Mor.seq _)
  refine (hop m H _ _ _).trans ?_
  unfold arc bolt
  rw [chosen]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
private lemma send (t : Layer n 2) : ∃ k,
    diff _ (arc A Y m H) 1 ≫ₐ bipro.proj _ t =
      preload A Y m H ≫ₐ (m.square A H Y).d ≫ₐ k := by
  obtain ⟨i,j,h⟩ := birds t
  let a : Dust.Edge (Fin n) := ⟨i,j,h.ne⟩
  let D := A ∪ Y i ∪ Y j
  have e : D = node A Y t.val := by simp [node,h.pair,D,union_assoc]
  refine ⟨(sign ⊥ (point i) * sign (point i) t.val) •
    (bipro.proj _ a ≫ₐ trans m H e),?_⟩
  rw [row _ _ h,zright,zright,← Mor.seq_assoc (m.square A H Y).d,
    Dust.Problem.d_proj,Mor.sub_seq,Mor.seq_assoc,Mor.seq_assoc,Mor.seq_sub]
  change _ = _ •
    ((preload A Y m H ≫ₐ bipro.proj _ i ≫ₐ m.emit (A ∪ Y i) D H (Y j) false ≫ₐ trans m H e) -
     (preload A Y m H ≫ₐ bipro.proj _ j ≫ₐ m.emit (A ∪ Y j) D H (Y i) false ≫ₐ trans m H e))
  have twice (k) : sign ⊥ (point k) * sign (point k) t.val * sign ⊥ (point k) =
      sign (point k) t.val := by rw [mul_right_comm,(root k).edge.sign_sq,one_mul]
  rw [leg _ _ _ _ _ h.a,leg _ _ _ _ _ h.b,smul_sub,smul_smul,twice,
    h.cancel,neg_smul,smul_smul,twice,sub_neg_eq_add]

private lemma factors : ∃ k, diff _ (arc A Y m H) 1 =
    preload A Y m H ≫ₐ (m.square A H Y).d ≫ₐ k := by
  choose k hk using send A Y m H
  exact ⟨bipro.lift k,bipro.ext_in fun i => by
    rw [Mor.seq_assoc,Mor.seq_assoc,bipro.lift_proj,hk]⟩

variable {C : Ac.{0}} [Abel C] [Measured C] (G : Palet N C)
open Palet

private lemma cap {X Y : N} (f : Mor X Y) :
    G.counter.cost f ≤ G.rank X := by
  rw [cost_counter,cost_rank']
  apply (div_le_iff₀ G.pos).mpr
  rw [mul_comm,← G.len_ev]
  exact (len C).rk_le_src _

private lemma low :
    G.counter.cost (diff _ (arc A Y m H) 0) ≤ G.rank (m.term A H) := by
  refine (cap G _).trans ?_
  rw [rank_bipro]
  let s : Layer n 0 := ⟨⊥, by rw [← card,empty]; rfl⟩
  rw [sum_eq_single s]
  · simp [bed,s,node_bot]
  · intro t _ ne
    exact (ne (Subtype.ext (inj ((card_eq_zero.mp ((card _).trans t.prop)).trans
      empty.symm)))).elim
  · simp

private lemma col :
    G.rank (m.square A H Y).col =
      G.rank (bipro fun s : Layer n 1 => bed A Y m H s) := by
  unfold Dust.Problem.col
  rw [rank_bipro,rank_bipro]
  exact Fintype.sum_equiv (Equiv.ofBijective seed seed_bij) _ _ fun i =>
    show G.rank (m.term (A ∪ Y i) H) =
      G.rank (m.term (node A Y (point i)) H) by rw [node_seed]

lemma square (hc : G.rank (m.car H) = 1) :
    (m.square A H Y).null G.counter ≤ G.rank (m.b.v A) +
      presses G.counter m.b (node A Y) (m.solos H Y (fun _ => false)) 1 := by
  have back : G.counter.cost (diff _ (arc A Y m H) 0) ≤ G.rank (m.b.v A) :=
    (low ..).trans_eq ((G.isRank.tensor ..).trans (by rw [hc,mul_one]))
  have front : G.counter.cost (diff _ (arc A Y m H) 1) ≤
      G.counter.cost (m.square A H Y).d := by
    obtain ⟨_,d⟩ := factors A Y m H
    simp only [d,cost_rank',G.ev.map_seq]
    exact div_le_div_of_nonneg_right (((len C).rk_seq_le_right ..).trans
      ((len C).rk_seq_le_left ..)) G.pos.le
  rw [presses,balance,incoming,← add_sub_assoc]
  refine sub_le_sub ((col A Y m H G).trans_le ?_) front
  rw [← add_sub_assoc,add_comm (G.rank (m.b.v A))]
  exact le_sub_iff_add_le.mpr (add_le_add le_rfl back)

end Base
end OAI.NumberTheory.Langlands.LatticeModifications.Fire
