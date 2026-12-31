module

public import OAI.NumberTheory.Langlands.Price.Anchor
public import OAI.NumberTheory.Langlands.DG.SeqStall
public import OAI.NumberTheory.Langlands.DG.SeqChange

/-!
# Stalling diagrams of presentations

Given a sequence of scripts which produces a strong sequence of apices,
we construct a cocone up to denominator after taking apices. This is the
key step for direct completeness of the localization by the apex kernel.

* Take a cocone in the displayed category, hence vanishing rank errors.
* Choose slow k(j) so the composite errors at (k(j),j) still vanish.
  This is an anchor.
* Stall column j of the script sequence until the k(j)-th row, and then
  take the would-be constant-row apex script given by these columns'
  eventual values.
* By descending the anchor, show it really is a script. Other stalled
  rows count as scripts by eventual agreement with original rows.
* This gives the desired cocone: after taking apices it is a colimit
  by Fubini.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Filter Topology DG

variable {R D : DGCat.{0}} [Stable D] {P : Price D.triCat}

open seq

lemma StrongSeq.of_tail {X Y : Diag seq D} {v : Y ⟶ X}
    (t : Tail v) (h : P.StrongSeq X) (dc : P.DirectComplete) :
    P.StrongSeq Y := by
  obtain ⟨_,f,c⟩ := h.exists_src dc
  suffices P.SRC (v ≫ f) from this.strong
  refine ⟨c.isConst,fun p => (c.error p).congr' ?_⟩
  filter_upwards [t] with i hi
  simp only [atV_comp]
  exact (P.rcost_iso_comp _ _ _).symm

lemma stall_anchor {X Y Z : Diag seq (seq ⤇ D)} {p : Y ⟶ X} {q : Y ⟶ Z}
    (dc : P.DirectComplete) (x : ∀ i, P.StrongSeq (X.ob i))
    {k : ℕ → ℕ} (t : Tendsto k atTop atTop) (s : Stall k p q) (a : P.Anchor k X) :
    (∀ i, P.StrongSeq (Y.ob i)) ∧ (∀ i, P.StrongSeq (Z.ob i)) := by
  have b := a.pre p (fun j => s.head _ _ le_rfl)
  exact ⟨fun i => StrongSeq.of_tail (s.eventually t i) (x i) dc,
    (b.post s.colim (fun j => s.tail _ _ le_rfl)).strong s.stop⟩

variable {j : Enh R D} {S : Diag seq R → Prop}

lemma pre_anchor {F G : Enh R (seq ⤇ D)} (u : F ⟶ G) (dc : P.DirectComplete)
    (r : ∀ x, P.SRC (atV u x)) (X : Diag seq R)
    (h : P.StrongSeq (((vertZero D).enh.comp G).comp X)) :
    ∃ k, Monotone k ∧ Tendsto k atTop atTop ∧ P.Anchor k (F.comp X) := by
  rw [DGCat.Obj.comp_assoc, DG.Strict.enh_comp] at h
  have g : P.StrongSeq ((here seq D).h.obj ((G.post seq).h.obj X)) := h
  have k := exists_anchor (w := PreOn X u) dc
    (fun i => (PreOn_atV P.SRC X u i).mpr (r _)) g
  exact k

lemma pres_anchor (dc : P.DirectComplete) (c : ScriptCone (P.Pres j) j)
    (X : Diag seq (Scripts (P.Pres j))) (h : P.StrongSeq (c.apex.comp X)) :
    ∃ k, Monotone k ∧ Tendsto k atTop atTop ∧
      P.Anchor k ((perform (P.Pres j) j).comp X) := by
  have r (x : (Scripts (P.Pres j)).Obj) : P.SRC (atV c.u x) := by
    have s : P.StrongSeq ((perform _ j).ob x) := x.2
    exact (s.src_iff dc).mpr (c.colim x)
  exact pre_anchor c.u dc r X h

def CanStall (S : Diag seq R → Prop) (k : ℕ → ℕ) (X : Diag seq (seq ⤇ R)) : Prop :=
  ∀ {Y Z} {p : Y ⟶ X} {q : Y ⟶ Z}, Stall k p q →
    (∀ i, S (Y.ob i)) ∧ (∀ i, S (Z.ob i))

lemma canStall_pres (dc : P.DirectComplete) (X : Diag seq (seq ⤇ R))
    (x : ∀ i, P.Pres j (X.ob i))
    {k : ℕ → ℕ} (t : Tendsto k atTop atTop)
    (a : P.Anchor k ((j.post seq).comp X)) :
    CanStall (P.Pres j) k X := by
  intro Y Z p q s
  have d : P.Anchor k ((((j.post seq).post seq).h.obj X)) := a
  have b := stall_anchor (X := (((j.post seq).post seq).h.obj X)) dc (fun i => x i) t (s.comp j) d
  exact b

lemma canStall_scripts (dc : P.DirectComplete) (c : ScriptCone (P.Pres j) j)
    (X : Diag seq (Scripts (P.Pres j))) (h : P.StrongSeq (c.apex.comp X)) :
    ∃ k : ℕ → ℕ, Monotone k ∧ Tendsto k atTop atTop ∧
      CanStall (P.Pres j) k (((inputs _).post seq).obj X) := by
  obtain ⟨k,m,t,a⟩ := pres_anchor dc c X h
  rw [perform,DGCat.Obj.comp_assoc,DG.Strict.enh_comp] at a
  exact ⟨k,m,t,canStall_pres dc _ (fun i => (X.ob i).2) t a⟩

lemma script_stall [Stable R] (X : Diag seq (Scripts S))
    {k : ℕ → ℕ} (m : Monotone k)
    (h : CanStall S k (((inputs S).post seq).obj X)) :
    ∃ Y Z, ∃ p : Y ⟶ X, ∃ q : Y ⟶ Z,
      Stall k (((inputs S).post seq).h.map p) (((inputs S).post seq).h.map q) := by
  have := (((seq ⤇ R).ι_qff S).post seq).full
  let I := ((inputs S).post seq).h
  have lift (W) (w : ∀ i, S ((W : Diag seq (seq ⤇ R)).ob i)) : ∃ A, I.obj A = W :=
    Diag.factor_full S W w
  obtain ⟨Y,Z,p,q,s⟩ := exists_stall (I.obj X) m
  change CanStall S k (I.obj X) at h
  obtain ⟨Y,rfl⟩ := lift _ (h s).1
  obtain ⟨Z,rfl⟩ := lift _ (h s).2
  obtain ⟨p,rfl⟩ := I.map_surjective p
  obtain ⟨q,rfl⟩ := I.map_surjective q
  exact ⟨_,_,p,q,s⟩

lemma script_diagonal [Stable R] (dc : P.DirectComplete) (c : ScriptCone (P.Pres j) j)
    (X : Diag seq (Scripts (P.Pres j))) (h : P.StrongSeq (c.apex.comp X)) :
    ∃ Y Z, ∃ p : Y ⟶ X, ∃ q : Y ⟶ Z,
      IsIso ((c.apex.post seq).h.map p) ∧ IsConst Z ∧ Send c.apex q := by
  obtain ⟨_,m,t,a⟩ := canStall_scripts dc c X h
  obtain ⟨_,_,p,q,s⟩ := script_stall X m a
  exact ⟨_,_,p,q,c.send_stall t s⟩

end OAI.NumberTheory.Langlands.Price
