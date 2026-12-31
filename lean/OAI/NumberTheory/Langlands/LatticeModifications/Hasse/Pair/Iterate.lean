module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair
public import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Field

/-! # Realizing the signature over perfect fields -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair

open AG Lat
variable {p : ℕ} [Fact p.Prime] {b n D : ℕ}

section
variable {A : Type} [CommRing A] [ZeroCast A p] [PerfectRing A p]
  {x : Pair p D n A} (j : Fin (2*b))

def lower (x : Pair p D n A) (j : Fin (2*b)) (R : Lat p n A) :=
  (gauge x.T⁻¹ (shrinkBy (-((j.val:ℤ) - b)) R)).map (pfrobPow A p D)

lemma lower_lift (R) : x.lower j (x.lift j R) = R := by
  rw [lower,lift,back,← shrinkBy_add,neg_add_cancel,shrinkBy_zero,
    ← gauge_mul,inv_mul_cancel,gauge_one,← Lat.map_comp,
    ← pfrobPow_add, add_neg_cancel,pfrobPow_zero,Lat.map_id]

lemma lift_lower (R) : x.lift j (x.lower j R) = R := by
  rw [lift,back,lower,← Lat.map_comp,← pfrobPow_add,neg_add_cancel,
    pfrobPow_zero,Lat.map_id,← gauge_mul,mul_inv_cancel,gauge_one,
    ← shrinkBy_add,add_neg_cancel,shrinkBy_zero]

lemma lift_le {R R'} : x.lift j R ≤ x.lift j R' ↔ R ≤ R' := by
  constructor
  · intro h
    rw [← lower_lift (x:=x) j R, ← lower_lift (x:=x) j R']
    exact Lat.map_mono _ ((shrinkHom_gauge _).mono (shrinkBy_mono _ h))
  exact fun h => shrinkBy_mono _ ((shrinkHom_gauge _).mono (Lat.map_mono _ h))

lemma shrink_rail :
    shrinkBy 1 (x.rail b j.castSucc) = x.rail b j.succ := by
  rw [rail,rail,← shrinkBy_add]
  congr 1
  simp; omega

lemma rail_le : x.rail b j.succ ≤ x.rail b j.castSucc :=
  by rw [← shrink_rail]; exact shrinkBy_one_le _

lemma Margin.le_rail_zero (h : x.Margin b) : x.M ≤ x.rail b 0 :=
  h.first.trans (shrinkBy_anti _ (by simp))

lemma Margin.rail_last_le (h : x.Margin b) :
    x.rail b (Fin.last _) ≤ shrinkBy 1 x.M :=
  (shrinkBy_anti _ (by simp; omega)).trans h.last

end

variable {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p]
  (x : Pair p D n K)

def meet (R : Lat p n K) (i : Fin (2*b+1)) := R ⊓ x.rail b i

def out (R : Lat p n K) (j : Fin (2*b)) : Lat p n K :=
  x.lower j (x.meet R j.castSucc ⊔ x.rail b j.succ)

section
variable (R R' : Lat p n K) (j : Fin (2*b))

lemma lift_out : x.lift j (x.out R j) = x.meet R j.castSucc ⊔ x.rail b j.succ :=
  lift_lower ..

lemma enter_out : x.meet R j.castSucc ≤ x.lift j (x.out R j) := by
  rw [lift_out]; exact le_sup_left

lemma le_out : shrinkBy 1 x.M ≤ x.out R j := by
  rw [← lift_le (x:=x) j,lift_floor,lift_out]
  exact le_sup_right

lemma out_le {S} (hb : shrinkBy 1 x.M ≤ S)
    (he : x.meet R j.castSucc ≤ x.lift j S) : x.out R j ≤ S := by
  rw [← lift_le (x:=x) j,lift_out,sup_le_iff,← lift_floor,lift_le]
  exact ⟨he,hb⟩

lemma out_le_M : x.out R j ≤ x.M :=
  x.out_le R j (shrinkBy_one_le _) inf_le_right

lemma out_mono (h : R ≤ R') : x.out R j ≤ x.out R' j :=
  x.out_le R j (x.le_out ..) ((inf_le_inf_right _ h).trans (x.enter_out ..))

lemma out_block (h : R ≤ x.M) (h' : shrinkBy 1 x.M ≤ R') {l}
    (hj : j < l) : x.out R j ≤ x.out R' l := by
  let d : ℤ := l.val - (j.val:ℤ)
  apply out_le _ _ _ (x.le_out ..)
  have halg : -d + ((l.val:ℤ)-b) = j.val - (b:ℤ) := by unfold d; omega
  have eq (S) : x.lift j S = shrinkBy (-d) (x.lift l S) := by
    rw [lift,lift,← shrinkBy_add,halg]
  rw [eq,← shrinkBy_le_iff]
  refine le_trans (le_inf ?_ ?_) (x.enter_out R' l)
  · exact le_trans (shrinkBy_mono _ (inf_le_left.trans h))
      ((shrinkBy_anti _ (show 1 ≤ d by unfold d; omega)).trans h')
  · change _ ≤ x.lift l x.M
    rw [shrinkBy_le_iff,← eq]
    exact inf_le_right

lemma meet_inf :
    x.meet R j.castSucc ⊓ x.rail b j.succ = x.meet R j.succ := by
  rw [meet,inf_assoc,inf_of_le_right (rail_le (x:=x) j)]; rfl

lemma mass_lift :
    (x.lift j R).mass - (x.lift j R').mass = R.mass - R'.mass := by
  simp only [lift,back,mass_shrink,mass_gauge,mass_map]; omega

lemma mass_meet :
    (x.meet R j.castSucc).mass - (x.meet R j.succ).mass =
      (x.out R j).mass - (shrinkBy 1 x.M).mass := by
  have := mass_modular (x.meet R j.castSucc) (x.rail b j.succ)
  rw [meet_inf,← lift_out,← lift_floor] at this
  rw [← x.mass_lift (x.out R j) (shrinkBy 1 x.M) j]
  omega

lemma meet_step :
    Down (colength (x.out R j) (shrinkBy 1 x.M))
      (x.meet R j.castSucc) (x.meet R j.succ) := by
  rw [down_iff,colength_eq (x.le_out ..),mass_meet,eq_self,and_true]
  rw [← meet_inf]
  refine ⟨inf_le_left,le_inf (shrinkBy_one_le _) ?_⟩
  rw [← shrink_rail]
  exact shrinkBy_mono _ inf_le_right

end

def node : Word b → Lat p n K
  | [] => x.M
  | j::w => x.out (node w) j

lemma le_node : ∀ w : Word b, shrinkBy 1 x.M ≤ x.node w
  | [] => by rw [node]; exact shrinkBy_one_le _
  | _::_ => by rw [node]; exact x.le_out ..

lemma node_le : ∀ w : Word b, x.node w ≤ x.M
  | [] => by rw [node]
  | _::_ => by rw [node]; exact x.out_le_M ..

lemma node_chain (w v : Word b) : x.node w ≤ x.node v ∨ x.node v ≤ x.node w := by
  induction w generalizing v with
  | nil => rw [node]; exact .inr (x.node_le v)
  | cons j w ih =>
    cases v with
    | nil => rw [node,node]; exact .inl (x.out_le_M ..)
    | cons l v =>
      rw [node,node]
      rcases lt_trichotomy j l with h | rfl | h
      · exact .inl (x.out_block _ _ _ (x.node_le _) (x.le_node _) h)
      · exact (ih v).imp (x.out_mono _ _ _) (x.out_mono _ _ _)
      · exact .inr (x.out_block _ _ _ (x.node_le _) (x.le_node _) h)

def dim (w : Word b) := colength (x.node w) (shrinkBy 1 x.M)

lemma node_step (w : Word b) : Down (x.dim w) (x.node w) (shrinkBy 1 x.M) :=
  down_of_le (x.le_node _) (shrinkBy_mono _ (x.node_le _))

lemma dim_le (w v : Word b) : x.dim w ≤ x.dim v ↔ x.node w ≤ x.node v := by
  have := (x.node_step w).mass
  have := (x.node_step v).mass
  constructor
  · intro h
    exact (x.node_chain w v).elim id fun h' => (eq_of_le_mass h' (by omega)).ge
  · intro h
    have := mass_mono h
    omega

namespace Margin
variable {x} (h : x.Margin b)

/-- Explicit realized signature. -/
def actual : Sig b n where
  dim := x.dim
  nil := by
    have := (x.node_step ([] : Word b)).mass
    rw [node,mass_shrink,one_mul] at this
    omega
  zero := by
    let j : Fin (2*b) := ⟨0, by have := h.pos; omega⟩
    have he : x.node [j] = shrinkBy 1 x.M := by
      refine le_antisymm ?_ (x.le_node _)
      rw [node,node]
      apply x.out_le _ _ le_rfl
      rw [lift_floor]
      exact inf_le_left.trans h.first
    have := (x.node_step [j]).mass
    rw [he] at this
    exact ⟨[j], by omega⟩
  bound w := (x.node_step w).rank_le
  mono hd j := by
    rw [dim_le,node,node]
    exact x.out_mono _ _ _ ((x.dim_le ..).mp hd)

def row (i : h.actual.State) := x.node (h.actual.run_surjective i).choose

lemma row_run (w) : h.row (h.actual.run w) = x.node w :=
  have e := congrArg h.actual.rank (h.actual.run_surjective (h.actual.run w)).choose_spec
  le_antisymm ((x.dim_le ..).mp e.le) ((x.dim_le ..).mp e.ge)

lemma row_top : h.row ⊤ = x.M := by rw [← h.actual.run_nil,row_run,node]

lemma row_mono : Monotone h.row := by
  intro i k e
  obtain ⟨_,rfl⟩ := h.actual.run_surjective i
  obtain ⟨_,rfl⟩ := h.actual.run_surjective k
  rw [row_run,row_run,← dim_le]
  exact e

lemma row_step (i) : Down (h.actual.rank i) (h.row i) (shrinkBy 1 x.M) := by
  obtain ⟨w,rfl⟩ := h.actual.run_surjective i
  rw [row_run]; exact x.node_step w

lemma row_bot : h.row ⊥ = shrinkBy 1 x.M := by
  obtain ⟨a,_,e⟩ := down_iff.mp (h.row_step ⊥)
  rw [Sig.rank_bot] at e
  exact (eq_of_le_mass a (by omega)).symm

lemma row_go (i j) : h.row (h.actual.go i j) = x.out (h.row i) j := by
  obtain ⟨w,rfl⟩ := h.actual.run_surjective i
  rw [← Sig.run_cons,row_run,row_run,node]

def actualGraph : x.Graph h.actual where
  R := h.row
  R_top := h.row_top
  R_bot := h.row_bot
  R_mono := h.row_mono
  R_step := h.row_step
  C i := x.meet (h.row i)
  C_zero i := inf_of_le_left ((h.row_mono le_top).trans (h.row_top.le.trans h.le_rail_zero))
  C_last i := inf_of_le_right ((h.rail_last_le.trans h.row_bot.ge).trans (h.row_mono bot_le))
  C_le _ _ := inf_le_right
  C_step i j := by
    rw [← (h.row_step _).colength,row_go]
    exact x.meet_step ..
  enter i j := by rw [row_go]; exact x.enter_out ..

lemma actualFull : h.actualGraph.Full := by
  intro i j
  change (x.lift j (h.row _)).sub = _
  rw [row_go,lift_out,Lat.sub_sup]
  rfl

lemma actualHasSig : x.HasSig h.actual := ⟨h.actualGraph,h.actualFull⟩

end Margin
end OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair
