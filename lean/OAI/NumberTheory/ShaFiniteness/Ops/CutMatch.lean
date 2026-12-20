module

public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsTopology

/-!
# Extending a convergence relation on cuts to flags

We give a criterion for passing to limits built from reconstruction
of lattices of cuts. Suppose we can match certain sequences of cuts to
individual cuts in the limit object, compatibly with finite lattice
operations and length.

On flags we then have a convergence relation, compatible with trace,
distance, and the operations used for `Ops.Term`. To construct the
relation we first match flags that are simple on a fixed score grid
and have matched cuts at all thresholds. Then approximate.
This avoids any general exchange of ultralimit and integral (including
nongeneric limits supported at discontinuities), or assumption that
*all* bounded sequences represent flags on the new lattice.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR Filter Topology Set

namespace Levels

variable (g g' : Levels)

lemma exists_common_refinement :
    ∃ h : Levels, range g ⊆ range h ∧ range g' ⊆ range h := by
  obtain ⟨h, hh⟩ := exists_range ((finite_range g).union (finite_range g'))
    ((range_nonempty g).inl)
  exact ⟨h, hh ▸ subset_union_left, hh ▸ subset_union_right⟩

def translated (a : ℝ) : Levels where
  n := g.n
  val i := g i + a
  strictMono _ _ h := add_lt_add_left (g.strictMono h) a

def dilated {a : ℝ} (ha : 0 < a) : Levels where
  n := g.n
  val i := g i * a
  strictMono _ _ h := mul_lt_mul_of_pos_right (g.strictMono h) ha

variable {g} {X : Type*} [Flags X] {x : X}

lemma supports_zero (hg : 0 ∈ range g) : g.Supports (0 : X) := by
  intro s t h
  obtain ⟨i, hi⟩ := hg
  simp only [cut_zero, ← hi, h]

lemma Supports.translated (hx : g.Supports x) (a : ℝ) :
    (g.translated a).Supports (shift x a) := by
  intro _ _ h
  rw [cut_shift, cut_shift]
  apply hx
  intro i
  rw [sub_le_iff_le_add, sub_le_iff_le_add]
  exact h i

lemma Supports.dilated (hx : g.Supports x) {a : ℝ} (ha : 0 < a) :
    (g.dilated ha).Supports (dil a x) := by
  intro _ _ h
  rw [cut_dil ha, cut_dil ha]
  apply hx
  intro i
  rw [div_le_iff₀ ha, div_le_iff₀ ha]
  exact h i

end Levels

variable {ι : Type*}

/-- Matching cuts to the limit lattice for a family of flag spaces. -/
structure CutMatch (l : Filter ι) (X : ι → Type*) (Y : Type*)
    [∀ i, Flags (X i)] [Flags Y] where
  Rel : ((i : ι) → Obj (X i)) → Obj Y → Prop
  bot : Rel (fun _ => ⊥) ⊥
  top : Rel (fun _ => ⊤) ⊤
  sup {A a B b} : Rel A a → Rel B b → Rel (fun i => A i ⊔ B i) (a ⊔ b)
  inf {A a B b} : Rel A a → Rel B b → Rel (fun i => A i ⊓ B i) (a ⊓ b)
  trace {A a} : Rel A a → Tendsto (fun i => len (A i)) l (𝓝 (len a))

namespace CutMatch

variable {l : Filter ι} {X : ι → Type*} {Y : Type*}
  [∀ i, Flags (X i)] [Flags Y]
  (M : CutMatch l X Y)

include M in
lemma tendsto_rate : Tendsto (fun i => rate (X i)) l (𝓝 (rate Y)) := by
  simp_rw [← total_obj]
  exact M.trace M.top

structure Step (x : ∀ i, X i) (a : Y) : Prop where
  match_cut (t : ℝ) : M.Rel (fun i => cut (x i) t) (cut a t)
  grid : ∃ g : Levels, (∀ i, g.Supports (x i)) ∧ g.Supports a

/-- Extension by uniform approximation. -/
def Lim (x : ∀ i, X i) (a : Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ y b, M.Step y b ∧ (∀ i, dist (y i) (x i) < ε) ∧ dist b a < ε

lemma step_zero : M.Step (fun _ => 0) 0 where
  match_cut t := by
    rcases le_or_gt t 0 with h|h
    · simp only [cut_zero, ite_eq_left h]
      exact M.top
    · simp only [cut_zero, ite_eq_right h.not_ge]
      exact M.bot
  grid := by
    obtain ⟨g, hg⟩ := Levels.exists_range (finite_singleton (0 : ℝ)) (singleton_nonempty _)
    have hz : 0 ∈ range g := hg ▸ mem_singleton _
    exact ⟨g, fun _ => Levels.supports_zero hz, Levels.supports_zero hz⟩

lemma step_round {x : ∀ i, X i} {a : Y} (g : Levels)
    (h : ∀ j : Fin g.n, M.Rel (fun i => cut (x i) (g j.succ)) (cut a (g j.succ))) :
    M.Step (fun i => g.round (x i)) (g.round a) where
  match_cut t := by
    cases t using g.cases with
    | lo ht => simp only [(g.supports_round _).lo ht]; exact M.top
    | hi ht => simp only [(g.supports_round _).hi ht]; exact M.bot
    | gap i l r =>
      simp only [(g.supports_round _).gap i l r, g.cut_round]
      exact h i
  grid := ⟨g, fun i => g.supports_round _, g.supports_round _⟩

variable {M} {x y : ∀ i, X i} {a b : Y}

namespace Step

lemma shift (h : M.Step x a) (t : ℝ) :
    M.Step (fun i => shift (x i) t) (shift a t) where
  match_cut t := by simp only [cut_shift]; exact h.match_cut _
  grid := let ⟨_, hx, ha⟩ := h.grid; ⟨_, fun i => (hx i).translated t, ha.translated t⟩

lemma dil (h : M.Step x a) {t : ℝ} (ht : 0 < t) :
    M.Step (fun i => dil t (x i)) (dil t a) where
  match_cut _ := by simp only [cut_dil ht]; exact h.match_cut _
  grid := let ⟨_, hx, ha⟩ := h.grid; ⟨_, fun i => (hx i).dilated ht, ha.dilated ht⟩

lemma sup (h : M.Step x a) (k : M.Step y b) :
    M.Step (fun i => x i ⊔ y i) (a ⊔ b) where
  match_cut _ := by simp only [cut_sup]; exact M.sup (h.match_cut _) (k.match_cut _)
  grid := by
    obtain ⟨gx, hx, ha⟩ := h.grid
    obtain ⟨gy, hy, hb⟩ := k.grid
    obtain ⟨_, u, v⟩ := gx.exists_common_refinement gy
    exact ⟨_, fun i => ((hx i).mono u).sup ((hy i).mono v), (ha.mono u).sup (hb.mono v)⟩

lemma inf (h : M.Step x a) (k : M.Step y b) :
    M.Step (fun i => x i ⊓ y i) (a ⊓ b) where
  match_cut _ := by simp only [cut_inf]; exact M.inf (h.match_cut _) (k.match_cut _)
  grid := by
    obtain ⟨gx, hx, ha⟩ := h.grid
    obtain ⟨gy, hy, hb⟩ := k.grid
    obtain ⟨_, u, v⟩ := gx.exists_common_refinement gy
    exact ⟨_, fun i => ((hx i).mono u).inf ((hy i).mono v), (ha.mono u).inf (hb.mono v)⟩

lemma trace (h : M.Step x a) : Tendsto (fun i => len (x i)) l (𝓝 (len a)) := by
  obtain ⟨g, hx, ha⟩ := h.grid
  simp only [ha.len_eq, (hx _).len_eq]
  exact (M.tendsto_rate.const_mul _).add <| tendsto_finsetSum _ fun _ _ =>
    (M.trace (h.match_cut _)).const_mul _

lemma tendsto_pair_ind (h : M.Step x a) {B b} (k : M.Rel B b) :
    Tendsto (fun i => pair (x i) (ind (B i))) l (𝓝 (pair a (ind b))) := by
  obtain ⟨g, hx, ha⟩ := h.grid
  simp only [ha.pair_ind_eq, (hx _).pair_ind_eq]
  exact ((M.trace k).const_mul _).add <| tendsto_finsetSum _ fun _ _ =>
    (M.trace (M.inf (h.match_cut _) k)).const_mul _

lemma tendsto_pair (h : M.Step x a) (k : M.Step y b) :
    Tendsto (fun i => pair (x i) (y i)) l (𝓝 (pair a b)) := by
  obtain ⟨g, hx, ha⟩ := h.grid
  simp only [ha.pair_eq, (hx _).pair_eq, OAI.NumberTheory.HeckeWeil.AR.pair_comm (ind _)]
  exact (k.trace.const_mul _).add <| tendsto_finsetSum _ fun _ _ =>
    (k.tendsto_pair_ind (h.match_cut _)).const_mul _

lemma tendsto_dist (h : M.Step x a) (k : M.Step y b) :
    Tendsto (fun i => dist (x i) (y i)) l (𝓝 (dist a b)) := by
  have t := (((h.tendsto_pair h).add (k.tendsto_pair k)).sub
    ((h.tendsto_pair k).const_mul 2)).sqrt
  simpa only [pair_self, ← dist_sq_eq, Real.sqrt_sq dist_nonneg] using t

lemma lim (h : M.Step x a) : M.Lim x a :=
  fun _ he => ⟨_,_,h, fun _ => (dist_self _).trans_lt he, (dist_self _).trans_lt he⟩

end Step

lemma lim_zero (M : CutMatch l X Y) : M.Lim (fun _ => 0) 0 := M.step_zero.lim

lemma lim_of_approx (M : CutMatch l X Y) (h : ∀ ε : ℝ, 0 < ε →
    ∃ y b, M.Lim y b ∧ (∀ i, dist (y i) (x i) < ε) ∧ dist b a < ε) :
    M.Lim x a := by
  intro ε hε
  obtain ⟨y,b,r,dy,db⟩ := h _ (half_pos hε)
  obtain ⟨z,c,k,dz,dc⟩ := r _ (half_pos hε)
  refine ⟨_,_,k,fun i => ?_,?_⟩
  · exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add (dz i) (dy i)).trans_eq (add_halves ε))
  · exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add dc db).trans_eq (add_halves ε))

namespace Lim

lemma shift (h : M.Lim x a) (t) : M.Lim (fun i => shift (x i) t) (shift a t) := by
  intro ε he
  obtain ⟨_, _, k, u, v⟩ := h ε he
  exact ⟨_,_,k.shift t,fun i => (dist_shift ..).trans_lt (u i), (dist_shift ..).trans_lt v⟩

lemma dil (h : M.Lim x a) (t) : M.Lim (fun i => dil t (x i)) (dil t a) := by
  rcases le_or_gt t 0 with ht|ht
  · simp only [dil_nonpos ht]
    exact M.lim_zero
  intro ε he
  obtain ⟨_, _, k, u, v⟩ := h _ (div_pos he ht)
  exact ⟨_,_,k.dil ht,
    fun i => (dist_dil ht.le ..).trans_lt ((lt_div_iff₀' ht).mp (u i)),
    (dist_dil ht.le ..).trans_lt ((lt_div_iff₀' ht).mp v)⟩

lemma sup (h : M.Lim x a) (k : M.Lim y b) :
    M.Lim (fun i => x i ⊔ y i) (a ⊔ b) := by
  intro ε he
  obtain ⟨_,_,u,p,q⟩ := h _ (half_pos he)
  obtain ⟨_,_,v,r,s⟩ := k _ (half_pos he)
  exact ⟨_,_,u.sup v,
    fun i => (dist_sup_le ..).trans_lt ((add_lt_add (p i) (r i)).trans_eq (add_halves ε)),
    (dist_sup_le ..).trans_lt ((add_lt_add q s).trans_eq (add_halves ε))⟩

lemma inf (h : M.Lim x a) (k : M.Lim y b) :
    M.Lim (fun i => x i ⊓ y i) (a ⊓ b) := by
  intro ε he
  obtain ⟨_,_,u,p,q⟩ := h _ (half_pos he)
  obtain ⟨_,_,v,r,s⟩ := k _ (half_pos he)
  exact ⟨_,_,u.inf v,
    fun i => (dist_inf_le ..).trans_lt ((add_lt_add (p i) (r i)).trans_eq (add_halves ε)),
    (dist_inf_le ..).trans_lt ((add_lt_add q s).trans_eq (add_halves ε))⟩

lemma tendsto_dist (h : M.Lim x a) (k : M.Lim y b) :
    Tendsto (fun i => dist (x i) (y i)) l (𝓝 (dist a b)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have e : 0 < ε / 5 := by positivity
  obtain ⟨x',a',u,p,q⟩ := h _ e
  obtain ⟨y',b',v,r,s⟩ := k _ e
  filter_upwards [Metric.tendsto_nhds.mp (u.tendsto_dist v) _ e] with i hi
  apply (dist_triangle4 _ _ _ _).trans_lt
  exact (add_lt_add (add_lt_add
    ((dist_comm ..).trans_lt ((dist_dist_dist_le ..).trans_lt (add_lt_add (p i) (r i)))) hi)
    ((dist_dist_dist_le ..).trans_lt (add_lt_add q s))).trans_eq (by ring)

lemma tendsto_size (h : M.Lim x a) :
    Tendsto (fun i => size (x i)) l (𝓝 (size a)) :=
  h.tendsto_dist M.lim_zero

lemma tendsto_pair (h : M.Lim x a) (k : M.Lim y b) :
    Tendsto (fun i => pair (x i) (y i)) l (𝓝 (pair a b)) := by
  simp_rw [pair_eq]
  exact (((h.tendsto_size.pow 2).add (k.tendsto_size.pow 2)).sub ((h.tendsto_dist k).pow 2)).div_const _

lemma trace (h : M.Lim x a) : Tendsto (fun i => len (x i)) l (𝓝 (len a)) := by
  have k : M.Lim (fun _ => anchor 1) (anchor 1) := M.lim_zero.shift 1
  simpa only [pair_anchor, one_mul] using h.tendsto_pair k

end Lim
end CutMatch
end OAI.NumberTheory.ShaFiniteness
