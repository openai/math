module

public import OAI.NumberTheory.RankCircuits.Virtual.Yard

/-!
# Compactness and suprema of realizable word profiles
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

universe u

namespace Bundle

variable {I : Type 1} (M : I → Model.{u} S L) (l : Filter I)

lemma norm_scalar (N : Model S L) (r : L) : ‖algebraMap L N.A r‖ ≤ ‖r‖ := by
  simpa [Algebra.smul_def] using (norm_smul_le r (1 : N.A)).trans
    (mul_le_of_le_one_right (norm_nonneg _) N.unit)

/-- Limsup seminorm. -/
def yard : Yard L (∀ i, (M i).A) where
  High z a := ∀ᶠ i in l, ‖z i‖ ≤ exp (-a)
  scalar r _ h := Eventually.of_forall fun _ => (norm_scalar _ r).trans h
  weaken h g := h.mono fun _ hi => hi.trans (Real.exp_le_exp.mpr (neg_le_neg g))
  sub {z w} _ h g := by
    filter_upwards [h,g] with i hi gi
    rw [Pi.sub_apply,sub_eq_add_neg]
    exact (IsUltrametricDist.isNonarchimedean_norm ..).trans (max_le hi (by simpa using gi))
  mul h g := by
    filter_upwards [h,g] with i hi gi
    rw [Pi.mul_apply,neg_add,Real.exp_add]
    exact (norm_mul_le ..).trans (by gcongr)
  root n hn _ h := by
    filter_upwards [h] with i hi
    rw [Pi.pow_apply,(M i).power _ n hn,← mul_neg,Real.exp_nat_mul] at hi
    exact le_of_pow_le_pow_left₀ hn.ne' (by positivity) hi

abbrev A := (yard M l).Part

variable {M l}

/-- Projection from bounded part to component. -/
def component (i : I) : A M l →ₐ[L] (M i).A :=
  (Pi.evalAlgHom _ _ i).comp (yard M l).out

lemma component_ext {x y : A M l} (h : ∀ i, component i x = component i y) : x = y :=
  (yard M l).inj_out (funext h)

variable (M l)

def cut (F : Frame S) (U : Set F.M) : A M l →ₗ[L] A M l :=
  if h : IsCell U then
    { toFun := fun x => ⟨fun i => (M i).act.e F U (component i x), by
        obtain ⟨a,ha⟩ := (yard M l).bound x
        exact ⟨a,Eventually.mono ha fun i hi => ((M i).contraction F h _).trans hi⟩⟩
      map_add' := by
        intro x y
        apply component_ext; intro i; erw [map_add]
        change (M i).act.e F U (component i (x+y)) = _
        rw [map_add,map_add]; rfl
      map_smul' := by
        intro r x
        apply component_ext; intro i; rw [map_smul]
        change (M i).act.e F U (component i (r • x)) = _
        rw [map_smul,map_smul]; rfl }
  else 0

lemma component_cut {F : Frame S} {U : Set F.M} (h : IsCell U) (x) (i) :
    component i (cut M l F U x) = (M i).act.e F U (component i x) := by
  rw [cut,dite_eq_left h]; rfl

variable {M l} in
lemma fixed {F : Frame S} {U : Set F.M} (h : IsCell U)
    {x} (hx : cut M l F U x = x) (i) : (M i).act.e F U (component i x) = component i x := by
  rw [← component_cut M l h, hx]

def action : Action S L (A M l) where
  e := cut M l
  univ _ _ := component_ext fun i => by rw [component_cut M l .univ,(M i).act.univ]
  empty _ _ := component_ext fun i => by rw [component_cut M l .empty,(M i).act.empty,map_zero]
  cut F _ _ _ h _ := component_ext fun i => by
    rw [map_add,component_cut M l h.left,component_cut M l h.flip.left,
      component_cut M l h.cell,(M i).act.cut F h]
  inter F _ _ h g _ := component_ext fun i => by
    rw [component_cut M l h,component_cut M l g,component_cut M l (h.inter g),(M i).act.inter F h g]
  one F _ h g := component_ext fun i => by rw [component_cut M l h,map_one,(M i).act.one F h g]
  one_zero F _ h g := component_ext fun i => by
    rw [component_cut M l h,map_one,map_zero,(M i).act.one_zero F h g]
  mul F _ _ _ h g j k _ _ hx hy := component_ext fun i => by
    rw [component_cut M l j,map_mul,(M i).act.mul F h g j k (fixed h hx i) (fixed g hy i)]
  cross h _ hx := component_ext fun i => by
    rw [component_cut M l h.symm.cell,(M i).act.cross h (fixed h.cell hx i)]

variable {M l}

lemma norm_upper {x : A M l} {a}
    (h : ∀ᶠ i in l, ‖component i x‖ ≤ exp (-a)) : ‖x‖ ≤ exp (-a) :=
  (yard M l).norm_le h

lemma norm_lower {x : A M l} {a}
    (h : ‖x‖ < exp (-a)) : ∀ᶠ i in l, ‖component i x‖ ≤ exp (-a) :=
  (yard M l).of_lt h

variable (M l) in
def room : Room S L (A M l) where
  act := action M l
  contraction F U h x := by
    change ‖cut M l F U x‖ ≤ ‖x‖
    refine exp_test (norm_nonneg _) fun a ha => norm_upper ?_
    filter_upwards [norm_lower ha] with i hi
    rw [component_cut M l h]
    exact ((M i).contraction F h _).trans hi
  unit := (yard M l).unit
  power := (yard M l).power
  ultra := (yard M l).ultra

end Bundle

variable {α : Type} [Finite α]

lemma leaf_bound (f : α → L) : ∃ c, 0 ≤ c ∧ ∀ a, ‖f a‖ ≤ c := by
  obtain ⟨c,h⟩ := (finite_range fun a => ‖f a‖).bddAbove
  exact ⟨max 0 c,le_max_left ..,fun a => le_max_of_le_right (h ⟨a,rfl⟩)⟩

namespace Bundle
variable {I : Type 1} {M : I → Model.{u} S L} (l : Filter I) (x : ∀ i, (M i).Symbol α)

def symbol : (α → L) →ₐ[L] A M l :=
  (AlgHom.pi (fun i => (x i).val)).codRestrict (yard M l).bounded fun f => by
    obtain ⟨c,hc,h⟩ := leaf_bound f
    obtain ⟨a,ha⟩ := exp_bound c
    exact ⟨a,Eventually.of_forall fun i => ((x i).bound f hc h).trans ha⟩

lemma component_eval (w) (i) :
    component i ((room M l).eval (symbol l x) w) = (x i).eval w := by
  induction w with
  | leaf => rfl
  | add v w hv hw => rw [Room.eval,map_add,hv,hw,Model.Symbol.eval]
  | mul v w hv hw => rw [Room.eval,map_mul,hv,hw,Model.Symbol.eval]
  | cut F U h w hw =>
    rw [Room.eval,Model.Symbol.eval,← hw]
    exact component_cut M l h _ i

lemma realistic : Realizable.{max 1 u} (fun w => ‖(room M l).eval (symbol l x) w‖) := by
  refine Room.realizes _ _ fun f c hc hf => exp_test hc fun a ha => norm_upper ?_
  exact Eventually.of_forall fun i => ((x i).bound f hc hf).trans ha.le

end Bundle

omit [Finite α] in
lemma real_nn {N : Word S L α → ℝ} (h : Realizable.{u} N) (w) : 0 ≤ N w := by
  obtain ⟨M,x,h⟩ := h
  rw [← h]; exact norm_nonneg _

open Bundle in
lemma realize_filter {I : Type 1} {N : I → Word S L α → ℝ}
    (h : ∀ i, Realizable.{u} (N i)) (l : Filter I) :
    ∃ n, Realizable.{max 1 u} n ∧ ∀ w c,
      (n w ≤ c ↔ 0 ≤ c ∧ ∀ d > c, ∀ᶠ i in l, N i w ≤ d) := by
  choose M x hx using h
  refine ⟨_,realistic l x,fun w c => ⟨fun hc => ?_, fun ⟨hc,hd⟩ => ?_⟩⟩
  · have hc0 := (norm_nonneg _).trans hc
    refine ⟨hc0,fun d hd => ?_⟩
    obtain ⟨a,rfl⟩ := exp_surj (hc0.trans_lt hd)
    simpa only [component_eval,hx] using norm_lower (hc.trans_lt hd)
  · exact exp_test hc fun a ha => norm_upper (by simpa only [component_eval,hx] using hd _ ha)


lemma realize_sup {I : Type 1} {N : I → Word S L α → ℝ}
    (h : ∀ i, Realizable.{u} (N i)) :
    ∃ n, Realizable.{max 1 u} n ∧ (∀ i w, N i w ≤ n w) ∧
      ∀ w c, 0 ≤ c → (∀ i, N i w ≤ c) → n w ≤ c := by
  obtain ⟨n,r,hn⟩ := realize_filter h ⊤
  simp only [eventually_top] at hn
  refine ⟨n,r, fun i w => ?_, fun w c hc g => (hn w c).mpr ⟨hc, fun d hd i => (g i).trans hd.le⟩⟩
  by_contra! h
  obtain ⟨d,hd,h'⟩ := exists_between h
  exact h'.not_ge (((hn w _).mp le_rfl).2 d hd i)

lemma realize_lift {N : Word S L α → ℝ} (h : Realizable.{0} N) : Realizable.{1} N := by
  obtain ⟨n,r,a,b⟩ := realize_sup (fun _ : PUnit => h)
  have : n = N := funext fun w => le_antisymm (b w _ (real_nn h w) fun _ => le_rfl) (a ⟨⟩ w)
  exact this ▸ r


theorem compact (S : Scene) (L : Type) [NormedField L] : ModelCompact S L := by
  intro α inst
  let I := {N : Word S L α → ℝ | Realizable.{1} N}
  refine isCompact_iff_compactSpace.mpr ⟨isCompact_iff_ultrafilter_le_nhds'.mpr ?_⟩
  intro (f : Ultrafilter I) _
  obtain ⟨n,r,h⟩ := realize_filter (show ∀ i : I, Realizable.{1} i.val from fun i => i.2) f
  refine ⟨⟨n,r⟩,trivial,tendsto_id'.mp (tendsto_subtype_rng.mpr ?_)⟩
  apply tendsto_pi_nhds.mpr
  intro w
  refine tendsto_order.2 ⟨fun c hc => ?_,fun c hc => ?_⟩
  · rcases f.mem_or_compl_mem {i | c < i.val w} with hi|hi
    · exact hi
    have hi : ∀ᶠ i in (f:Filter I), i.val w ≤ c := by simpa [Set.compl_ofPred] using! hi
    obtain ⟨i,hi'⟩ := hi.exists
    exact (hc.not_ge ((h w c).mpr ⟨(real_nn i.2 w).trans hi',
      fun d hd => hi.mono fun _ h => h.trans hd.le⟩)).elim
  · obtain ⟨d,hd,hd'⟩ := exists_between hc
    exact (((h w _).mp le_rfl).2 d hd).mono fun _ h => h.trans_lt hd'

end OAI.NumberTheory.RankCircuits.Virtual
