module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.DirectSum
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Cell
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.ColumnCost
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorSolution

/-!
# Volume transfer for laced batches

If we have two laced batches of the same representatives, and the batch
index type isn't too big, we can get literal arrows between the batches in
both directions: just sum the arrows through the components.

For this comparison we can **uniformize** expense bounds: among finitely
many upper rays (possible budgets), choose an inclusion-minimum. Then use
the TP sum rule. Comparing with tagged direct sum yields transfer of
volume; volume of any batch can now be read as a limit of averages.

The arrow comparison here is for the same representatives on components!
Transfer of relations *modulo* representative equivalence uses a different
argument via volume comparisons, below. We also give another basic batch:
repeating a representative arbitrarily many times (by tensoring).

`Tabulates J x y` is the Cell-level predicate. We deduce transfer of
metric estimates by integrating call transfers. For compatibility
with pushes, see `Tabulates.push`. Compatibility with repeat
will use the representative result here and the representative
description of tensor.
-/

@[expose] public noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.Batch

open OAI.Analysis.MatrixNorm

open Tensor Matrix Filter
open scoped Kronecker

variable {ι : Type} {W : Env ι} {J : Reg ι}

section

variable {d : Bulk ι} {X Y : Frame ι}
  (p : Rep W d X) (q : Rep W d Y)
  (M : ∀ i, J i → Matrix (Y i) (X i) ℂ)

/-- Summing literal arrows indexed by a cheap set. -/
lemma lit_sum (hc : Cheap W.toPace J)
    (h : ∀ j : Index J, p.Lit q (fun i => M i (j i))) :
    p.Lit q (fun i => ∑ t, M i t) := by
  let budgets (i) (t : J i) : UpperSet ℝ :=
    ⟨{a | ∃ E, Cost (W.t i) (p.pp i).portLayout (q.pp i).portLayout E a ∧
        (p.pp i).Action (q.pp i) (M i t) E}, by
      rintro _ _ hab ⟨E, ha, hE⟩
      exact ⟨E, ha.mono (W.t_pos i) hab, hE⟩⟩
  choose j hj using fun i => Finite.exists_max (budgets i)
  obtain ⟨a, ha, k⟩ := h j
  have b : W.Mild (fun i => bits (J i)) := by
    simpa only [bits, Nat.card_eq_fintype_card, Real.logb, div_eq_inv_mul, Frame.dim] using
      Pace.Mild.const_mul hc (show 0 ≤ (Real.log 2)⁻¹ by positivity)
  let r i := 2 * max (p.pp i).portLayout.rad (q.pp i).portLayout.rad + W.t i
  have rM : W.Mild (fun i => r i / W.eps i) := by
    -- Same accounting as in Cost's kit argument.
    simp only [r, add_div, mul_div_assoc, ← max_div_div_right (W.eps_pos _).le]
    exact ((p.rad.max q.rad).const_mul (by norm_num)).add W.mild_t
  refine ⟨fun i => a i + r i * bits (J i), ?_, ?_⟩
  · simpa only [add_div, div_mul_eq_mul_div] using ha.add (rM.mul b (fun i => bits_nonneg _))
  · filter_upwards [k] with i hi
    have all (t) : ∃ E, Cost (W.t i) (p.pp i).portLayout (q.pp i).portLayout E (a i) ∧
        (p.pp i).Action (q.pp i) (M i t) E :=
      hj i t hi
    choose E he he' using all
    exact ⟨_, Cost.sum (W.t_pos i) he, PP.action_sum _ (fun t _ => he' t)⟩

end

section
variable {X : Reg ι} {p : Index J → Sample W X} {q q' : Sample W (J.prod X)}

lemma Laced.lit [Kit] (h : Laced J X p q) (k : Laced J X p q')
    (hc : Cheap W.toPace J) : q.Lit q' 1 :=
  (lit_sum (J := J) q q' (fun i t => pin (X i) t * eye (X i) t) hc
    (fun j => (k.viaPin j).comp (h.fromEye j))).congr
    (.of_forall fun i => pin_eye (X i) (J i))

lemma Laced.unique [Sound] (h : Laced J X p q) (k : Laced J X p q')
    (hc : Cheap W.toPace J) : q.lat = q'.lat :=
  le_antisymm (h.lit k hc).lat_le (k.lit h hc).lat_le

end

/-! ### Lacing the tagged sum -/

section
variable {I X : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype X] [DecidableEq X] (f : I → PP X) (j : I)

lemma sack_eye :
    (sack f).Action (f j) (eye X j) (PortLayout.tagOut (fun t => (f t).portLayout) j) := by
  intro v x hx
  have hy := (PP.sol_reindex ..).mp hx
  have hz := PP.sigma_out f j hy
  rw [probe_mulVec] at hz
  rw [show eye X j *ᵥ x = fun y => x (j,y) from funext (eye_mulVec _ _ _)]
  exact hz

lemma sack_pin :
    (f j).Action (sack f) (pin X j) (PortLayout.tagIn (fun t => (f t).portLayout) j) := by
  intro v x hx
  apply (PP.sol_reindex (PP.sigma f) (Equiv.sigmaEquivProd I X) ..).mpr
  have hy := PP.sigma_in f j hx
  have e : ((pin X j *ᵥ x) ∘ Equiv.sigmaEquivProd I X) = (probe (Sigma.mk j))ᵀ *ᵥ x := by
    ext ⟨k,y⟩
    change (pin X j *ᵥ x) (k,y) = _
    rw [pin_mulVec]
    by_cases h : k = j
    · subst k
      simp [mulVec, dotProduct, probe_apply]
    · simp [mulVec, dotProduct, probe_apply, h, Ne.symm h]
  rwa [e]

end

section
variable {X : Reg ι} {p : Index J → Sample W X}

lemma laced_parcel {f : ∀ i, J i → PP (X i)}
    (hf : ∀ j i, (p j).pp i = f i (j i)) :
    Laced J X p (parcel hf) where
  curtain := ⟨_, hf⟩
  fromEye j := Rep.lit_of_cost_zero fun i => by
    rw [Rep.rescale_pp, hf]
    exact ⟨_, Cost.tagOut (W.t i) (fun t => (f i t).portLayout) (j i), sack_eye (f i) (j i)⟩
  viaPin j := Rep.lit_of_cost_zero fun i => by
    rw [Rep.rescale_pp, hf]
    exact ⟨_, Cost.tagIn (W.t i) (fun t => (f i t).portLayout) (j i), sack_pin (f i) (j i)⟩


lemma Laced.vol [Sound] {q : Sample W (J.prod X)} (h : Laced J X p q)
    {f : ∀ i, J i → PP (X i)} (hf : ∀ j i, (p j).pp i = f i (j i))
    (hc : Cheap W.toPace J) :
    q.vol = trim W.U (fun i => (∑ t, (f i t).vol (W.bell i)) / J.dim i) := by
  rw [← Rep.vol_lat, h.unique (laced_parcel hf) hc, Rep.vol_lat, parcel_vol hf hc]

lemma Laced.mean [Sound] {q : Sample W (J.prod X)} (h : Laced J X p q)
    (hc : Cheap W.toPace J) {x : Index J → ℝ} {a : ℝ}
    (hp : ∀ j, ShiftedLattice.vol (p j).lat = algebraMap ℝ _ (x j))
    (hq : ShiftedLattice.vol q.lat = algebraMap ℝ _ a) :
    Mean W.U J x a := by
  obtain ⟨f,hf⟩ := h.curtain
  refine ⟨fun i t => (f i t).vol (W.bell i), fun j => ?_, ?_⟩
  · have k := hp j
    simpa only [vol_floor_lat, hf, trim_tendsto_iff] using k
  · rwa [← trim_tendsto_iff, ← h.vol hf hc, ← Rep.vol_lat]

end

/-! ### Lacing a repeat -/

section
variable {I X : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype X] [DecidableEq X]

omit [DecidableEq I] [DecidableEq X] in
lemma sol_repeat (p : PP X) (s : ℝ) (v : I × p.portLayout.port → ℂ) (x : I × X → ℂ) :
    ((PP.wire s I).prod p).Sol v x ↔ ∀ j : I, p.Sol (fun a => v (j,a)) (fun i => x (j,i)) :=
  (PP.sol_prod_swap ..).trans (p.sol_prod_wire_right s (v ∘ Prod.swap) (x ∘ Prod.swap))

lemma repeat_eye (p : PP X) (s : ℝ) (j : I) :
    ((PP.wire s I).prod p).Action p (eye _ j) (probe (Prod.mk j)) := by
  intro v x hx
  rw [probe_mulVec, show eye X j *ᵥ x = fun y => x (j,y) from funext (eye_mulVec _ _ _)]
  exact (sol_repeat p s v x).mp hx j

lemma repeat_pin (p : PP X) (s : ℝ) (j : I) :
    p.Action ((PP.wire s I).prod p) (pin _ j) (probe (Prod.mk j))ᵀ := by
  intro v x hx
  rw [probe_transpose_mulVec (Prod.mk_right_injective j)]
  apply (sol_repeat p s _ _).mpr
  intro k
  by_cases h : k = j
  · subst k
    simpa only [(Prod.mk_right_injective j).extend_apply, pin_mulVec, ↓reduceIte] using hx
  · have e : (fun a => Function.extend (Prod.mk j) v (0 : I × p.portLayout.port → ℂ) (k,a)) = 0 :=
      funext fun a => Function.extend_apply' _ _ _ (by simp [Ne.symm h])
    rw [e]
    simp only [pin_mulVec, ite_eq_right h]
    exact p.sol_zero

omit [DecidableEq I] in
lemma repeat_cost (t s : ℝ) (m : PortLayout) (j : I) :
    Cost t ((PortLayout.atom s I).prod m) m (probe (Prod.mk j)) 0 :=
  Cost.probe t (Prod.mk_right_injective j) (fun z _ _ h => ⟨(PortLayout.atom s I).net.refl z j, h⟩)

end

lemma laced_repeat (J X : Reg ι) (p : Sample W X) (q : Sample W (J.prod X))
    (e : ∀ i, q.pp i = (PP.wire 0 (J i)).prod (p.pp i)) :
    Laced J X (fun _ => p) q where
  curtain := ⟨fun i _ => p.pp i, fun _ _ => rfl⟩
  fromEye j := Rep.lit_of_cost_zero fun i => by
    rw [Rep.rescale_pp, e]
    exact ⟨_, repeat_cost _ _ (p.pp i).portLayout (j i), repeat_eye (p.pp i) _ (j i)⟩
  viaPin j := Rep.lit_of_cost_zero fun i => by
    rw [Rep.rescale_pp, e]
    exact ⟨_, (repeat_cost _ _ (p.pp i).portLayout (j i)).transpose, repeat_pin (p.pp i) _ (j i)⟩

/-! ## Cell-level batches -/

open ShiftedLattice

variable [Sound] {X Y : ThermalReg W.thermalScale}

/-- Candidate direct sum across the index register. -/
def Tabulates (J : Reg ι) (x : Index J → Cell W X)
    (y : Cell W ((J.post W).prod X)) : Prop :=
  ∃ p q, Laced J X p q ∧ (∀ j, (p j).lat = (x j).val) ∧ q.lat = y.val

namespace Tabulates

variable {x x' : Index J → Cell W X} {y y' : Cell W ((J.post W).prod X)}

lemma sup (h : Tabulates J x y) (k : Tabulates J x' y') :
    Tabulates J (fun j => x j ⊔ x' j) (y ⊔ y') := by
  obtain ⟨p,q,h,hp,hq⟩ := h
  obtain ⟨r,s,k,hr,hs⟩ := k
  refine ⟨_, _, h.join k, fun j => ?_, ?_⟩
  · rw [Rep.merge_lat, hp, hr, Lat.merge_one, Cell.val_sup]
  · rw [Rep.merge_lat, hq, hs, Lat.merge_one, Cell.val_sup]

lemma inf (h : Tabulates J x y) (k : Tabulates J x' y') :
    Tabulates J (fun j => x j ⊓ x' j) (y ⊓ y') := by
  obtain ⟨p,q,h,hp,hq⟩ := h
  obtain ⟨r,s,k,hr,hs⟩ := k
  refine ⟨_, _, h.meet k, fun j => ?_, ?_⟩
  · rw [Rep.guardAlong_lat, hp, hr, Lat.guardAlong_one, Cell.val_inf]
  · rw [Rep.guardAlong_lat, hq, hs, Lat.guardAlong_one, Cell.val_inf]

lemma shift (h : Tabulates J x y) (s : ℝ) :
    Tabulates J (fun j => ShiftedLattice.shift (x j) s) (ShiftedLattice.shift y s) := by
  obtain ⟨p,q,h,hp,hq⟩ := h
  refine ⟨_, _, h.shift s, fun j => ?_, ?_⟩
  · rw [Rep.shift_lat, hp, Cell.val_shift]
  · rw [Rep.shift_lat, hq, Cell.val_shift]

lemma push (h : Tabulates J x y) (e : W.Fits X.bulk Y.bulk)
    {z : Index J → Cell W Y} {w : Cell W ((J.post W).prod Y)}
    (M : ∀ i, J i → Matrix (Y i) (X i) ℂ) (hs : ∀ i t, Surj (M i t))
    (hs' : ∀ i, Surj (rowBlockDiagonal (M i)))
    (hz : ∀ j, ((x j).val.rescale e).push Y.toFrame _ (fun i => hs i (j i)) = (z j).val)
    (hw : (y.val.rescale (fits_more J e)).push (J.prod Y) _ hs' = w.val) :
    Tabulates J z w := by
  obtain ⟨p,q,h,hp,hq⟩ := h
  refine ⟨_, _, h.push e M hs hs', fun j => ?_, ?_⟩
  · rw [Rep.push_lat, Rep.rescale_lat, hp, hz]
  · rw [Rep.push_lat, Rep.rescale_lat, hq, hw]

lemma volume (h : Tabulates J x y) (hc : Cheap W.toPace J) :
    Mean W.U J (fun j => vol (x j)) (vol y) := by
  obtain ⟨p,q,h,hp,hq⟩ := h
  apply h.mean hc
  · intro j
    rw [hp, ← Cell.liftH_vol, liftH_ht]
  · rw [hq, ← Cell.liftH_vol, liftH_ht]

lemma gap (h : Tabulates J x y) (k : Tabulates J x' y') (hc : Cheap W.toPace J) :
    Mean W.U J (fun j => ShiftedLattice.gap (x j) (x' j)) (ShiftedLattice.gap y y') :=
  ((h.sup k).volume hc).sub (k.volume hc)

lemma le (h : Tabulates J x y) (k : Tabulates J x' y') (hc : Cheap W.toPace J)
    (g : ∀ j, x j ≤ x' j) : y ≤ y' :=
  gap_le_zero.mp ((h.gap k hc).le (.const 0) fun j => gap_le_zero.mpr (g j))

lemma unique (h : Tabulates J x y) (k : Tabulates J x y') (hc : Cheap W.toPace J) :
    y = y' :=
  le_antisymm (h.le k hc fun _ => le_rfl) (k.le h hc fun _ => le_rfl)

lemma strip (h : Tabulates J x y) (k : Tabulates J x' y') (hc : Cheap W.toPace J)
    {r : ℝ} (g : ∀ j, Strip (x j) (x' j) r) : Strip y y' r :=
  ⟨h.le (k.shift r) hc fun j => (g j).1,
   k.le (h.shift r) hc fun j => (g j).2⟩

lemma calls (h : Tabulates J x y) (k : Tabulates J x' y') (hc : Cheap W.toPace J)
    (s : ℝ) : Mean W.U J (fun j => call (x j) (x' j) s) (call y y' s) :=
  k.gap (h.shift s) hc

/-- Transfer of metric estimates with a constraint on the mean.
No uniform bound or tail control on the family is required. -/
lemma dist_sq_le (h : Tabulates J x y) (k : Tabulates J x' y') (hc : Cheap W.toPace J)
    {a : Index J → ℝ} {b : ℝ} (hm : Mean W.U J a b)
    (g : ∀ j, dist (x j) (x' j) ^ 2 ≤ a j) :
    dist y y' ^ 2 ≤ b := by
  rw [Priced.dist_sq, ← le_inv_mul_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply Mean.integral_le (F := fun j t => call (x j) (x' j) t + call (x' j) (x j) t)
    (hx := hm.mul 2⁻¹)
  · exact fun t => (h.calls k hc t).add (k.calls h hc t)
  · exact fun _ => (call_anti ..).add (call_anti ..)
  · exact fun _ _ => add_nonneg (call_nonneg ..) (call_nonneg ..)
  · exact fun _ => (integrable_call ..).add (integrable_call ..)
  · exact (integrable_call ..).add (integrable_call ..)
  · intro j
    rw [le_inv_mul_iff₀ (by norm_num : (0:ℝ) < 2), ← Priced.dist_sq]
    exact g j

end Tabulates

end OAI.NumberTheory.Transcendence.Schanuel.Presentation.Batch
