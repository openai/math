module

public import OAI.NumberTheory.Transcendence.Schanuel.Microstates.Tightness
public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.ShearSplit
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Coordinates
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.LabelLimit
import OAI.NumberTheory.Transcendence.Schanuel.LengthTransfer.Tangent

/-!
# Reindexing and tensor products of tight states
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit Circuit.BundleLabels CAT StateSpace Filter
open scoped Topology unitInterval

variable {ι κ α β : Type} {p q r n : ℕ}

namespace StateSpace
variable {A : StateSpace}

def busReindex (e : ι ≃ κ) (x : A (ComplexDigits n ι)) : A (ComplexDigits n κ) :=
  run (ComplexDigits.reindex n e).toEquiv x

def busTensor (x : A (ComplexDigits n ι)) (y : A (ComplexDigits n κ)) : A (ComplexDigits n (ι ⊕ κ)) :=
  run (ComplexDigits.binary n ι κ).toEquiv.symm (x ⊠ y)

@[simp] lemma label_busReindex {Ω : Type} (f : Ω → ComplexDigits n κ) (e : ι ≃ κ)
    (x : A (ComplexDigits n ι)) :
    label f (busReindex e x) = label (fun a i => f a (e i)) x :=
  label_run ..

@[simp] lemma label_busTensor {Ω : Type} (f : Ω → ComplexDigits n (ι ⊕ κ))
    (x : A (ComplexDigits n ι)) (y : A (ComplexDigits n κ)) :
    label f (busTensor x y) = label (fun a i => f a (.inl i)) x *
      label (fun a j => f a (.inr j)) y := by
  rw [busTensor, label_run, label_pack]
  rfl

@[simp] lemma dist_busReindex (e : ι ≃ κ) (x y : A (ComplexDigits n ι)) :
    dist (busReindex e x) (busReindex e y) = dist x y :=
  dist_run ..

lemma sq_busTensor (x y : A (ComplexDigits n ι)) (a b : A (ComplexDigits n κ)) :
    dist (busTensor x a) (busTensor y b) ^ 2 = dist x y ^ 2 + dist a b ^ 2 := by
  rw [busTensor, busTensor, dist_run, sq_pack]

lemma dist_busTensor_le (x y : A (ComplexDigits n ι)) (a b : A (ComplexDigits n κ)) :
    dist (busTensor x a) (busTensor y b) ≤ dist x y + dist a b := by
  rw [busTensor, busTensor, dist_run]
  exact dist_pack_le ..

lemma busReindex_anchor [Finite ι] [Finite κ] (e : ι ≃ κ) (t : ℝ) :
    busReindex e (A.anchor (ComplexDigits n ι) t) = A.anchor _ t :=
  A.run_anchor ..

lemma busTensor_anchor [Finite ι] [Finite κ] (t : ℝ) :
    busTensor (A.anchor (ComplexDigits n ι) t) (A.anchor (ComplexDigits n κ) t) = A.anchor _ t := by
  rw [busTensor, ← anchor_prod, run_anchor]

end StateSpace

namespace Microstates

variable (d : Microstates)

lemma busReindex_splice (e : ι ≃ κ) (h : n = p + q)
    (x : d.A (ComplexDigits p ι)) (y : d.A (ComplexDigits q ι)) :
    busReindex e (d.splice h x y) = d.splice h (busReindex e x) (busReindex e y) := by
  apply label_injective
  simp [splice]
  rfl

lemma busTensor_splice (h : n = p + q)
    (x : d.A (ComplexDigits p ι)) (y : d.A (ComplexDigits q ι))
    (a : d.A (ComplexDigits p κ)) (b : d.A (ComplexDigits q κ)) :
    busTensor (d.splice h x y) (d.splice h a b) =
    d.splice h (busTensor x a) (busTensor y b) := by
  apply label_injective
  simp [splice]
  exact mul_mul_mul_comm ..

variable [Finite ι] [Finite κ]

lemma busReindex_step (e : ι ≃ κ) :
    busReindex e (d.step ι n) = d.step κ n := by
  rw [step, step, busReindex_splice, busReindex_anchor, busReindex_anchor]

lemma busTensor_step :
    busTensor (d.step ι n) (d.step κ n) = d.step (ι ⊕ κ) n := by
  rw [step, step, step, busTensor_splice, busTensor_anchor, busTensor_anchor]

lemma grow_reindex (e : ι ≃ κ) (x : d.A (Board r ι)) (n : ℕ) :
    d.grow (busReindex e x) n = busReindex e (d.grow x n) := by
  unfold grow extendDigits
  split
  · rw [busReindex_splice, busReindex_splice, busReindex_anchor, busReindex_anchor]
  · rw [busReindex_step]

lemma grow_tensor (x : d.A (Board r ι)) (y : d.A (Board r κ)) (n : ℕ) :
    d.grow (busTensor x y) n = busTensor (d.grow x n) (d.grow y n) := by
  unfold grow extendDigits
  split
  · rw [busTensor_splice, busTensor_splice, busTensor_anchor, busTensor_anchor]
  · rw [busTensor_step]

@[simp] lemma lowTest_busReindex (e : ι ≃ κ) (t) (x : d.A (Board n ι)) :
    d.lowTest t (busReindex e x) = d.lowTest t x := by
  rw [lowTest, cold, ← busReindex_anchor e]
  refine displacement_run _ _ _ (ComplexDigits.reindex _ e) ?_ _ _
  intro; rfl

@[simp] lemma highTest_busReindex (e : ι ≃ κ) (t) (x : d.A (Board n ι)) :
    d.highTest t (busReindex e x) = d.highTest t x := by
  rw [highTest, hot, ← busReindex_anchor e]
  refine displacement_run _ _ _ (ComplexDigits.reindex _ e) ?_ _ _
  intro; rfl

lemma lowTest_busTensor (t) (x : d.A (Board n ι)) (y : d.A (Board n κ)) :
    d.lowTest t (busTensor x y) ^ 2 = d.lowTest t x ^ 2 + d.lowTest t y ^ 2 := by
  rw [lowTest, cold, ← busTensor_anchor]
  exact displacement_pair _ (ComplexDigits.binary ..) _ _ _ (fun _ => rfl) _ _ _ _

lemma highTest_busTensor (t) (x : d.A (Board n ι)) (y : d.A (Board n κ)) :
    d.highTest t (busTensor x y) ^ 2 = d.highTest t x ^ 2 + d.highTest t y ^ 2 := by
  rw [highTest, hot, ← busTensor_anchor]
  exact displacement_pair _ (ComplexDigits.binary ..) _ _ _ (fun _ => rfl) _ _ _ _

private lemma smallHyp {a b c : ℕ → ℝ} (ha : Tendsto a filt (𝓝 0))
    (hb : Tendsto b filt (𝓝 0)) (hc : ∀ i, c i ^ 2 = a i ^ 2 + b i ^ 2) :
    Tendsto c filt (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [← hc, Real.sqrt_sq_eq_abs] using ((ha.pow 2).add (hb.pow 2)).sqrt

variable {d} {f : d.Series ι} {g : d.Series κ}

lemma Tight.reindex (hf : d.Tight f) (e : ι ≃ κ) :
    d.Tight (fun n => busReindex e (f n)) where
  low h := by simpa using hf.low h
  high h := by simpa using hf.high h

lemma Tight.tensor (hf : d.Tight f) (hg : d.Tight g) :
    d.Tight (fun n => busTensor (f n) (g n)) where
  low h := smallHyp (hf.low h) (hg.low h) (fun _ => lowTest_busTensor ..)
  high h := smallHyp (hf.high h) (hg.high h) (fun _ => highTest_busTensor ..)

variable [Facts]

lemma Fine.reindex (hf : d.Fine f) (e : ι ≃ κ) :
    d.Fine (fun n => busReindex e (f n)) where
  tight := hf.tight.reindex e
  caps := hf.caps.mono (fun _ h => h.run (ComplexDigits.reindex _ e))
  near := by
    obtain ⟨r,h⟩ := hf.near
    exact ⟨r,h.mono (fun n hn => by rwa [← d.busReindex_step e, dist_busReindex])⟩

lemma Fine.tensor (hf : d.Fine f) (hg : d.Fine g) :
    d.Fine (fun n => busTensor (f n) (g n)) where
  tight := hf.tight.tensor hg.tight
  caps := (hf.caps.and hg.caps).mono (fun _ h => (h.1.pack h.2).run (ComplexDigits.binary ..).symm)
  near := by
    obtain ⟨r,h⟩ := hf.near
    obtain ⟨s,k⟩ := hg.near
    refine ⟨r+s,(h.and k).mono fun _ l => ?_⟩
    rw [← busTensor_step]
    exact (dist_busTensor_le ..).trans (add_le_add l.1 l.2)

variable (d)

/-- Transport a pad state by reindexing the wires. -/
def reindex (e : ι ≃ κ) (x : d.Pad ι) : d.Pad κ :=
  (x.fine.reindex e).pad

/-- Tensor two pad states, on a sum of wires. -/
def tensor (x : d.Pad ι) (y : d.Pad κ) : d.Pad (ι ⊕ κ) :=
  (x.fine.tensor y.fine).pad

variable {d} {x : d.Pad ι} {y : d.Pad κ}

lemma Realizes.reindex (hx : Realizes f x) (e : ι ≃ κ) :
    Realizes (fun n => busReindex e (f n)) (d.reindex e x) :=
  (x.fine.reindex e).realizes.congr_dist (by
    simpa using (x.realizes.eq_iff hx).mp rfl)

lemma Realizes.tensor (hx : Realizes f x) (hy : Realizes g y) :
    Realizes (fun n => busTensor (f n) (g n)) (d.tensor x y) :=
  (x.fine.tensor y.fine).realizes.congr_dist
    (smallHyp ((x.realizes.eq_iff hx).mp rfl) ((y.realizes.eq_iff hy).mp rfl)
      (fun _ => sq_busTensor ..))

variable (d)

@[simp] lemma dist_reindex (e : ι ≃ κ) (x y : d.Pad ι) :
    dist (d.reindex e x) (d.reindex e y) = dist x y :=
  tendsto_nhds_unique ((x.realizes.reindex e).dist (y.realizes.reindex e))
    (by simpa using x.realizes.dist y.realizes)

lemma isometry_reindex (e : ι ≃ κ) : Isometry (d.reindex e) :=
  Isometry.of_dist_eq (d.dist_reindex e)

lemma sq_tensor (x y : d.Pad ι) (a b : d.Pad κ) :
    dist (d.tensor x a) (d.tensor y b) ^ 2 = dist x y ^ 2 + dist a b ^ 2 :=
  tendsto_nhds_unique
    (((x.realizes.tensor a.realizes).dist (y.realizes.tensor b.realizes)).pow 2)
    ((((x.realizes.dist y.realizes).pow 2).add ((a.realizes.dist b.realizes).pow 2)).congr
      (fun _ => (sq_busTensor ..).symm))

lemma dist_embed_reindex (e : ι ≃ κ) (x : d.A (Board n ι)) (y : d.Pad ι) :
    dist (d.embed (busReindex e x)) (d.reindex e y).val = dist (d.embed x) y.val :=
  tendsto_nhds_unique ((d.lim_embed _).dist (y.realizes.reindex e))
    (((d.lim_embed x).dist y.realizes).congr (fun _ => by rw [grow_reindex, dist_busReindex]))

lemma sq_embed_tensor (x : d.A (Board n ι)) (y : d.A (Board n κ))
    (a : d.Pad ι) (b : d.Pad κ) :
    dist (d.embed (busTensor x y)) (d.tensor a b).val ^ 2 =
      dist (d.embed x) a.val ^ 2 + dist (d.embed y) b.val ^ 2 :=
  tendsto_nhds_unique (((d.lim_embed _).dist (a.realizes.tensor b.realizes)).pow 2)
    ((((d.lim_embed x).dist a.realizes).pow 2 |>.add
      (((d.lim_embed y).dist b.realizes).pow 2)).congr
      (fun _ => by rw [grow_tensor, sq_busTensor]))

/-! ## Tensor coherence

For coherence proofs, `apply d.address_injective` then simplify `address` of each expression,
giving an equality to prove in a commutative monoid.
-/

variable {Ω : Type}

abbrev Station (Ω : Type) :=
  LimitLabel filt (fun _ => d.A.S) (fun n => Board n Ω)

/-- Address a pad state with wire names from `Ω`. -/
def address (s : ι → Ω) (x : d.Pad ι) : d.Station Ω :=
  limitLabel _ _ (fun _ w i => w (s i)) x.rep

omit [Facts] in
lemma address_injective : Function.Injective (d.address (id : ι → ι)) :=
  fun x y h => (x.realizes.eq_iff y.realizes).mpr (limitLabel_inj h)

variable {d} in
omit [Facts] in
lemma Realizes.address (hx : Realizes f x) (s : ι → Ω) :
    d.address s x = limitLabel _ _ (fun _ w i => w (s i)) f :=
  limitLabel_congr _ ((x.realizes.eq_iff hx).mp rfl)

@[simp] lemma address_reindex (s : κ → Ω) (e : ι ≃ κ) (x : d.Pad ι) :
    d.address s (d.reindex e x) = d.address (fun i => s (e i)) x := by
  rw [(x.realizes.reindex e).address, address]
  simp [limitLabel]

@[simp] lemma address_tensor (s : ι ⊕ κ → Ω) (x : d.Pad ι) (y : d.Pad κ) :
    d.address s (d.tensor x y) =
      d.address (fun i => s (.inl i)) x * d.address (fun j => s (.inr j)) y := by
  rw [(x.realizes.tensor y.realizes).address, address, address]
  simp only [limitLabel, label_busTensor, ← map_mul]
  rfl

variable [Finite α] [Finite β]

@[simp] lemma reindex_refl (x : d.Pad ι) : d.reindex (.refl _) x = x := by
  apply d.address_injective
  rw [address_reindex]; rfl

lemma reindex_trans (e : ι ≃ κ) (g : κ ≃ α) (x : d.Pad ι) :
    d.reindex (e.trans g) x = d.reindex g (d.reindex e x) := by
  apply d.address_injective
  simp

@[simp] lemma reindex_symm (e : ι ≃ κ) (x : d.Pad ι) :
    d.reindex e.symm (d.reindex e x) = x := by
  simp [← reindex_trans]

@[simp] lemma reindex_symm' (e : ι ≃ κ) (y : d.Pad κ) :
    d.reindex e (d.reindex e.symm y) = y := d.reindex_symm e.symm y

lemma reindex_tensor (e : ι ≃ α) (g : κ ≃ β) (x : d.Pad ι) (y : d.Pad κ) :
    d.reindex (e.sumCongr g) (d.tensor x y) = d.tensor (d.reindex e x) (d.reindex g y) := by
  apply d.address_injective
  simp

lemma tensor_comm (x : d.Pad ι) (y : d.Pad κ) :
    d.reindex (Equiv.sumComm ..) (d.tensor x y) = d.tensor y x := by
  apply d.address_injective
  simp [mul_comm]

lemma tensor_assoc (x : d.Pad ι) (y : d.Pad κ) (z : d.Pad α) :
    d.reindex (Equiv.sumAssoc ..) (d.tensor (d.tensor x y) z) =
      d.tensor x (d.tensor y z) := by
  apply d.address_injective
  simp [mul_assoc]

end Microstates

end OAI.NumberTheory.Transcendence.Schanuel
