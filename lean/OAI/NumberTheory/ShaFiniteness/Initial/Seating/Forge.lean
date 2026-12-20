module
public import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Filter
public import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Palette
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Mute

/-!
# Selector Palette on FQ ambient

Extends Kiln.Collect.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Forge

open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine Classical
set_option synthInstance.maxSize 4096

variable {z : Input} {a b : z.sig.Wire}

variable {I : Type} (τ : z.loc ⟶ᵢ fixed I)

/-- External choice splitting ambient zones by local selector. -/
def pickMask (s : IPred z.loc) (U : (H z).Zone a) :=
  (ambient z).zone (((ambient z).rep U).choose.filter s)

lemma pick_eq (s : IPred z.loc) (E : Plan a) :
    pickMask s ((ambient z).zone E) = (ambient z).zone (E.filter s) :=
  let h := ((ambient z).rep ((ambient z).zone E)).choose_spec
  le_antisymm (Plan.filter_mono s h.ge) (Plan.filter_mono s h.le)

@[internal] def part (s : Set I) : IPred z.loc := ★(fun v => τ v ∈ s)

abbrev colors : HX.Palette (H z) I where
  pick s _ := pickMask (part τ s)
  union s t _ U := by
    obtain ⟨E, rfl⟩ := (ambient z).rep U
    rw [pick_eq,pick_eq,pick_eq, ← Lab.zone_either]
    apply ambient_eq; intro v
    have f : v ∈ part τ (s ∪ t) ↔ v ∈ part τ s ∨ v ∈ part τ t := by standardize; rfl
    rw [Lab.zone_either,Plan.zone_filter,Plan.zone_filter,Plan.zone_filter,f]
    by_cases h : v ∈ part τ s <;> by_cases k : v ∈ part τ t <;> simp [h,k]
  univ U := by
    obtain ⟨E, rfl⟩ := (ambient z).rep U
    rw [pick_eq]
    apply ambient_eq; intro v
    rw [Plan.zone_filter, ite_eq_left (by standardize; trivial)]
  disjoint s _ U := by
    obtain ⟨E, rfl⟩ := (ambient z).rep U
    rw [pick_eq,pick_eq, ← Lab.zone_both, ← Lab.zone_nil]
    apply ambient_eq; intro v
    have f : v ∈ part τ sᶜ ↔ ¬ v ∈ part τ s := by standardize; rfl
    rw [Lab.zone_nil, Lab.zone_both, Plan.zone_filter, Plan.zone_filter,f]; split <;> simp_all
  mono s _ U V h := by
    obtain ⟨E, rfl⟩ := (ambient z).rep U
    obtain ⟨F, rfl⟩ := (ambient z).rep V
    rw [pick_eq,pick_eq]; exact Plan.filter_mono _ h
  sends s _ _ U f := by
    obtain ⟨E, rfl⟩ := (ambient z).rep U
    rw [pick_eq, ← Lab.zone_map, ← Lab.zone_map,pick_eq]
    apply ambient_le; intro v
    rw [Lab.zone_map,Plan.zone_filter,Plan.zone_filter,Lab.zone_map]
    split <;> simp

/-- Weight of a unit mask with normalized total. -/
lemma gate (s : IPred z.loc) {p : z.P} (hp : p ∈ z.marks) (n : ℕ)
    (he : ★[F := z.f]((∑ v ∈ (F.group p).filter s, F.K.wt v) * n = 1))
    (x : z.G.R) :
    reval (cloud z) (fun i => if Inside p i ∧ i ∈ s then x else 0) * n = x := by
  let f := opack fun i => if Inside p i ∧ i ∈ s then x.val else 0
  have k := reval_approx (cloud z) (g := f) (by legal)
    (f := fun i => if Inside p i ∧ i ∈ s then x else 0) (fun i => by
      rw [show f i = if Inside p i ∧ i ∈ s then x.val else 0 from by standardize; rfl]
      split_ifs <;> rtrop)
  have e : heval (cloud z) f * (n : z.G.R).val = x.val := by
    rw [Scale.R.val_natCast]
    fqstd with hp he
    simp [hp,mul_ite]
    rw [← Finset.sum_filter, ← Finset.sum_mul,
      show Finset.univ.filter (fun x => x ∈ F.group p ∧ s x) = (F.group p).filter s from
        by ext; simp, mul_right_comm, he, one_mul]
  apply Scale.R.eq_iff.mpr
  rw [Scale.R.val_mul, ← e]
  exact k.symm.mul (by trop) (by trop) (by trop)

lemma gate_dim (s : IPred z.loc) {p : z.P} (hp : p ∈ z.marks) (n : ℕ)
    (he : ★[F := z.f]((∑ v ∈ (F.group p).filter s, F.K.wt v) * n = 1)) (U : (C z).Zone a) :
    (pickMask s (red p U)).dim * n = (red p U).dim := by
  obtain ⟨x,h,rfl⟩ := rep U
  rw [Batch.red_eq,pick_eq,ambient_dim,ambient_dim]
  let d := z.G.res z.D * x.rate Oracle.master
  have h1 (i : z.loc) : ((localAt i).zone (x.pan p h)).dim =
      if Inside p i then d else 0 := by
    rw [Batch.pan_local]; split <;> simp [Batch.pane_dim,d]
  have h2 (i : z.loc) : ((localAt i).zone ((x.pan p h).filter s)).dim =
      if Inside p i ∧ i ∈ s then d else 0 := by
    rw [Plan.zone_filter]; split <;> simp_all
  unfold Lab.length; change reval _ (fun i => ((localAt i).zone _).dim) * _ =
    reval _ (fun i => ((localAt i).zone _).dim)
  simp_rw [h2, h1, ingress hp, gate s hp n he]

lemma pick_mute (s : IPred z.loc) (p : z.P) {x : z.Ore a} {r : z.Voices a}
    (h : z.Clear x r) {m : IPred z.loc}
    (e : ∀ i, Inside p i → (i ∈ m ↔ ¬ i ∈ s)) :
    pickMask s (red p (ingot x)) = mute p x (z.blind r m) := by
  rw [mute_eq p h (Input.valid_blind _),ingot_eq h.1,Batch.red_eq,pick_eq]
  apply ambient_eq; intro i
  rw [Plan.zone_filter, Batch.pan_local, Batch.cloak_local,
    Batch.molten_blind _ _ _ (stock_clear.mp h)]
  by_cases hi : Inside p i
  · rw [e i hi]; split <;> simp_all
  · simp [hi]

end OAI.NumberTheory.EllipticRank.Forge
