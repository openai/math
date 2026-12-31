module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Rig
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Flow
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Cord
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw

/-! # Corners with good weather -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP Flight
open scoped Ac


variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}
  {b : x.Buttons} {s : ℕ → ℕ}
  {c z : Seal.Mode}
  {σ : Type} [Fintype σ] {d : σ → ℕ}

-- DG-deferred lights.
set_option backward.isDefEq.lazyProjDelta false

namespace Rig

variable (r : Rig t U F a m b s c z d)

variable (w : (x.scene U F m).seed.Obj) {y : ℚ} (hy : 0 ≤ y)


abbrev total (q : σ → ℚ) :=
  (port U F m w (r.k.point (bundle d q))).tag.width

abbrev label (q : σ → ℚ) := F.extend (r.k.s.label q)

lemma total_eq q :
    r.total w q = ((bare x U F m).grove.sheet w).tag.width + r.label q :=
  pencil_width _ q

lemma total_add q q' : r.total w (q'+q) = r.total w q + F.extend (r.k.s.mat q') := by
  rw [total_eq,total_eq,add_assoc]
  congr 1
  simp only [label, Stencil.label, _root_.map_add]
  ac_rfl

lemma sunny_total {q} (p : Sunny F (r.total w q)) :
    ∃ l, Sky.Left l ∧ ∀ u, l ≤ u → Sunny F (r.total w (u+q)) := by
  simp_rw [total_add]
  exact sunny_step _ r.high p

structure Weather (y) (q) : Prop where
  label : Sunny F (r.label q)
  sunny : Sunny F (r.total w q)
  live : XP.Live F a (r.total w q) y
  grows : ∃ l, Sky.Left l ∧ ∀ u, l ≤ u → XP.Live F a (r.total w (u+q)) y

include r in
lemma pos : 0 < a := r.backed.choose_spec.lit.pos


include hy

lemma weather [DayLaw] : ∀ᶠ q in atTop, r.Weather w y q := by
  have tv : Tendsto (r.total w) atTop (Oriel.upper F) :=
    pencil_wide _ r.backed.choose_spec.age.polished.toProduction r.high
  have st : Tendsto r.label atTop (Oriel.upper F) :=
    (tendsto_map (f := F.extend)).comp r.high
  have sun : ∀ᶠ z in Oriel.upper F, Sunny F z := (upper_supports F).and (upper_gt F 0)
  have live := tv.eventually (upper_live r.backed.choose_spec.age.nonempty r.pos hy)
  obtain ⟨u,h⟩ := eventually_atTop.mp live
  let l : σ → ℚ := fun _ => -1
  filter_upwards [tv.eventually sun,st.eventually sun,live,eventually_ge_atTop (u-l)]
    with q k b v g
  refine ⟨b,k,v,l, fun _ => neg_neg_of_pos zero_lt_one, fun z hz => h _ ?_⟩
  exact (sub_le_iff_le_add'.mp g).trans (add_le_add hz le_rfl)

end Rig
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
