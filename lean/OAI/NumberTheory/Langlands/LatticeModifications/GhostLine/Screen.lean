module

public import OAI.Topology.Langlands.CompactOpen
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# A probability ghost for bare plaques

Any second-countable topological group acts preserving a probability on ghosts, with
the finite partition property needed to absorb them in a palette.

Use distinct Cantor symbols indexed by compact-opens, shifted on the right; the injective
codes have full Haar measure. For a compact open subgroup, its letter separates neighbors
modulo that subgroup. Greedy measurable finite coloring (cf. `../../Plaque/Geo/GeoColor`).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.GhostLine

open Topology.Langlands

open MeasureTheory Function Set Filter TopologicalSpace MulOpposite _root_.Topology
open scoped Pointwise

@[expose] public section

/-- Ghost labels; coloring is pointwise, not mod null. -/
structure Screen (G : Type) [Group G] [TopologicalSpace G] where
  X : Type
  [act : MulAction Gᵐᵒᵖ X]
  [space : MeasurableSpace X]
  μ : Measure X
  [prob : IsProbabilityMeasure μ]
  mp : ∀ g : G, MeasurePreserving (op g • ·) μ μ
  color : ∀ (K : Subgroup G), IsCO K → ∀ O : Set G, IsCompact O →
    ∃ N, ∃ c : X → Fin N, Measurable c ∧
      (∀ g ∈ K, ∀ x, c (op g • x) = c x) ∧ (∀ g ∈ O \ K, ∀ x, c x ≠ c (op g • x))

attribute [instance] Screen.act Screen.space Screen.prob

end

abbrev C := ℕ → Fin 2

namespace Color

variable {G : Type} [Group G] {X : Type} [MulAction Gᵐᵒᵖ X] [MeasurableSpace X]

structure Graph (K : Subgroup G) where
  S : Set G
  left : ∀ k ∈ K, ∀ g ∈ S, k * g ∈ S
  F : Finset G
  sub : ↑F ⊆ S
  reps : ∀ g ∈ S, ∃ i ∈ F, i⁻¹ * g ∈ K

structure Token (K : Subgroup G) (X : Type) [MulAction Gᵐᵒᵖ X] [MeasurableSpace X]
    (Y : Type) [MeasurableSpace Y] where
  f : X → Y
  meas : Measurable f
  fix : ∀ g ∈ K, ∀ x, f (op g • x) = f x

variable {K : Subgroup G} (m : Graph K) (hm : ∀ g : G, Measurable (op g • · : X → X))
include hm

/-- Select a number with prescribed center criterion and uniform neighbor criterion. -/
lemma pick {Y : Type} [MeasurableSpace Y] (t : Token K X Y)
    (u v : ℕ → Set Y) (hu : ∀ n, MeasurableSet (u n)) (hv : ∀ n, MeasurableSet (v n))
    (ex : ∀ x, ∃ n, t.f x ∈ u n ∧ ∀ i ∈ m.F, t.f (op i • x) ∈ v n) :
    ∃ r : Token K X ℕ, ∀ x, t.f x ∈ u (r.f x) ∧ ∀ g ∈ m.S, t.f (op g • x) ∈ v (r.f x) := by
  classical
  let p x n := t.f x ∈ u n ∧ ∀ i ∈ m.F, t.f (op i • x) ∈ v n
  have wide {x n} (h : p x n) g (hg : g ∈ m.S) : t.f (op g • x) ∈ v n := by
    obtain ⟨i, hi, hi'⟩ := m.reps g hg
    simpa [← t.fix _ hi' (op i • x), ← mul_smul, ← op_mul] using h.2 i hi
  have move k (hk : k ∈ K) {x n} (h : p x n) : p (op k • x) n := by
    refine ⟨by rw [t.fix k hk]; exact h.1, fun i hi => ?_⟩
    rw [← mul_smul, ← op_mul]
    exact wide h _ (m.left k hk i (m.sub hi))
  change ∀ x, ∃ n, p x n at ex
  refine ⟨⟨_, measurable_find ex ?_, ?_⟩, fun x =>
    ⟨(Nat.find_spec (ex x)).1, wide (Nat.find_spec (ex x))⟩⟩
  · intro n
    simp only [p, ofPred_and, ofPred_forall]
    exact (t.meas (hu n)).inter (m.F.measurableSet_biInter fun i _ =>
      (t.meas.comp (hm i)) (hv n))
  · intro k hk x
    exact le_antisymm (Nat.find_min' _ (move k hk (Nat.find_spec _)))
      (Nat.find_min' _ (by simpa using move _ (K.inv_mem hk) (Nat.find_spec (ex (op k • x)))))

-- Assign a countable rank by a basis neighborhood excluding the finitely many neighbors.
lemma rank (t : Token K X C) (sep : ∀ g ∈ m.S, ∀ x, t.f x ≠ t.f (op g • x)) :
    ∃ r : Token K X ℕ, ∀ g ∈ m.S, ∀ x, r.f x ≠ r.f (op g • x) := by
  obtain ⟨b, hb, -, bas⟩ := exists_countable_basis C
  obtain ⟨u, rfl⟩ := hb.exists_eq_range (by
    obtain ⟨u, hu, -⟩ := bas.exists_subset_of_mem_open (mem_univ (0:C)) isOpen_univ
    exact ⟨u, hu⟩)
  have h (n) : MeasurableSet (u n) := (bas.isOpen (mem_range_self _)).measurableSet
  obtain ⟨r, hr⟩ := pick m hm t u (fun n => (u n)ᶜ) h (fun n => (h n).compl) fun x => by
    let s := (fun i => t.f (op i • x)) '' (m.F : Set G)
    have hx : t.f x ∈ sᶜ := by rintro ⟨i, hi, e⟩; exact sep i (m.sub hi) x e.symm
    obtain ⟨_, ⟨n, rfl⟩, hxn, sub⟩ := bas.exists_subset_of_mem_open hx
      (m.F.finite_toSet.image _).isClosed.isOpen_compl
    exact ⟨n, hxn, fun i hi h => sub h ⟨i, hi, rfl⟩⟩
  exact ⟨r, fun g hg x e => (hr x).2 g hg (by rw [e]; exact (hr _).1)⟩

lemma fresh (t : Token K X ℕ) :
    ∃ s : Token K X ℕ, ∀ x, s.f x < m.F.card + 1 ∧
      ∀ g ∈ m.S, t.f (op g • x) ≠ s.f x := by
  exact pick m hm t (fun n => { _i | n < m.F.card + 1 }) (fun n => {i | i ≠ n})
    (fun _ => .of_discrete) (fun _ => .of_discrete) fun x => by
      have h : (m.F.image (fun i => t.f (op i • x))).card < (Finset.range (m.F.card+1)).card :=
        Finset.card_image_le.trans_lt (by simp)
      obtain ⟨n, hn, e⟩ := Finset.exists_mem_notMem_of_card_lt_card h
      exact ⟨n, Finset.mem_range.mp hn, fun i hi he => e (Finset.mem_image.mpr ⟨i, hi, he⟩)⟩

-- Rank classes are independent. Assign fresh colors class by class.
lemma tint (t : Token K X C) (sep : ∀ g ∈ m.S, ∀ x, t.f x ≠ t.f (op g • x)) :
    ∃ N, ∃ c : X → Fin N, Measurable c ∧ (∀ k ∈ K, ∀ x, c (op k • x) = c x) ∧
      (∀ g ∈ m.S, g⁻¹ ∈ m.S → ∀ x, c x ≠ c (op g • x)) := by
  obtain ⟨r, hr⟩ := rank m hm t sep
  choose renew h using fresh m hm
  let step (n : ℕ) (w : Token K X ℕ) : Token K X ℕ := {
    f x := if r.f x = n then (renew w).f x else w.f x
    meas := .ite (measurableSet_eq_fun r.meas measurable_const) (renew w).meas w.meas
    fix k hk x := by rw [r.fix k hk, (renew w).fix k hk, w.fix k hk]
  }
  let w : ℕ → Token K X ℕ := Nat.rec r step
  let last x := (renew (w (r.f x))).f x
  have settle x n (hn : r.f x < n) : (w n).f x = last x := by
    induction n with
    | zero => omega
    | succ n ih =>
      change (if r.f x = n then _ else _) = _
      split
      · subst n; rfl
      · exact ih (by omega)
  have ml : Measurable last := by
    intro s hs
    have : last ⁻¹' s = ⋃ n, {x | r.f x = n} ∩ ((renew (w n)).f ⁻¹' s) := by
      ext
      simp [last]
    rw [this]
    exact .iUnion fun n => (measurableSet_eq_fun r.meas measurable_const).inter
      ((renew (w n)).meas hs)
  have one g (hg : g ∈ m.S) x (early : r.f (op g • x) < r.f x) :
      last (op g • x) ≠ last x := by
    rw [← settle _ _ early]
    exact (h _ x).2 g hg
  refine ⟨_, fun x => ⟨last x, (h _ x).1⟩, ?_, ?_, ?_⟩
  · suffices e : (fun x => (⟨last x, (h _ x).1⟩ : Fin (m.F.card + 1))) =
        Fin.ofNat (m.F.card+1) ∘ last by
      rw [e]; exact Measurable.of_discrete.comp ml
    ext x
    exact (Nat.mod_eq_of_lt (h _ x).1).symm
  · intro k hk x
    ext
    show last _ = last x
    dsimp only [last]
    rw [r.fix k hk, Token.fix _ k hk]
  · intro g hg hi x e
    have e : last x = last (op g • x) := congrArg Fin.val e
    rcases (hr g hg x).lt_or_gt with a|a
    · exact one _ hi (op g • x) (by simpa) (by simpa)
    · exact one g hg x a e.symm

lemma color [TopologicalSpace G] [IsTopologicalGroup G]
    (hK : IsCO K) {O : Set G} (hO : IsCompact O)
    (mark : X → C) (mm : Measurable mark)
    (detect : ∀ g : G, ∀ x, mark (op g • x) = mark x ↔ g ∈ K) :
    ∃ N, ∃ c : X → Fin N, Measurable c ∧
      (∀ g ∈ K, ∀ x, c (op g • x) = c x) ∧ (∀ g ∈ O \ K, ∀ x, c x ≠ c (op g • x)) := by
  let S := ((K : Set G) * (O ∪ O⁻¹)) \ K
  have cs : IsCompact S := (hK.isCompact.mul (hO.union hO.inv)).diff hK.isOpen
  obtain ⟨F, sub, reps⟩ := cs.elim_nhds_subcover (fun i => (i⁻¹ * ·) ⁻¹' (K : Set G))
    (fun i _ => (hK.isOpen.preimage (continuous_const.mul continuous_id')).mem_nhds
      (by simp))
  let graph : Graph K := {
    S := S
    left := by
      rintro k hk _ ⟨⟨a, ha, b, hb, rfl⟩, n⟩
      refine ⟨⟨_, K.mul_mem hk ha, b, hb, mul_assoc ..⟩, fun h => n ?_⟩
      simpa using K.mul_mem (K.inv_mem hk) h
    F := F
    sub := fun i hi => sub i hi
    reps := fun _ hg => by
      obtain ⟨i, hi, e⟩ := mem_iUnion₂.mp (reps hg)
      exact ⟨i, hi, e⟩
  }
  obtain ⟨N, c, mc, fx, p⟩ := tint graph hm
    ⟨mark, mm, fun k hk x => (detect k x).mpr hk⟩
    (fun g hg x e => hg.2 ((detect g x).mp e.symm))
  refine ⟨N, c, mc, fx, fun g hg => p g ?_ ?_⟩
  · exact ⟨⟨_, K.one_mem, _, .inl hg.1, one_mul g⟩, hg.2⟩
  · exact ⟨⟨_, K.one_mem, _, .inr (by simpa using hg.1), one_mul _⟩,
      fun h => hg.2 (K.inv_mem_iff.mp h)⟩

end Color

lemma co_countable (G : Type) [TopologicalSpace G] [SecondCountableTopology G] :
    Countable (CompactOpens G) := by
  classical
  obtain ⟨b, cb, -, bas⟩ := exists_countable_basis G
  let := cb.to_subtype
  have enc (U : CompactOpens G) :
      ∃ F : Finset b, (U : Set G) = ⋃ i ∈ F, i.val := by
    let cover (i : b) := if i.val ⊆ (U : Set G) then i.val else ∅
    obtain ⟨F, h⟩ := U.isCompact.elim_finite_subcover cover
      (fun i => by unfold cover; split; exact bas.isOpen i.property; exact isOpen_empty)
      (fun x hx => by
        obtain ⟨i, hi, hx, h⟩ := bas.exists_subset_of_mem_open hx U.isOpen
        exact mem_iUnion.mpr ⟨⟨i, hi⟩, by simpa [cover, h]⟩)
    refine ⟨F.filter (fun i => i.val ⊆ (U : Set G)), Subset.antisymm ?_
      (iUnion₂_subset fun _ h => (Finset.mem_filter.mp h).2)⟩
    intro x hx
    obtain ⟨i, hi, m⟩ := mem_iUnion₂.mp (h hx)
    unfold cover at m
    split at m
    · exact mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, by assumption⟩, m⟩
    · contradiction
  choose f hf using enc
  have : Injective f := fun U V h => SetLike.coe_injective (by rw [hf U, hf V, h])
  exact this.countable

abbrev Codes (I : Type) := {x : I → C // Injective x}

lemma codes (I : Type) [Countable I] :
    ∃ μ : Measure (Codes I), IsProbabilityMeasure μ ∧
      ∀ (e : Equiv.Perm I) (f : Codes I → Codes I),
        (∀ x i, (f x).val i = x.val (e i)) → MeasurePreserving f μ μ := by
  classical
  let ν : Measure (I → C) := Measure.addHaarMeasure ⊤
  let σ : Measure C := Measure.addHaarMeasure ⊤
  have norm : ν univ = 1 := Measure.addHaarMeasure_self (K₀ := ⊤)
  have norm' : σ univ = 1 := Measure.addHaarMeasure_self (K₀ := ⊤)
  have null : σ {0} = 0 := by
    by_contra h
    exact (measure_ne_top σ univ) (infinite_univ.meas_eq_top
      ⟨_, h, fun x _ => (Measure.addHaar_singleton σ x).ge⟩)
  have full : ∀ᵐ x ∂ν, Injective x := by
    unfold Injective
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ _ => h
    let d : (I → C) →+ C :=
      Pi.evalAddMonoidHom (fun _ : I => C) i - Pi.evalAddMonoidHom (fun _ : I => C) j
    have hd (x) : d x = x i - x j := rfl
    have m : MeasurePreserving d ν σ := AddMonoidHom.measurePreserving
      ((continuous_apply i).sub (continuous_apply j))
      (fun z => ⟨fun k => if k = i then z else 0, by rw [hd]; simp [Ne.symm h]⟩)
      (norm.trans norm'.symm)
    simpa [ae_iff, h, preimage, hd, sub_eq_zero] using
      (m.measure_preimage (measurableSet_singleton _).nullMeasurableSet).trans null
  have ms : MeasurableSet {x : I → C | Injective x} := by
    simp only [Injective, ofPred_forall]
    refine .iInter fun i => .iInter fun j => ?_
    by_cases h : i = j
    · simp [h]
    · simp only [h]
      exact (measurableSet_eq_fun (show Measurable (fun x : I → C => x i) from measurable_pi_apply i)
        (measurable_pi_apply j)).compl
  let π : Codes I → (I → C) := Subtype.val
  let μ := Measure.comap π ν
  have emb : MeasurableEmbedding π := .subtype_coe ms
  have mp : MeasurePreserving π μ ν := by
    have h : ν.restrict {x | Injective x} = ν := Measure.restrict_eq_self_of_ae_mem full
    have t := measurePreserving_subtype_coe (μa := ν) ms
    rw [h] at t
    exact t
  refine ⟨μ, ⟨(mp.measure_preimage (s := univ) .univ).trans norm⟩, ?_⟩
  intro e f hf
  let d : (I → C) →+ (I → C) := ⟨⟨fun x => x ∘ e, rfl⟩, fun _ _ => rfl⟩
  have m : MeasurePreserving d ν ν :=
    AddMonoidHom.measurePreserving (continuous_pi fun i => continuous_apply (e i))
      (fun y => ⟨y ∘ e.symm, show (y ∘ e.symm) ∘ e = y by ext; simp⟩) rfl
  have comp : MeasurePreserving (π ∘ f) μ ν := by
    rw [show π ∘ f = d ∘ π from funext fun x => funext (hf x)]
    exact m.comp mp
  exact ⟨emb.measurable_comp_iff.mp comp.measurable, emb.map_injective (by
    rw [Measure.map_map mp.measurable (emb.measurable_comp_iff.mp comp.measurable),
      comp.map_eq, mp.map_eq])⟩

public theorem screen (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] : Nonempty (Screen G) := by
  let := co_countable G
  obtain ⟨μ, p, h⟩ := codes (CompactOpens G)
  let L (g : G) : CompactOpens G → CompactOpens G :=
    CompactOpens.map _ (Homeomorph.mulLeft g).continuous (Homeomorph.mulLeft g).isOpenMap
  have e g U : ((L g U : CompactOpens G) : Set G) = (g * ·) '' (U : Set G) := rfl
  have mul (g k : G) U : L g (L k U) = L (g * k) U := by
    apply SetLike.coe_injective
    simp only [e, image_image, mul_assoc]
  have one U : L 1 U = U := SetLike.coe_injective (by simp [e])
  let perm (g : G) : Equiv.Perm (CompactOpens G) :=
    ⟨L g, L g⁻¹, fun U => by simp [mul, one], fun U => by simp [mul, one]⟩
  let X := Codes (CompactOpens G)
  let : MulAction Gᵐᵒᵖ X := {
    smul g x := ⟨x.val ∘ perm g.unop, x.property.comp (perm g.unop).injective⟩
    one_smul x := Subtype.ext (funext fun U => congrArg x.val (one U))
    mul_smul g k x := Subtype.ext (funext fun U => congrArg x.val (mul k.unop g.unop U).symm)
  }
  have mp (g : G) : MeasurePreserving (op g • · : X → X) μ μ :=
    h (perm g) _ (fun _ _ => rfl)
  refine ⟨{X := X, μ := μ, prob := p, mp := mp, color := ?_}⟩
  intro K hK O hO
  let U : CompactOpens G := ⟨⟨K, hK.isCompact⟩, hK.isOpen⟩
  refine Color.color (fun g => (mp g).measurable) hK hO (fun x : X => x.val U)
    measurable_subtype_coe.eval ?_
  intro g x
  change x.val (L g U) = x.val U ↔ _
  rw [x.property.eq_iff, ← SetLike.coe_set_eq, e]
  constructor
  · intro h
    show g ∈ (U : Set G)
    rw [← h]
    exact ⟨_, K.one_mem, mul_one g⟩
  · intro hg
    exact Subset.antisymm (image_subset_iff.mpr fun _ hk => K.mul_mem hg hk)
      fun _ hk => ⟨_, K.mul_mem (K.inv_mem hg) hk, mul_inv_cancel_left ..⟩

end OAI.NumberTheory.Langlands.LatticeModifications.GhostLine
