module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.SlamPadding
public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Pantry
import OAI.NumberTheory.Langlands.LatticeModifications.Clearance.Loading

/-!
# Static palettes for trace (Paper 4 §99) and pair exchange (§101)

Input: any `Rise` unary ordinary chamber with tags β. The indices of a
finite palette of colors embed in one slot's inventory; colors satisfy the chamber
condition for morphing static terrain. Inventories can include extra columns for
probes (after "Choose the expressions"); `Records` gives both the
embedding and a further interior-ray lift.

Recovery of palette-only rays is nominal, on costs named through
`ClockData.polar` (or stationary charge prices linked by this map);
this is NOT an assertion of changing arithmetic systems (e.g., independence
of inventory choice).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slam

set_option autoImplicit false

open Filigree Moray Supply

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

/-- Chamber colors with allowed spread <log `q`. -/
def dyes (a : S.QuakeShape) (q : ℕ) : Set S.clock.Color :=
  { c | S.clock.Strict (a.order false) c ∧ S.clock.Spread (Real.log q) c }

abbrev hues (g : Rise l Unit) := dyes (g.y ()) p

/-- Any ordinary chamber terrain at β ("all tags genuinely β"). -/
structure Cusp (g : Rise l Unit) : Prop where
  ordinary : g.Ordinary

variable {ι : Type}

abbrev Floor (g : Rise l Unit) := Terrain l (fun _ ↦ g.y ())

variable {g : Rise l Unit}

variable {a : S.QuakeShape} {q : ℕ}

lemma isOpen_dyes : IsOpen (dyes a q) :=
  isOpen_iff_mem_nhds.mpr fun _ h ↦ h.1.eventually.and h.2.eventually

open Filter
open scoped _root_.Topology

lemma frequently_dyes (hq : 1 < q) :
    ∃ᶠ t in 𝓝 (0 : S.clock.Color), t ∈ dyes a q ∧ S.clock.RatLen t := by
  intro h
  obtain ⟨δ, δp, bad⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨t, rat, strict, size⟩ := S.clock.exists_short_strict (a.nodup false)
    (lt_min δp (Real.log_pos (show 1 < (q:ℝ) by exact_mod_cast hq)))
  have mem : t ∈ Metric.ball (0 : S.clock.Color) δ := by
    rw [Metric.mem_ball, dist_pi_lt_iff δp]
    intro j
    rw [Pi.zero_apply, Real.dist_eq, sub_zero, abs_of_pos (size j).1]
    exact (size j).2.trans_le (min_le_left ..)
  refine bad mem ⟨⟨strict, fun i j i' j' ↦ ?_⟩, rat⟩
  exact (sub_lt_self _ (size _).1).trans ((size _).2.trans_le (min_le_right ..))

/-- Replicate a palette in all slots with a fixed extra column ("hub"). -/
structure Slate (S : FieldSetup F) where
  X : Col → S.clock.Color
  G : ℕ → Face
  hub (j) : G j
  z : S.clock.Color

def Slate.t (s : Slate S) (g : Rise l Unit) : Floor g :=
  ⟨s.X, fun _ ↦ false, ⟨fun _ ↦ beta g ()⟩⟩

structure Polished (s : Slate S) (a : S.QuakeShape) (q : ℕ) : Prop where
  one_lt : 1 < q
  dye (i) : s.X i ∈ dyes a q
  compact : IsCompact (Set.range s.X)
  slots (j) : (s.G j).slots = {j}
  color (j) : s.X (s.hub j) = s.z
  pitch (j) : S.clock.Pitch (fun c : s.G j ↦ s.X c) s.z
  twin (j k) : ∃ e : s.G j ≃ s.G k, ∀ i : s.G j, s.X i = s.X (e i)
  onto (j) : Function.Surjective (S.clock.polar (fun c : s.G j ↦ s.X c))

/-- Slate includes (and gives interior price lifts for) raw palette. -/
structure Records (s : Slate S) (cols : ι → S.clock.Color) : Prop where
  inj (j) : ∃ e : ι ↪ s.G j, ∀ i, s.X (e i) = cols i
  pitch (j i) : S.clock.Pitch (fun c : s.G j ↦ s.X c) (cols i)

variable {s : Slate S}

lemma Polished.basis (h : Polished s a q) (g : Rise l Unit) (j : ℕ) :
    ∃ B, ∀ i, ∃ x,
      S.clock.span (S.clock.bleed ((s.t g).sched.paint (s.G j) x)) = Pi.single i 1 ∧
        ∀ a, |x a| ≤ B := by
  choose x hx using fun i ↦ Clearance.span_polar_surjective _ (h.onto j) (Pi.single i 1)
  obtain ⟨B, hB⟩ := (Set.finite_range (fun j : S.clock.Panel × (s.G j) ↦ |x j.1 j.2|)).bddAbove
  refine ⟨B, fun i ↦ ⟨x i, ?_, fun a ↦ hB (Set.mem_range_self (i, a))⟩⟩
  rw [Schedule.paint, ClockData.bleed_tint]
  exact hx _

lemma Polished.mono (h : Polished s a q) {q'} (le : q ≤ q') : Polished s a q' := by
  refine { h with one_lt := h.one_lt.trans_le le, dye := ?_ }
  intro i
  refine ⟨(h.dye i).1, fun r j k b ↦ ((h.dye i).2 _ _ _ _).trans_le (Real.log_le_log ?_ ?_)⟩
  · exact_mod_cast (Nat.one_pos.trans h.one_lt)
  · exact_mod_cast le

lemma Polished.fit (h : Polished s (g.y ()) p) (cg : Cusp g) (G) : (s.t g).Fits G :=
    { legal :=
        { legal := fun _ _ ↦ ⟨g.neutral (), Or.inl (cg.ordinary ())⟩
          standard := fun _ _ _ ↦ ⟨_, by
            rw [Tilt.norm_pFlat]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt), rfl⟩
          chamber := fun _ _ ↦ h.dye _ }
      openQ := fun _ _ ↦ Or.inl (cg.ordinary ())
      dividedQ := fun _ _ ↦ Or.inl (cg.ordinary ()) }

lemma Polished.cove (h : Polished s (g.y ()) p) (cg : Cusp g) (j) :
    Cove g (Set.range s.X) (s.t g) (s.G j) j := by
  refine ⟨h.fit cg _, h.slots j, rfl, ⟨h.compact, ?_⟩, fun i _ ↦ Set.mem_range_self _⟩
  rintro _ ⟨i, rfl⟩
  exact h.dye i

private lemma reindex {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y)
    {v : X → S.clock.Color} {u : Y → S.clock.Color} (h : ∀ i, u (e i) = v i) (w : X → ℝ) :
    S.clock.polar u (fun i ↦ w (e.symm i)) = S.clock.polar v w := by
  ext j
  simp only [ClockData.polar, LinearMap.coe_mk, AddHom.coe_mk]
  exact Fintype.sum_equiv e.symm _ _ (by intro i; rw [← h, Equiv.apply_symm_apply])

variable {U : Set S.clock.Color}

lemma of_inventory {cols : ι → S.clock.Color} (hq : 1 < q)
    {X : Type} [Fintype X] (m : X → S.clock.Color)
    (sub : U ⊆ dyes a q) (hue : ∀ i, m i ∈ U)
    (emb : ι ↪ X) (old : ∀ i, m (emb i) = cols i)
    (pitch : ∀ i, S.clock.Pitch m (cols i)) (onto : Function.Surjective (S.clock.polar m))
    (k : X) (pitch_k : S.clock.Pitch m (m k)) :
    ∃ s, Polished s a q ∧ Records s cols ∧ s.z = m k ∧ (∀ i, s.X i ∈ U) ∧
      ∀ j, ∃ e : X ≃ s.G j, e k = s.hub j ∧ ∀ i, s.X (e i) = m i := by
  classical
  let : Nonempty X := ⟨k⟩
  let idx : X ↪ ℕ :=
    (Fintype.equivFin X).toEmbedding.trans ⟨_, Fin.val_injective⟩
  let dec := Function.invFun idx
  let fc (i : Col) := m (dec i.2)
  let c (j : ℕ) (x : X) : Col := (j, idx x)
  let G (j) : Face := Finset.univ.image (c j)
  let e (j : ℕ) : X ≃ G j :=
    { toFun := fun i ↦ ⟨c j i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      invFun := fun i ↦ dec i.val.2
      left_inv := Function.leftInverse_invFun idx.injective
      right_inv := by
        rintro ⟨p, hp⟩
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hp
        exact Subtype.ext (congrArg (c j) (Function.leftInverse_invFun idx.injective x)) }
  have mcol (j i) : fc (e j i) = m i :=
    congrArg m ((e j).left_inv i)
  have slots (j) : (G j).slots = {j} := by
    ext i
    simp [Face.slots, G, Finset.image_image, Function.comp_def, c, eq_comm]
  have repitch (j z) (h : S.clock.Pitch m z) :
      S.clock.Pitch (fun i : G j ↦ fc i) z := by
    obtain ⟨r, hr, pay⟩ := h
    exact ⟨fun i ↦ r ((e j).symm i), fun _ ↦ hr _,
      (reindex (e j) (mcol j) (fun i ↦ r i)).trans pay⟩
  have compact : IsCompact (Set.range fc) :=
    ((Set.finite_range m).subset (by rintro _ ⟨i, rfl⟩; exact Set.mem_range_self _)).isCompact
  refine ⟨⟨fc, G, fun j ↦ e j k, m k⟩, ⟨hq, fun i ↦ sub (hue _), compact, slots,
    fun j ↦ mcol j _, fun j ↦ repitch j _ pitch_k, ?_, ?_⟩, ?_, rfl,
    (fun _ ↦ hue _), fun j ↦ ⟨e j, rfl, mcol j⟩⟩
  · intro j j'
    refine ⟨(e j).symm.trans (e j'), fun i ↦ ?_⟩
    change fc i = fc (e j' ((e j).symm i))
    exact (mcol j' _).symm
  · intro j z
    obtain ⟨w, rfl⟩ := onto z
    exact ⟨_, reindex (e j) (mcol j) w⟩
  · exact ⟨fun j ↦ ⟨emb.trans (e j).toEmbedding, fun i ↦ (mcol _ _).trans (old i)⟩,
      fun _ i ↦ repitch _ _ (pitch i)⟩

lemma polish_at (hq : 1 < q) [Fintype ι] (cols : ι → S.clock.Color)
    (op : IsOpen U) (sub : U ⊆ dyes a q) (hc : ∀ i, cols i ∈ U) {z} (hz : z ∈ U) :
    ∃ s, Polished s a q ∧ Records s cols ∧ s.z = z ∧ (∀ i, s.X i ∈ U) := by
  classical
  let v : Unit ⊕ ι → S.clock.Color := Sum.elim (fun _ ↦ z) cols
  obtain ⟨m, hue, old, pitch, onto⟩ := S.clock.pad_span op v
    (by rintro (_|i); exact hz; exact hc i) (.inl ())
  rw [show z = m (.inl (.inl (.inl ()))) from (old (.inl ())).symm]
  refine Exists.imp (fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) (of_inventory hq m sub hue
    (Function.Embedding.inr.trans (Function.Embedding.inl.trans Function.Embedding.inl))
    (fun i ↦ old (.inr i)) (fun i ↦ pitch (.inr i)) onto _ ?_)
  rw [old]
  exact pitch _

/-- Solver: buy an augmented absolute palette, with no contact speed specified. -/
theorem polish (hq : 1 < q) [Fintype ι] (cols : ι → S.clock.Color)
    (hc : ∀ i, cols i ∈ dyes a q) :
    ∃ s, Polished s a q ∧ Records s cols := by
  obtain ⟨_, hz, -⟩ := (frequently_dyes (a := a) hq).exists
  obtain ⟨s, h, r, -⟩ := polish_at hq cols isOpen_dyes (fun _ h ↦ h) hc hz
  exact ⟨s, h, r⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Slam
