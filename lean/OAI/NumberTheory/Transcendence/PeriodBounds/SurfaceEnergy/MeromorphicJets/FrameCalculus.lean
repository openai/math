module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.Coordinates

/-!
# Holomorphic frame calculus and operations on lines

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

namespace Line
variable {L M : Line S} {f g h s t e : S → ℂ} {x : S} {z : ℂ}

lemma near (L : Line S) (x : S) : ∀ᶠ y in 𝓝 x, y ∈ L.domain x :=
  (L.isOpen x).eventually_mem (L.mem x)

lemma nz (L : Line S) (x : S) : L.basis x x ≠ 0 := L.ne _ _ (L.mem x)

lemma ev_ne (L : Line S) (x : S) : ∀ᶠ y in 𝓝 x, L.basis x y ≠ 0 :=
  (L.near x).mono fun _ hy => L.ne _ _ hy

lemma Regular.congr (hs : L.Regular s x) (h : s =ᶠ[𝓝 x] t) : L.Regular t x :=
  hol_congr hs (h.div (EventuallyEq.refl ..))

lemma regular_zero : L.Regular 0 x := by
  rw [Regular, div_eq_mul_inv, zero_mul]
  exact hol_const

lemma Regular.add (hs : L.Regular s x) (ht : L.Regular t x) : L.Regular (s + t) x := by
  unfold Regular at *
  simpa only [div_eq_mul_inv, add_mul] using hs.add ht

lemma Regular.sub (hs : L.Regular s x) (ht : L.Regular t x) : L.Regular (s - t) x := by
  unfold Regular at *
  simpa only [div_eq_mul_inv, sub_mul] using! hs.sub ht

lemma Regular.neg (hs : L.Regular s x) : L.Regular (-s) x := by
  rw [← zero_sub]
  exact regular_zero.sub hs

lemma Regular.mul (hs : L.Regular s x) (hf : HolAt f x) : L.Regular (f * s) x := by
  unfold Regular at *
  rw [mul_div_assoc]
  exact hf.mul hs

lemma Regular.smul (hs : L.Regular s x) (a : ℂ) : L.Regular (a • s) x :=
  hs.mul hol_const

lemma Regular.ratio (hs : L.Regular s x) (he : L.Frame e x) : HolAt (s / e) x := by
  obtain ⟨he',hn⟩ := he
  unfold Regular at *
  refine hol_congr (hs.div₀ he' (div_ne_zero hn (L.nz x))) ?_
  exact (L.ev_ne x).mono fun _ hy => div_div_div_cancel_right₀ hy ..

lemma Frame.congr (he : L.Frame e x) (h : e =ᶠ[𝓝 x] t) : L.Frame t x :=
  ⟨he.1.congr h, h.eq_of_nhds ▸ he.2⟩

lemma Frame.mul (he : L.Frame e x) (hf : HolAt f x) (hn : f x ≠ 0) :
    L.Frame (f * e) x :=
  ⟨he.1.mul hf, mul_ne_zero hn he.2⟩

lemma Frame.ev_ne (he : L.Frame e x) : ∀ᶠ y in 𝓝 x, e y ≠ 0 :=
  have h : HolAt (e / L.basis x) x := he.1
  (h.continuousAt.eventually_ne (div_ne_zero he.2 (L.nz x))).mono fun _ hy =>
    (div_ne_zero_iff.mp hy).1

lemma Frame.reg_iff (he : L.Frame e x) : L.Regular s x ↔ HolAt (s / e) x :=
  ⟨(·.ratio he), fun h =>
    (he.1.mul h).congr (he.ev_ne.mono fun _ hy => div_mul_cancel₀ _ hy)⟩

lemma Frame.read (c : Tile S) (hz : z ∈ c.source) (he : L.Frame e (c z)) :
    L.Regular s (c z) ↔ AnalyticAt ℂ ((s / e) ∘ c) z :=
  he.reg_iff.trans (read_hol c hz)

lemma basis_frame (L : Line S) {y : S} (h : x ∈ L.domain y) : L.Frame (L.basis y) x :=
  ⟨L.change y x x ⟨h, L.mem x⟩, L.ne _ _ h⟩

lemma here (L : Line S) (x : S) : L.Frame (L.basis x) x :=
  L.basis_frame (L.mem x)

/-- Space of global holomorphic sections. -/
def globals (L : Line S) : Submodule ℂ (S → ℂ) where
  carrier := {s | ∀ x, L.Regular s x}
  zero_mem' _ := regular_zero
  add_mem' hs ht x := (hs x).add (ht x)
  smul_mem' a _ hs x := (hs x).smul a

lemma mem_globals : s ∈ L.globals ↔ ∀ x, L.Regular s x := Iff.rfl

lemma regular_sum {ι : Type*} {u : ι → S → ℂ} {a : Finset ι}
    (h : ∀ i ∈ a, L.Regular (u i) x) : L.Regular (∑ i ∈ a, u i) x :=
  Finset.sum_induction _ (fun t => L.Regular t x) (fun _ _ => Regular.add) regular_zero h

/-! ### Basic operations -/

/-- Trivial holomorphic line. -/
def bare (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] : Line S where
  domain _ := univ
  basis _ := 1
  mem _ := mem_univ _
  isOpen _ := isOpen_univ
  ne _ _ _ := one_ne_zero
  change _ _ _ _ := hol_const (a := 1 / 1)

lemma bare_frame : (bare S).Frame 1 x := (bare S).here x

lemma bare_reg : (bare S).Regular s x ↔ HolAt s x := by
  rw [bare_frame.reg_iff, div_one]

/-- Inverse line. -/
def inverse (L : Line S) : Line S where
  domain := L.domain
  basis x := (L.basis x)⁻¹
  mem := L.mem
  isOpen := L.isOpen
  ne _ _ h := inv_ne_zero (L.ne _ _ h)
  change x y z hz := by
    rw [inv_div_inv]
    exact L.change y x z ⟨hz.2,hz.1⟩

lemma Frame.inverse (he : L.Frame e x) : L.inverse.Frame e⁻¹ x := by
  refine ⟨?_,inv_ne_zero he.2⟩
  change HolAt (e⁻¹ / (L.basis x)⁻¹) x
  rw [inv_div_inv]
  exact (L.here x).1.ratio he

/-- Tensor product. -/
def tensor (L M : Line S) : Line S where
  domain x := L.domain x ∩ M.domain x
  basis x := L.basis x * M.basis x
  mem x := ⟨L.mem x, M.mem x⟩
  isOpen x := (L.isOpen x).inter (M.isOpen x)
  ne _ _ h := mul_ne_zero (L.ne _ _ h.1) (M.ne _ _ h.2)
  change x y z h := by
    rw [← div_mul_div_comm]
    exact (L.change x y z ⟨h.1.1,h.2.1⟩).mul (M.change x y z ⟨h.1.2,h.2.2⟩)

lemma Regular.tensor (hs : L.Regular s x) (ht : M.Regular t x) :
    (L.tensor M).Regular (s * t) x := by
  change HolAt (_ / (L.basis x * M.basis x)) x
  rw [← div_mul_div_comm]
  exact ContMDiffAt.mul hs ht

lemma Frame.tensor (hs : L.Frame s x) (ht : M.Frame t x) :
    (L.tensor M).Frame (s * t) x :=
  ⟨hs.1.tensor ht.1, mul_ne_zero hs.2 ht.2⟩

variable [IsSurface S]

lemma Regular.eventually (hs : L.Regular s x) : ∀ᶠ y in 𝓝 x, L.Regular s y := by
  filter_upwards [hol_ev hs, L.near x] using fun _ h hy =>
    (L.basis_frame hy).reg_iff.mpr h

lemma Frame.eventually (he : L.Frame e x) : ∀ᶠ y in 𝓝 x, L.Frame e y :=
  he.1.eventually.and he.ev_ne

/-! ### Canonical line, Serre dual -/

/-- The line of differentials. -/
def K (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] : Line S where
  domain x := (Tile.here x).target
  basis x := dh (Tile.here x).symm
  mem x := Tile.mem_here x
  isOpen x := (Tile.here x).open_target
  ne _ _ h := (coords _ h).dh_ne
  change _ _ _ h := hol_dh_ratio (Tile.hol_symm _ h.1) (coords _ h.2)

lemma reg_dh (hf : HolAt f x) : (K S).Regular (dh f) x :=
  hol_dh_ratio hf (coords _ (Tile.mem_here x))

lemma frame_dh (hh : Coord h x) : (K S).Frame (dh h) x :=
  ⟨reg_dh hh.1, hh.dh_ne⟩

lemma oneForm_iff : OneForm s ↔ s ∈ (K S).globals :=
  ⟨fun h x => h _ x (coords _ (Tile.mem_here x)), fun h _ x hx => (h x).ratio (frame_dh hx)⟩

/-- Dualizing line to L for Serre duality. -/
def dual (L : Line S) : Line S := (K S).tensor L.inverse

lemma duality (L : Line S) : L.Dual L.dual := by
  intro _ _ _ he hh
  rw [div_eq_mul_inv]
  exact (frame_dh hh).tensor he.inverse

lemma Frame.dual (he : L.Frame e x) (hh : Coord h x) : L.dual.Frame (dh h / e) x :=
  L.duality _ _ _ he hh

lemma Dual.reg_iff (d : L.Dual M) (he : L.Frame e x) :
    M.Regular t x ↔ (K S).Regular (t * e) x := by
  have hc := coords _ (Tile.mem_here x)
  rw [(d _ _ _ he hc).reg_iff, (frame_dh hc).reg_iff, div_div_eq_mul_div]

lemma Dual.pair (d : L.Dual M) (hs : L.Regular s x) (ht : M.Regular t x) :
    (K S).Regular (t * s) x := by
  refine (((d.reg_iff (L.here x)).mp ht).mul (hs.ratio (L.here x))).congr ?_
  filter_upwards [L.ev_ne x] with y hy
  simp only [Pi.mul_apply, Pi.div_apply]
  field_simp

omit [IsSurface S] in
lemma Dual.symm (d : L.Dual M) : M.Dual L := by
  intro e h x he hh
  have hf := d _ _ _ (L.here x) hh
  have hn : dh h x ≠ 0 := (div_ne_zero_iff.mp hf.2).1
  exact ⟨(L.here x).reg_iff.mpr (by rw [div_right_comm]; exact hf.1.ratio he),
    div_ne_zero hn he.2⟩

end Line

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
