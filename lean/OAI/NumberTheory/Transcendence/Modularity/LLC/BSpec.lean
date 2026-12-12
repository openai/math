module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.BLabel
public import OAI.NumberTheory.Transcendence.Modularity.LLC.BJet
public import OAI.NumberTheory.Transcendence.Modularity.LLC.EDomAW
public import Mathlib.AlgebraicGeometry.Geometrically.Connected


public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

open Arith.Local

lemma Dom.single_K (m) {q : Nat.Primes} {k : GLq q} (hk : k ∈ GLq.K q) :
    Dom m m (GLAd.single q k) :=
  .k _ ((GLAd.single_mem_K _ _).mpr hk)

namespace StrataSpec

class MarkerLaw : Prop where
  links_special {q : Nat.Primes} {m n g} (hg : Scaled m n g)
      {x : (X n).pt (kBar q)} {α β} (hx : Models x α) (hy : Models ((move hg.dom).pt x) β) :
    ∃ φ, Links α β hg φ
  move_of_links_special {q : Nat.Primes} {m n g} {hg : Scaled m n g}
      {x : (X n).pt (kBar q)} {α} {y : (X m).pt (kBar q)} {β}
      (hk : g q ∈ GLq.K q) (hx : Models x α) (hy : Models y β) {φ}
      (hφ : Links α β hg φ) :
    (move hg.dom).pt x = y
  links_unique_special {q : Nat.Primes} {m n g} {hg : Scaled m n g}
      {x : (X n).pt (kBar q)} {α} {y : (X m).pt (kBar q)} {β}
      (hk : g q ∈ GLq.K q) (hx : Models x α) (hy : Models y β) {φ ψ}
      (hφ : Links α β hg φ) (hψ : Links α β hg ψ) :
    φ = ψ

/-- Near-identity special link gives equality on high jets. -/
class HighJet : Prop where
  jetEq_of_links {q : Nat.Primes} {m n g} {hg : Scaled m n g}
      (hm : Safe q m) {N : ℕ} (hp : ¬ q.val ∣ N) (hk : (g q)⁻¹.val = N)
      {x : (X n).pt (kBar q)} {α} (hx : Models x α)
      {φ : α.E.End} (hφ : Links α (α.restrict hg.le) hg φ)
      {s : ℕ} (hc : ∃ δ : α.E.End, φ - N = (q.val ^ (s + m.depth q)) • δ) :
    JetEq (wholeMove q hg.dom) (wholeMove q (Dom.one hg.le)) (wholePt x) s

class StableLaw : Prop where
  stable (q) : Stable q
  ss_models {q : Nat.Primes} {m} {x : (X m).pt (kBar q)} {α} (hx : Models x α) :
    isSS x ↔ ∀ P : α.E.Pt, (q : ℕ) • P = 0 → P = 0
  ss_K {q : Nat.Primes} {m} (hm : Safe q m)
      {k : GLq q} (hk : k ∈ GLq.K q) (x : SS q m) :
    x.move (Dom.single_K m hk) = x

/-- Regularity and smoothness. Includes an auxiliary bound up to conjugacy
on cusp stabilizers from the cusp analysis. -/
class GoodLaw : Prop where
  regular_whole {q m} (hm : Safe q m) (x : whole q m) :
    IsRegularLocalRing ((whole q m).Os x)
  smooth_whole {q m} (hm : Safe q m) {x : whole q m}
      (hx : m.depth q = 0 ∨ x ∉ wholeSS q m) :
    (Fiber.xmap (UR q) (volume m)).SmoothAt x
  cusp_bound {q m} (hm : Safe q m) {x : (X m).pt (kBar q)}
      (hx : x.support ∉ Y m) :
    ∃ k : GLq.K q, ∀ t : GLq.K q, (move (Dom.single_K m t.property)).pt x = x →
      k.val⁻¹ * t.val * k.val ∈ GLq.K1 q (m.depth q)

/-- Ordinary behavior. -/
class LabelLaw : Prop where
  isLabel {q m} (hm : Safe q m) : IsLabel ((ordinary q m).domRestrict label)
  lab_map {q m} (x : (X m).pt (kBar q)) (σ : kBar q →+* kBar q) :
    lab (x.map σ) = lab x
  lab_move {q m n g} (hm : Safe q m) (hg : Dom m n g) (hk : g q ∈ GLq.K q)
      {x : (X n).pt (kBar q)} (hx : ¬ isSS x) :
    lab ((move hg).pt x) =
      (⟨g q,hk⟩ : GLq.K q)⁻¹ • OL.reduce (Lvl.depth_mono q hg.le) (lab x)
  fixed_of_first {q m} (hm : Safe q m) {k : GLq q} (hk : k ∈ GLq.K q)
      {x : (X m).pt (kBar q)} (hx : ¬ isSS x) (hl : lab x = 1) :
    (move (Dom.single_K m hk)).pt x = x ↔ k ∈ GLq.K1 q (m.depth q)

/-- q-isogeny behavior. Frobenius statement includes the SS case
(because we extend the label by 1 there). -/
class ALaw : Prop where
  frob_move_a {q m n} (hm : Safe q m) (e : m ≤ n) (hd : m.depth q < n.depth q)
      {x : (X n).pt (kBar q)} (hl : OL.reduce (Nat.succ_le_of_lt hd) (lab x) = 1) :
    (move (Scaled.single_a e hd).dom).pt x =
      ((move (Dom.one e)).pt x).map (frobenius (kBar q) q)
  lab_move_a {q m n} (hm : Safe q m) (e : m ≤ n) (hd : m.depth q < n.depth q)
      (hd₀ : m.depth q ≠ 0) (x : (X n).pt (kBar q)) :
    lab ((move (Scaled.single_a e hd).dom).pt x) = 1 ↔
      OL.reduce (Nat.succ_le_of_lt hd) (lab x) = 1
  frob_move_fricke {q m n} (hm : Safe q m) (e : m ≤ n) (hd : m.depth q < n.depth q)
      (x : SS q n) :
    x.move (Scaled.single_fricke e hd).dom =
      (x.move (Dom.one e)).map (frobenius (kBar q) q)
  lab_move_fricke {q m n} (hm : Safe q m) (e : m ≤ n) (hd : m.depth q < n.depth q)
      (he : m.depth q = 1) {x : (X n).pt (kBar q)} (hx : ¬ isSS x) :
    lab ((move (Scaled.single_fricke e hd).dom).pt x) = 1 ↔
      lab ((move (Dom.one e)).pt x) ≠ 1

class VolumeGC : Prop where
  gc_volume (m) : GeometricallyConnected (volume m)

end StrataSpec

open StrataSpec

/-- Special fiber geometry. -/
class Strata : Prop extends MarkerLaw, HighJet, StableLaw, GoodLaw, LabelLaw, ALaw, VolumeGC

theorem Strata.assemblyStep [MarkerLaw] [HighJet] [StableLaw] [GoodLaw]
    [LabelLaw] [ALaw] [VolumeGC] : Strata := {}

export MarkerLaw (links_special move_of_links_special links_unique_special)
export HighJet (jetEq_of_links)
export StableLaw (ss_models ss_K)
export GoodLaw (regular_whole smooth_whole)
export LabelLaw (isLabel lab_map lab_move fixed_of_first)
export ALaw (frob_move_a lab_move_a frob_move_fricke lab_move_fricke)
export VolumeGC (gc_volume)

/-! ### Derived laws -/

variable {q : Nat.Primes} {m n : Lvl} {g : GLAd}

lemma Models.safe {x : (X m).pt (kBar q)} {α} (hx : Models x α) : Safe q m :=
  Lvl.good_kBar.mp hx.good

lemma Models.move_iff_special [MarkerLaw] (hg : Scaled m n g) (hk : g q ∈ GLq.K q)
    {x : (X n).pt (kBar q)} {y : (X m).pt (kBar q)} {α β}
    (hx : Models x α) (hy : Models y β) :
    (move hg.dom).pt x = y ↔ ∃ φ, Links α β hg φ :=
  ⟨by rintro rfl; exact links_special hg hx hy,
    fun ⟨_,h⟩ => move_of_links_special hk hx hy h⟩

lemma Models.existsUnique_links_special [MarkerLaw] (hg : Scaled m n g) (hk : g q ∈ GLq.K q)
    {x : (X n).pt (kBar q)} {α β}
    (hx : Models x α) (hy : Models ((move hg.dom).pt x) β) :
    ∃! φ, Links α β hg φ :=
  let ⟨φ,hφ⟩ := links_special hg hx hy
  ⟨φ,hφ,fun _ hψ => links_unique_special hk hx hy hψ hφ⟩

lemma isSS_iff [StableLaw] (x : (X m).pt (kBar q)) :
    isSS x ↔ AtSS x :=
  and_iff_right (StableLaw.stable q)

lemma isSS.interior {x : (X m).pt (kBar q)} (hx : isSS x) :
    x.support ∈ Y m := by
  obtain ⟨E,hE,_⟩ := hx.2
  exact (POne.support_mem ((jm m).pt x)).mpr ⟨_,hE⟩

lemma SS.models (hm : Safe q m) (x : SS q m) : ∃ α, Models x.pt α :=
  Models.exists_of_interior hm.good_kBar x.property.interior

lemma fixed_of_first_or_ss [StableLaw] [LabelLaw] (hm : Safe q m)
    {k : GLq q} (hk : k ∈ GLq.K1 q (m.depth q))
    {x : (X m).pt (kBar q)} (hl : lab x = 1) :
    (move (Dom.single_K m (GLq.K1_le _ _ hk))).pt x = x := by
  by_cases hx : isSS x
  · exact congrArg SS.pt (ss_K hm (GLq.K1_le _ _ hk) ⟨x,hx⟩)
  · exact (fixed_of_first hm (GLq.K1_le _ _ hk) hx hl).mpr hk

namespace Fiber

variable {X : Scheme.{0}} {k : Type} [Field k] [IsAlgClosed k]
    [LocallyOfFiniteType (toZ X)] {S : Set (Fiber X k)}

lemma of_ofPt (hs : IsOpen S) (P : S → Prop)
    (hc : IsClosed {x | P x})
    (h : ∀ x hx, P ⟨ofPt x,hx⟩) :
    ∀ x, P x := by
  intro x
  by_contra hn
  obtain ⟨u, y, hy, he⟩ := exists_ofPt_mem (Z := Subtype.val '' {x | P x}ᶜ) ⟨x,x,hn,rfl⟩
    (hs.isOpenMap_subtype_val _ hc.isOpen_compl).isLocallyClosed
  rcases y with ⟨_,hy'⟩
  cases he.symm
  exact hy (h u hy')

lemma lc_of_ofPt {A : Type*} (hs : IsOpen S)
    {f : S → A} (hf : IsLocallyConstant f) (P : A → Prop)
    (h : ∀ x hx, P (f ⟨ofPt x,hx⟩)) :
    ∀ x, P (f x) :=
  of_ofPt hs _ (isOpen_compl_iff.mp (hf {a | ¬ P a})) h

end Fiber

lemma lc_label_comp {S : Type*} [TopologicalSpace S] (f : S → special q m)
    (hf : Continuous f) (ho : ∀ x, f x ∈ ordinary q m) :
    IsLocallyConstant (fun x => label (f x)) :=
  (label_locallyConstant q m).comp_continuous (hf.subtype_mk ho)

@[simp] lemma specialMove_mem_ordinary (hg : Dom m n g) (x : special q n) :
    specialMove q hg x ∈ ordinary q m ↔ x ∈ ordinary q n := by
  rw [← Set.mem_preimage, specialMove_preimage_ordinary]

@[simp] lemma specialMove_mem_ss (hg : Dom m n g) (x : special q n) :
    specialMove q hg x ∈ ss q m ↔ x ∈ ss q n := by
  rw [← Set.mem_preimage, specialMove_preimage_ss]

lemma lc_label_move (hg : Dom m n g) :
    IsLocallyConstant (fun x : ordinary q n => label (specialMove q hg x)) :=
  lc_label_comp _ ((specialMove q hg).continuous.comp continuous_subtype_val)
    fun x => (specialMove_mem_ordinary ..).mpr x.property

section
variable [LabelLaw]

lemma Models.lab_iff {x : (X m).pt (kBar q)} {α} (hx : Models x α)
    (ho : ¬ isSS x) (k : GLq.K q) :
    lab x = k • (1 : OL q (m.depth q)) ↔ α.col (OL.col0 k) = 0 :=
  (isLabel hx.safe).col hx ((ofPt_mem_ordinary _).mpr ho) k

lemma label_move (hm : Safe q m) (hg : Dom m n g) (hk : g q ∈ GLq.K q)
    {x : special q n} (hx : x ∈ ordinary q n) :
    label (specialMove q hg x) =
      (⟨g q,hk⟩ : GLq.K q)⁻¹ • OL.reduce (Lvl.depth_mono q hg.le) (label x) := by
  refine Fiber.lc_of_ofPt (isOpen_ordinary ..)
    ((lc_label_move hg).prodMk (label_locallyConstant q n))
    (fun p => p.1 = (⟨g q,hk⟩ : GLq.K q)⁻¹ • OL.reduce (Lvl.depth_mono q hg.le) p.2)
    ?_ ⟨x,hx⟩
  intro y hy
  simpa only [Set.domRestrict_apply, specialMove_ofPt, label_ofPt] using
    lab_move hm hg hk ((ofPt_mem_ordinary y).mp hy)

lemma label_move_of_one (hm : Safe q m) (hg : Dom m n g) (he : g q = 1)
    (x : special q n) :
    label (specialMove q hg x) = OL.reduce (Lvl.depth_mono q hg.le) (label x) := by
  by_cases hx : x ∈ ss q n
  · rw [label_of_ss ((specialMove_mem_ss ..).mpr hx), label_of_ss hx, OL.reduce_one]
  · have hk : g q ∈ GLq.K q := he.symm ▸ one_mem _
    rw [label_move hm hg hk hx, show (⟨_,hk⟩ : GLq.K q) = 1 from Subtype.ext he,
      inv_one, one_smul]

lemma lab_move_of_one (hm : Safe q m) (hg : Dom m n g) (he : g q = 1)
    (x : (X n).pt (kBar q)) :
    lab ((move hg).pt x) = OL.reduce (Lvl.depth_mono q hg.le) (lab x) := by
  simpa only [specialMove_ofPt, label_ofPt] using label_move_of_one hm hg he (Fiber.ofPt x)

lemma label_move_K (hm : Safe q m) (k : GLq.K q)
    {x : special q m} (hx : x ∈ ordinary q m) :
    label (specialMove q (Dom.single_K m k.property) x) = k⁻¹ • label x := by
  have e : GLAd.single q k.val q = k.val := by simp [GLAd.single]
  have hk : GLAd.single q k.val q ∈ GLq.K q := e.symm ▸ k.property
  rw [label_move hm _ hk hx, OL.reduce_refl,
    show (⟨_,hk⟩ : GLq.K q) = k from Subtype.ext e]

lemma lab_move_K (hm : Safe q m) (k : GLq.K q)
    {x : (X m).pt (kBar q)} (hx : ¬ isSS x) :
    lab ((move (Dom.single_K m k.property)).pt x) = k⁻¹ • lab x := by
  simpa only [specialMove_ofPt, label_ofPt] using
    label_move_K hm k ((ofPt_mem_ordinary _).mpr hx)

lemma label_gal (σ : GQp q) (x : special q m) :
    label (Fiber.gal _ _ σ x) = label x := by
  by_cases hx : x ∈ ss q m
  · rw [label_of_ss (by rw [← Set.mem_preimage, gal_preimage_ss]; exact hx), label_of_ss hx]
  · have hl : IsLocallyConstant (fun y : ordinary q m =>
        label (Fiber.gal (X m) (kBar q) σ y)) :=
      lc_label_comp _ ((Fiber.gal (X m) (kBar q) σ).continuous.comp continuous_subtype_val)
        fun y => by rw [← Set.mem_preimage, gal_preimage_ordinary]; exact y.property
    refine Fiber.lc_of_ofPt (isOpen_ordinary ..) (hl.prodMk (label_locallyConstant q m))
      (fun p => p.1 = p.2) ?_ ⟨x,hx⟩
    intro y hy
    simp only [Set.domRestrict_apply, Fiber.gal_ofPt, label_ofPt, lab_map]

end

section
variable [ALaw]

lemma label_move_a (hm : Safe q m) (e : m ≤ n) (hd : m.depth q < n.depth q)
    (hd₀ : m.depth q ≠ 0) (x : special q n) :
    label (specialMove q (Scaled.single_a e hd).dom x) = 1 ↔
      OL.reduce (Nat.succ_le_of_lt hd) (label x) = 1 := by
  by_cases hx : x ∈ ss q n
  · rw [label_of_ss ((specialMove_mem_ss ..).mpr hx), label_of_ss hx, OL.reduce_one]
    simp
  · refine Fiber.lc_of_ofPt (isOpen_ordinary ..)
      ((lc_label_move (Scaled.single_a e hd).dom).prodMk (label_locallyConstant q n))
      (fun p => p.1 = 1 ↔ OL.reduce (Nat.succ_le_of_lt hd) p.2 = 1) ?_ ⟨x,hx⟩
    intro y hy
    simpa only [Set.domRestrict_apply, specialMove_ofPt, label_ofPt] using
      lab_move_a hm e hd hd₀ y

lemma label_move_fricke (hm : Safe q m) (e : m ≤ n) (hd : m.depth q < n.depth q)
    (he : m.depth q = 1) {x : special q n} (hx : x ∈ ordinary q n) :
    label (specialMove q (Scaled.single_fricke e hd).dom x) = 1 ↔
      label (specialMove q (Dom.one e) x) ≠ 1 := by
  refine Fiber.lc_of_ofPt (isOpen_ordinary ..)
    ((lc_label_move (q := q) (Scaled.single_fricke e hd).dom).prodMk (lc_label_move (Dom.one e)))
    (fun p => p.1 = 1 ↔ p.2 ≠ 1) ?_ ⟨x,hx⟩
  intro y hy
  simpa only [specialMove_ofPt, label_ofPt] using
    lab_move_fricke hm e hd he ((ofPt_mem_ordinary y).mp hy)

end

end OAI.NumberTheory.Transcendence.Modularity.LLC
