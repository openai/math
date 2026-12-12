module

public import OAI.NumberTheory.Vojta.Comparison.Counting
public import OAI.NumberTheory.Vojta.Comparison.Archimedean
import OAI.NumberTheory.Vojta.Geometry.Height.Formula
import OAI.NumberTheory.Vojta.Geometry.Scheme.Separated
import OAI.NumberTheory.Vojta.Geometry.Comparison.TensorProduct
import OAI.NumberTheory.Vojta.Geometry.Height.HeightAndCounting

/-! # Local orders in stalk coordinates

The generic-fibre identification for a model determines a scalar for every
choice of stalk coordinates. Its value at a frame compares the two orders,
and generates the model lattice over the completed valuation ring.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Comparison

open Geometry (heightCertificate cvHeights lineMeaning LineModel)
open Geometry.Bridge (sheaf)

variable {k : Type} [Field k] {X : Scheme.{0}} {π : X ⟶ sp k} {L : X.Line} {M : X.Modules}

/-- Represent the line bundles and the generic-fibre isomorphism. -/
structure Chart (m : Model π M) (e : M ≅ sheaf L) where
  extension : m.Y.Line
  present : m.ext ≅ sheaf extension
  unit : X.Rawˣ
  regular : (L / m.j.lineMap extension).Reg unit.val
  restrict {U : m.Y.Opens} (s : Γ(m.ext, U)) (x : X) (hx : m.j x ∈ U) :
    raw e (restrictSection m s) x = unit.val x * m.j.rawMap (raw present s) x

lemma chart_coord (m : Model π M) (e : M ≅ sheaf L) (b : StalkCoordinates m.ext) :
    ∃ c : Chart m e, coord c.present = b := by
  obtain ⟨N, d, rfl⟩ := present_coords m.line b
  obtain ⟨p, hp⟩ := lineMeaning.pullback m.j N
  let A := Scheme.Modules.pullbackPushforwardAdjunction m.j
  let i := (Scheme.Modules.pullback m.j).mapIso d ≪≫ p
  let t := i.symm ≪≫ m.ident ≪≫ e
  obtain ⟨u, hu, ht⟩ := lineMeaning.to_unit _ _ t
  refine ⟨⟨N, d, u, hu, ?_⟩, rfl⟩
  intro U s x hx
  let s' : Γ(sheaf (m.j.lineMap N), m.j ⁻¹ᵁ U) :=
    (A.homEquiv _ _ p.hom).app U (d.hom.app U s)
  have hs : e.hom.app _ (restrictSection m s) = t.hom.app _ s' := by
    have h : m.ident.hom ≫ e.hom =
        (Scheme.Modules.pullback m.j).map d.hom ≫ p.hom ≫ t.hom := by
      rw [← Category.assoc]
      exact (i.hom_inv_id_assoc _).symm
    have h' := congrArg (A.homEquiv _ _) h
    rw [A.homEquiv_naturality_right, A.homEquiv_naturality_left, A.homEquiv_naturality_right] at h'
    exact congrArg (fun f => f.app U s) h'
  erw [raw_eval _ _ x hx, hs, eval_mul t u ht, Scheme.Hom.rawMap_apply, raw_eval d _ _ hx]
  exact congrArg (u.val x * ·) (hp U _ _ hx)

lemma chart (m : Model π M) (e : M ≅ sheaf L) : Nonempty (Chart m e) := by
  obtain ⟨b⟩ := (lineFacts _).coords _ m.line
  obtain ⟨c, _⟩ := chart_coord m e b
  exact ⟨c⟩

variable {m : Model π M} {e : M ≅ sheaf L}
variable {F : Type} [Field F]

abbrev Chart.rep (c : Chart m e) : LineModel π L :=
  ⟨_, _, m.proper, _, m.genericFibre, c.extension, c.unit, c.regular⟩

lemma Chart.value (c : Chart m e)
    (x : X.pt F) {U : m.Y.Opens} (s : Γ(m.ext, U)) (hx : m.j x.support ∈ U) :
    OAI.NumberTheory.Vojta.value (coord e) (restrictSection m s) x.hom hx =
      x.eval c.unit * (m.j.pt x).eval (raw c.present s) := by
  refine (value_eq e (restrictSection m s) x hx).trans ?_
  rw [Scheme.pt.eval_pt, ← map_mul]
  exact x.eval_congr (c.restrict s _ hx)

variable [NumberField k]

lemma strict_model [IsIntegral X] (π : X ⟶ sp k) [IsProper π] (h : IsLine M) :
    ∃ m : Model π M, IsIntegral m.Y ∧ Flat m.base := by
  obtain ⟨L, ⟨e⟩⟩ := isLine_iff_exists_representation.mp h
  obtain ⟨m, hi, hf⟩ := heightCertificate.strict_model π L
  obtain ⟨p, _⟩ := lineMeaning.pullback m.j m.line
  obtain ⟨t, _⟩ := lineMeaning.from_unit _ _ _ m.regular
  exact ⟨⟨_, _, m.proper, _, m.pb, _, (represents_sheaf m.line).line, p ≪≫ t ≪≫ e.symm⟩, hi, hf⟩

variable [NumberField F]

lemma uniformizer (w : Primes F) : ∃ x, valV w x = WithZero.exp (-1) := by
  obtain ⟨a, ha⟩ := w.valuation_surjective F (WithZero.exp (-1))
  exact ⟨_, (w.valuedAdicCompletion_eq_valuation' a).trans ha⟩

lemma unit_iff (w : Primes F) (t : Ov w) :
    IsUnit t ↔ valV w (t : Kv w) = 1 := by
  have h : (valV w).Integers (Ov w) := Valuation.integer.integers _
  exact h.isUnit_iff_valuation_eq_one

/-- Base change of the model point to the completed DVR.
We use this to transfer the formula for order in a frame to the
completed setting. -/
private lemma completion (q : LineModel π L) (x : X.pt F) (w : Primes F) :
    let P := fun y : q.Y.pt (Ov w) =>
      y.map (Ov w).subtype = q.j.pt (x.map (algebraMap F (Kv w)))
    (∃! y, P y) ∧ ∀ y, P y → y.support = (q.extPt x w).support := by
  intro P
  let i := algebraMap F (Kv w)
  have val : ∀ b, valV w (i b) = w.valuation F b := w.valuedAdicCompletion_eq_valuation'
  let r := (i.comp (dvr w).subtype).codRestrict (Ov w)
    (fun a => (val _).trans_le a.property)
  have : IsLocalHom r := by
    have h : (w.valuation F).Integers (dvr w) := Valuation.integer.integers _
    constructor
    intro a ha
    exact (h.isUnit_iff_valuation_eq_one).mpr
      ((val _).symm.trans ((unit_iff w (r a)).mp ha))
  have hy : P ((q.extPt x w).map r) := by
    unfold P
    rw [Scheme.pt.pt_map, ← q.extPt_map, Scheme.pt.map_map, Scheme.pt.map_map]
    rfl
  have := Geometry.sep_of_sep q.base
  have eq (y) (e : P y) : y = (q.extPt x w).map r :=
    Geometry.pt_unique _ Subtype.val_injective (e.trans hy.symm)
  exact ⟨⟨_, hy, eq⟩, fun y h => by rw [eq y h, Scheme.pt.support_map]⟩

/-- Compute order using any frame at the reduction over the completed valuation ring. -/
private lemma value_frame (q : LineModel π L) (x : X.pt F) (w : Primes F)
    {y : q.Y.pt (Ov w)}
    (hy : y.map (Ov w).subtype = q.j.pt (x.map (algebraMap F (Kv w))))
    {u : q.Y.Rawˣ} (hu : q.line.RegAt y.support u.val)
    (a : F) (ha : a ≠ 0) :
    valV w (algebraMap F (Kv w) (a / (x.eval q.iso * (q.j.pt x).eval u))) =
      WithZero.exp (-q.ord x w a) := by
  rw [(completion q x w).2 y hy] at hu
  exact (w.valuedAdicCompletion_eq_valuation' _).trans
    (q.ord_any_frame x w ha hu (Pi.isUnit_iff.mp u.isUnit _))

variable [Algebra k F]

omit [NumberField k] in
/-- Adjust the parenthesization in the definition of Extends. -/
lemma extends_iff (x : Pt π F) (w : Primes F)
    (y : m.Y.pt (Ov w)) :
    Extends m x w y.hom ↔
      y.map (Ov w).subtype = m.j.pt ((schemePoint x).map (algebraMap F (Kv w))) := by
  unfold Extends
  rw [← Category.assoc]
  exact ⟨fun h => Scheme.pt.ext h, congrArg Scheme.pt.hom⟩

lemma Chart.extends_one (c : Chart m e) (x : Pt π F) (w : Primes F) :
    ∃! y, Extends m x w y := by
  obtain ⟨y, hy, h⟩ := (completion c.rep (schemePoint x) w).1
  exact ⟨y.hom, (extends_iff ..).mpr hy,
    fun z hz => congrArg Scheme.pt.hom (h ⟨z⟩ ((extends_iff ..).mp hz))⟩

open OAI.NumberTheory.Transcendence.LineBundle

/-- A frame specializing to the chosen basis; hence generization acts on
any regular section's coordinate by applying the ring map and multiplying
by the frame's value at the generization. -/
private lemma generic_value (L : X.Line)
    {R T : Type} [CommRing R] [CommRing T] [IsLocalRing R] [IsLocalRing T]
    (y : X.pt R) (i : R →+* T) :
    ∃ u : X.Rawˣ, L.RegAt y.support u.val ∧
      ∀ s : X.Raw, L.RegAt y.support s →
        (y.map i).eval u * i (y.eval s) = (y.map i).eval s := by
  obtain ⟨t, ht, e⟩ : ∃ t : X.Raw, L.RegAt y.support t ∧ t y.support = 1 :=
    L.sheets.exists_regAt (x := y.support) _
  have htu : IsUnit (t y.support) := e.symm ▸ isUnit_one
  let u : X.Rawˣ := unitize t
  have hu : L.RegAt y.support u.val := ht.unitize htu
  have e' : y.eval u = 1 := by rw [Scheme.pt.eval_def, unitize_apply htu, e, map_one]
  refine ⟨u, hu, fun s hs => ?_⟩
  let r := u⁻¹.val * s
  have eq : u.val * r = s := Units.mul_inv_cancel_left u s
  rw [← eq, map_mul, e', one_mul, ← y.eval_map_of_reg i r (hu.frame_iff'.mp hs), ← map_mul]

/-- Comparison scalar giving both lattice and order. -/
private lemma comparison (c : Chart m e) (x : Pt π F) (w : Primes F)
    (y : m.Y.pt (Ov w)) (hy : Extends m x w y.hom) :
    ∃ z : Kv w, z ≠ 0 ∧
      (∀ U (h : y.support ∈ U) (s : Γ(m.ext, U)), ∃ hx,
        z * (value (coord c.present) s y.hom h : Ov w) =
        algebraMap F (Kv w) (value (coord e) (restrictSection m s) x.val hx)) ∧
      ∀ a : F, a ≠ 0 → valV w (algebraMap F (Kv w) a / z) =
        WithZero.exp (-c.rep.ord (schemePoint x) w a) := by
  rw [extends_iff] at hy
  obtain ⟨u, hu, hu'⟩ := generic_value c.extension y (Ov w).subtype
  let ι := algebraMap F (Kv w)
  refine ⟨ι ((schemePoint x).eval c.unit * (m.j.pt (schemePoint x)).eval u),
    (((c.unit.isUnit.map _).mul (u.isUnit.map _)).map ι).ne_zero, ?_, ?_⟩
  · rw [Scheme.pt.pt_map] at hy
    intro U h s
    have hx := (y.specializes_support_map (Ov w).subtype).mem_open U.isOpen h
    rw [hy, Scheme.pt.support_map] at hx
    refine ⟨hx, ?_⟩
    change ι _ * _ = ι (value _ _ (schemePoint x).hom _)
    have hs := hu' _ (raw_regOn c.present s h)
    rw [hy, Scheme.pt.eval_map, Scheme.pt.eval_map] at hs
    rw [c.value (schemePoint x) s hx, value_eq c.present s y h, map_mul, map_mul, mul_assoc]
    exact congrArg (_ * ·) hs
  · intro a ha
    rw [← map_div₀]
    exact value_frame c.rep (schemePoint x) w hy hu a ha

lemma Chart.isOrder (c : Chart m e) (x : Pt π F) (a : F) (ha : a ≠ 0) (w : Primes F) :
    IsOrder m (coord e) x w a (c.rep.ord (schemePoint x) w a) := by
  intro y hy U h s hs
  obtain ⟨z, _, hsec, hval⟩ := comparison c x w ⟨y⟩ hy
  obtain ⟨hx, eq⟩ := hsec U h s
  have hu := (unit_iff w _).mp
    ((fibreFacts (coord c.present) y).unit s h (hs _ h))
  refine ⟨hx, ?_⟩
  rw [map_div₀, ← eq, map_div₀, map_mul, hu, mul_one, ← map_div₀, hval a ha]

lemma Chart.isOrder_iff (c : Chart m e) (x : Pt π F) (a : F) (ha : a ≠ 0)
    (w : Primes F) (n : ℤ) :
    IsOrder m (coord e) x w a n ↔ c.rep.ord (schemePoint x) w a = n := by
  have h := c.isOrder x a ha w
  refine ⟨fun hn => ?_, fun eq => eq ▸ h⟩
  obtain ⟨y, hy, _⟩ := c.extends_one x w
  obtain ⟨U, hU, s, hs⟩ := (lineFacts _).frame _ m.line (supp y)
  obtain ⟨_, v⟩ := h y hy U hU s hs
  obtain ⟨_, v'⟩ := hn y hy U hU s hs
  exact neg_inj.mp (WithZero.exp_inj.mp (v.symm.trans v'))

lemma Chart.ord_eq (c : Chart m e) (x : Pt π F) (a : F) (ha : a ≠ 0) (w : Primes F) :
    ord m (coord e) x w a = c.rep.ord (schemePoint x) w a :=
  ((c.isOrder_iff x a ha w _).mp (Classical.epsilon_spec ⟨_, c.isOrder x a ha w⟩)).symm

lemma Chart.orderFacts [IsIntegral X] [IsProper π] (c : Chart m e) (x : Pt π F) :
    OrderFacts m (coord e) x where
  extendsOne := c.extends_one x
  order a ha w n := by rw [c.ord_eq x a ha w]; exact c.isOrder_iff x a ha w n
  finite a ha := by
    simp_rw [c.ord_eq x a ha]
    exact (cvHeights π).finite _ _ ha
  lattice w y hy b := by
    obtain ⟨c', rfl⟩ := chart_coord m e b
    obtain ⟨z, hz, hsec, hval⟩ := comparison c' x w ⟨y⟩ hy
    refine ⟨z, hz, hsec, fun a ha t ht => ?_⟩
    rw [c'.ord_eq x a ha w]
    let n := c'.rep.ord (schemePoint x) w a
    have h : valV w (t ^ n) = WithZero.exp (-n) := by
      rw [map_zpow₀, ht, ← WithZero.exp_zsmul]; simp
    have hne : t ^ n ≠ 0 := (map_ne_zero _).mp (h.symm ▸ WithZero.exp_ne_zero)
    let u := algebraMap F (Kv w) a / z / t ^ n
    have hu : valV w u = 1 := by
      unfold u
      rw [map_div₀, hval a ha, h, div_self WithZero.exp_ne_zero]
    refine ⟨⟨u, hu.le⟩, (unit_iff ..).mpr hu, ?_⟩
    change _ = t ^ n * (z * (_ / z / t ^ n))
    rw [mul_left_comm, mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hz]
  infinity H w σ h a := heightCertificate.arch_norm (metric e H) (schemePoint x) w σ h a

lemma Chart.formula_eq (c : Chart m e) (H : Hermitian π (coord e))
    (x : Pt π F) (a : F) (ha : a ≠ 0) :
    formula m (coord e) H x a = Geometry.cvHeight c.rep (metric e H) (schemePoint x) a := by
  simp_rw [formula, c.ord_eq x a ha]
  rfl

end OAI.NumberTheory.Vojta.Comparison
