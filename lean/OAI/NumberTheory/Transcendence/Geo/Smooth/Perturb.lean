module

public import OAI.NumberTheory.Transcendence.Geo.Point.Params
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Distinct
import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed

/-! # Generic Morse functions by perturbation

We perturb a regular function by a finite family of regular functions
able to prescribe arbitrary jets up to degree two.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits Filter Topology

namespace AlgebraicGeometry

universe u

variable {ι : Type u} [Fintype ι]
variable {R : Type u} [CommRing R]

namespace Scheme.Hom

/-- Linear combination with coefficients from the affine base. -/
def linCombo {X : Scheme.{u}} (f : X ⟶ Sp R) {κ : Type*} [Fintype κ]
    (c : κ → R) (h : κ → X.Raw) : X.Raw :=
  ∑ i, f.spCoord (c i) * h i

lemma derivRaw_base {X Y : Scheme.{u}} (f : X ⟶ Y) {κ : Type*}
    (z : κ → X.Raw) (i : κ) (g : Y.Raw) :
    f.derivRaw z i (f.rawMap g) = 0 := by
  funext x
  rw [derivRaw_apply, rawMap_apply, RingHom.Tangent.base]
  rfl

end Scheme.Hom

namespace SFT

open Scheme.Hom Scheme.pt

/-- A function with a system of perturbations. -/
structure Perturbation (ι : Type u) (X : SchFT R) where
  g : X.X.Raw
  h : ι → X.X.Raw
  reg_g : X.X.RegOn Set.univ g
  reg_h (i : ι) : X.X.RegOn Set.univ (h i)

namespace Perturbation

variable {X : SchFT R} (P : Perturbation ι X)

/-- The perturbed function on X. -/
def fiber (c : ι → R) : X.X.Raw :=
  P.g + X.π.linCombo c P.h

/-- The universal function on X × V. -/
def total : (X.prod (Params ι R)).X.Raw :=
  (X.fst _).hom.rawMap P.g + ∑ i,
    (X.snd _).hom.rawMap (Params.x R i) * (X.fst _).hom.rawMap (P.h i)

lemma reg_fiber (c : ι → R) : X.X.RegOn Set.univ (P.fiber c) :=
  P.reg_g.add ((X.X.regOnSubring _).sum_mem fun i _ ↦
    (show X.X.RegOn Set.univ _ from fun _ _ ↦ X.π.regAt_spCoord (c i) _).mul (P.reg_h i))

lemma reg_total : (X.prod (Params ι R)).X.RegOn Set.univ P.total :=
  (P.reg_g.map (X.fst _).hom).add (((X.prod _).X.regOnSubring _).sum_mem fun i _ ↦
    ((Params.reg_x R i).map (X.snd _).hom).mul ((P.reg_h i).map _))

lemma fiber_square (s : (Params ι R).ratPt) :
    ∃ i : X.X ⟶ (X.prod (Params ι R)).X,
      IsPullback i X.π (X.snd _).hom s.val.hom ∧
      i ≫ (X.fst _).hom = 𝟙 _ ∧
      i.rawMap P.total = P.fiber (Params.coord s) := by
  let V := Params ι R
  have over : s.val.hom ≫ V.π = 𝟙 _ :=
    (congrArg Scheme.pt.hom s.property).trans Sp.map_id
  let i := (prod_pb X V).lift (𝟙 _) (X.π ≫ s.val.hom) (by rw [Category.assoc, over]; simp)
  have w₁ : i ≫ (X.fst V).hom = 𝟙 _ := (prod_pb ..).lift_fst ..
  have w₂ : i ≫ (X.snd V).hom = X.π ≫ s.val.hom := (prod_pb ..).lift_snd ..
  refine ⟨i, IsPullback.of_right ?_ w₂ (prod_pb X V), w₁, ?_⟩
  · rw [w₁, over]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  · have m₁ (u : X.X.Raw) : i.rawMap ((X.fst V).hom.rawMap u) = u := by
      rw [← RingHom.comp_apply, ← comp_rawMap, w₁, id_rawMap, RingHom.id_apply]
    have m₂ (j) : i.rawMap ((X.snd V).hom.rawMap (Params.x R j)) =
        X.π.spCoord (Params.coord s j) := by
      have sw : s.val.hom = Sp.map s.val.toRingHom := (Sp.map_pre _).symm
      rw [← RingHom.comp_apply, ← comp_rawMap, w₂, sw, comp_rawMap, RingHom.comp_apply,
        Params.x, Sp.rawMap_map]; rfl
    rw [total, fiber, map_add, m₁, linCombo, map_sum]
    exact congrArg (P.g + ·) (Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, m₁, m₂])

variable [IsLocalRing R]

lemma pair_fiber (x : X.ratPt) (s : (Params ι R).ratPt) :
    let t := (pairPt x s).val
    t.eval P.total = x.val.eval (P.fiber (Params.coord s)) ∧
    ((X.snd _).hom.Critical t P.total ↔ X.π.Critical x.val (P.fiber (Params.coord s))) ∧
    ((X.snd _).hom.Morse t P.total ↔ X.π.Morse x.val (P.fiber (Params.coord s))) := by
  obtain ⟨i, sq, w, eq⟩ := P.fiber_square s
  have e : i.pt x.val = (pairPt x s).val := by
    refine (prod_pb ..).pt_ext ?_ ?_
    · rw [← Scheme.pt.pt_comp, w, Scheme.pt.pt_id]
      exact (congrArg Subtype.val (fst_pairPt x s)).symm
    · rw [← Scheme.pt.pt_comp, sq.w, Scheme.pt.pt_comp, x.property, s.val.pt_hom_id]
      exact (congrArg Subtype.val (snd_pairPt x s)).symm
  rw [← eq]
  exact ⟨by rw [← e, eval_pt],
    (critical_baseChange_iff sq e).symm, (morse_baseChange_iff sq e).symm⟩

lemma tangent_linCombo {κ : Type*} [Fintype κ] (x : X.ratPt) (h : κ → X.X.Raw) (c : κ → R)
    (v : X.π.Tangent x.val) :
    v.raw (X.π.linCombo c h) = ∑ i, c i * v.raw (h i) := by
  rw [linCombo, Tangent.raw_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Tangent.raw_mul, eval_spCoord, x.property, Sp.toRingHom_pt, RingHom.id_apply,
    spCoord_def, Tangent.raw_base, mul_zero, add_zero]

lemma tangent_critical
    (t : (X.prod (Params ι R)).ratPt) (x : X.ratPt) (s : (Params ι R).ratPt)
    (ex : (X.fst _).pt t = x) (es : (X.snd _).pt t = s)
    (hc : X.π.Critical x.val (P.fiber (Params.coord s)))
    (w : (X.prod (Params ι R)).π.Tangent t.val) (v : (Params ι R).π.Tangent s.val)
    (hl : ∀ a, w.raw ((X.snd (Params ι R)).hom.rawMap a) = v.raw a) :
    w.raw P.total = ∑ i, x.val.eval (P.h i) * v.raw (Params.x R i) := by
  have dx : (X.fst _).hom.pt t.val = x.val := congrArg Subtype.val ex
  have ds : (X.snd _).hom.pt t.val = s.val := congrArg Subtype.val es
  have hz := hc ((X.fst _).hom.relD (X.fst _).over dx w)
  rw [fiber, Tangent.raw_add, tangent_linCombo] at hz
  simp only [relD_raw] at hz
  rw [← zero_add (∑ _, _), ← hz, total, Tangent.raw_add, Tangent.raw_sum, add_assoc,
    ← Finset.sum_add_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Tangent.raw_mul, ← eval_pt, ← eval_pt, dx, ds, Params.eval_x, hl]

end Perturbation

variable {k : Type u} [Field k] {X : SchFT k}

/-- Separation of rational points and interpolation of order-two jets
(the family is meant to be regular, but this definition needn't assume it). -/
structure Renders (X : SchFT k) (h : ι → X.X.Raw) : Prop where
  sep (x y : X.ratPt) (e : ∀ i, x.val.eval (h i) = y.val.eval (h i)) : x = y
  jet (x : X.ratPt) (a : X.X.Os x.val.support) :
    ∃ c : ι → k,
      a - X.π.linCombo c h x.val.support ∈ IsLocalRing.maximalIdeal _ ^ 3

/-- Generic desired property: Morse at every critical point, no two with
the same critical value (on rational points). -/
structure SimpleMorse (X : SchFT k) (g : X.X.Raw) : Prop where
  morse (x : X.ratPt) : X.π.Critical x.val g → X.π.Morse x.val g
  inj (x y : X.ratPt) (hx : X.π.Critical x.val g) (hy : X.π.Critical y.val g)
    (h : x.val.eval g = y.val.eval g) : x = y

namespace Perturbation

local notation "V" => Params ι k
local notation "pr" => X.fst V
local notation "sndV" => X.snd V

/-- The relative critical scheme for the perturbation. -/
structure Model (P : Perturbation ι X) where
  C : SchFT k
  i : C ⟶ X.prod V
  crit : (X.snd V).hom.CritScheme P.total i.hom

lemma exists_model [Smooth X.π] (P : Perturbation ι X) : Nonempty P.Model := by
  have : Smooth (sndV).hom := MorphismProperty.of_isPullback (prod_pb X V) inferInstance
  obtain ⟨C, i, crit⟩ := (sndV).hom.exists_critScheme P.reg_total
  have := crit.closed
  have : IsSFT i := { }
  exact ⟨⟨⟨C, i ≫ (X.prod V).π⟩, ⟨i, rfl⟩, crit⟩⟩

namespace Model

variable {P : Perturbation ι X} (M : P.Model)

instance closed : IsClosedImmersion M.i.hom := M.crit.closed

abbrev p : M.C ⟶ X := M.i ≫ pr

abbrev f : M.C ⟶ V := M.i ≫ sndV

lemma pt_eq_pairPt (z : M.C.ratPt) :
    M.i.pt z = pairPt (M.p.pt z) (M.f.pt z) :=
  prod_pt_ext (fst_pairPt ..).symm (snd_pairPt ..).symm

lemma critical (z : M.C.ratPt) :
    X.π.Critical (M.p.pt z).val (P.fiber (Params.coord (M.f.pt z))) := by
  apply (P.pair_fiber ..).2.1.mp
  rw [← pt_eq_pairPt]
  exact M.crit.critical _

lemma exists_pt (x : X.ratPt) (s : (V).ratPt)
    (h : X.π.Critical x.val (P.fiber (Params.coord s))) :
    ∃ z : M.C.ratPt, M.p.pt z = x ∧ M.f.pt z = s := by
  obtain ⟨q, eq⟩ := (M.crit.critical_iff _).mp ((P.pair_fiber x s).2.1.mpr h)
  have qw := M.i.pt_over q
  rw [eq, (pairPt x s).property] at qw
  have e : M.i.pt ⟨q, qw.symm⟩ = pairPt x s := Subtype.ext eq
  exact ⟨_, by rw [p, pt_comp, e, fst_pairPt], by rw [f, pt_comp, e, snd_pairPt]⟩

lemma etaleAt_iff (z : M.C.ratPt) :
    M.f.hom.EtaleAt z.val.support ↔
    X.π.Morse (M.p.pt z).val (P.fiber (Params.coord (M.f.pt z))) := by
  rw [← (P.pair_fiber ..).2.2, ← pt_eq_pairPt]
  exact M.crit.etaleAt_iff _

/-- Critical value function. -/
def val : M.C.X.Raw := M.i.hom.rawMap P.total

lemma reg_val : M.C.X.RegOn Set.univ M.val :=
  P.reg_total.map M.i.hom

lemma eval_val (z : M.C.ratPt) :
    z.val.eval M.val =
      (M.p.pt z).val.eval (P.fiber (Params.coord (M.f.pt z))) := by
  rw [← (P.pair_fiber ..).1, ← pt_eq_pairPt]
  exact (eval_pt ..).symm

lemma tangent_val (z : M.C.ratPt) (s : (V).ratPt) (e : M.f.pt z = s)
    (w : M.C.π.Tangent z.val) (v : (V).π.Tangent s.val) (hl : M.f.LiftsTangent w v) :
    w.raw M.val = ∑ i, (M.p.pt z).val.eval (P.h i) * v.raw (Params.x k i) := by
  subst s
  rw [val, ← relD_raw M.i.hom M.i.over (show M.i.hom.pt z.val = (M.i.pt z).val from rfl)]
  refine P.tangent_critical (M.i.pt z) (M.p.pt z) (M.f.pt z)
    (SFT.pt_comp M.i pr z).symm (SFT.pt_comp M.i sndV z).symm (M.critical z) _ v ?_
  intro a
  rw [relD_raw, ← RingHom.comp_apply, ← comp_rawMap]
  exact hl a

lemma shrink (hr : X.Renders P.h) (hd : Dense {z | M.f.hom.EtaleAt z}) :
    ∃ U : (V).X.Opens, Dense (U : Set (V).X) ∧
      ∀ s : (V).ratPt, s.val.support ∈ U → X.SimpleMorse (P.fiber (Params.coord s)) := by
  obtain ⟨E, he, et⟩ := M.f.hom.shrink_etale hd
  obtain ⟨D, hd, col⟩ := M.f.shrink_collision M.val
  refine ⟨E ⊓ D, he.inter_of_isOpen_right hd D.isOpen, fun s hs ↦ ?_⟩
  have etz (z : M.C.ratPt) (e : M.f.pt z = s) : M.f.hom.EtaleAt z.val.support := by
    subst s
    exact et _ hs.1
  constructor
  · intro x hx
    obtain ⟨z, rfl, rfl⟩ := M.exists_pt x s hx
    exact (M.etaleAt_iff _).mp (etz z rfl)
  · intro x y hx hy eq
    obtain ⟨z, rfl, e⟩ := M.exists_pt x s hx
    obtain ⟨z', rfl, e'⟩ := M.exists_pt y s hy
    refine hr.sep _ _ fun j ↦ ?_
    classical
    obtain ⟨v, hv⟩ := (Params.chart s.val.support).coord.surjective_tangent_raw (Params.x k)
      (p := s.val) (fun i ↦ if i = j then 1 else 0)
    obtain ⟨w, w', hw, hw', ve⟩ := col s.val z.val z'.val hs.2 ((V).π.smoothAt _)
      (congrArg Subtype.val e) (congrArg Subtype.val e') (etz z e) (etz z' e')
      (M.reg_val _ trivial) (M.reg_val _ trivial) (by rw [eval_val, eval_val, e, e', eq]) v
    rw [M.tangent_val _ _ e w v hw, M.tangent_val _ _ e' w' v hw'] at ve
    simp only [hv] at ve
    simpa using ve

end Model

/-! ## Many good points, via quadratic jets -/

lemma exists_morse (P : Perturbation ι X) (hr : X.Renders P.h)
    (h2 : (2 : k) ≠ 0) [Smooth X.π] (x : X.ratPt) :
    ∃ s : (V).ratPt, X.π.Morse x.val (P.fiber (Params.coord s)) := by
  obtain ⟨z, _, hz, hzx⟩ := (X.π.smoothAt _).exists_chart_eval_zero x.val
    (fun a ↦ ⟨Sp.raw a, by simp [x.property]⟩) rfl
  let g := ∑ i, z i ^ 2
  obtain ⟨c, hc⟩ := hr.jet x (g x.val.support - P.g x.val.support)
  refine ⟨Params.mkPt _ c, (hz.morse_congr_cube z ?_).mp (hz.morse_sum_sq z hzx
    (isUnit_iff_ne_zero.mpr h2))⟩
  rw [ker_evalOs_eq_maximalIdeal, Params.coord_mkPt, fiber, Pi.add_apply, ← sub_sub]
  exact hc

lemma Model.exists_etale {P : Perturbation ι X} (M : P.Model) (hr : X.Renders P.h)
    (h2 : (2 : k) ≠ 0) [Smooth X.π] (x : X.ratPt) :
    ∃ z : M.C.ratPt, M.p.pt z = x ∧ M.f.hom.EtaleAt z.val.support := by
  obtain ⟨s, h⟩ := P.exists_morse hr h2 x
  obtain ⟨z, rfl, rfl⟩ := M.exists_pt x s h.critical
  exact ⟨z, rfl, (M.etaleAt_iff _).mpr h⟩

/-! ## Interpolation in a fiber -/

lemma critical_interp (P : Perturbation ι X) (x : X.ratPt) (c d : ι → k)
    (hc : X.π.Critical x.val (P.fiber c)) (hd : X.π.Critical x.val (P.fiber d))
    (r : k) :
    X.π.Critical x.val (P.fiber (fun i ↦ c i + r * (d i - c i))) := by
  intro v
  have h := hc v
  have h' := hd v
  rw [fiber, Tangent.raw_add, tangent_linCombo] at h h' ⊢
  simp only [add_mul, mul_assoc, sub_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib]
  rw [show (∑ i, d i * v.raw (P.h i)) = ∑ i, c i * v.raw (P.h i)
    from add_left_cancel (h'.trans h.symm), sub_self, mul_zero, add_zero, h]

end Perturbation

namespace Params

local notation "V" => Params ι k
local notation "L" => Params PUnit k

lemma exists_interp (s t : (V).ratPt) :
    ∃ f : L ⟶ V, ∀ a : (L).ratPt, coord (f.pt a) =
      fun i ↦ coord s i + coord a .unit * (coord t i - coord s i) := by
  let w (i : ι) := (L).π.spCoord (coord s i) +
    x k .unit * (L).π.spCoord (coord t i - coord s i)
  have reg (i : ι) : (L).X.RegOn Set.univ (w i) :=
    fun _ _ ↦ ((L).π.regAt_spCoord ..).add
      ((reg_x _ _ _ trivial).mul ((L).π.regAt_spCoord ..))
  refine ⟨ofRaw w reg, fun a ↦ funext fun i ↦ ?_⟩
  rw [coord_pt_ofRaw]
  dsimp only [w]
  rw [map_add, map_mul, eval_spCoord, eval_spCoord, eval_x, a.property,
    Sp.toRingHom_pt, RingHom.id_apply, RingHom.id_apply]

lemma meet_interp [Infinite k] (s t : (V).ratPt) (x : X.ratPt)
    {D E : Set (X.prod V).X} (hD : IsOpen D) (hE : IsOpen E)
    (hs : (pairPt x s).val.support ∈ D) (ht : (pairPt x t).val.support ∈ E) :
    ∃ u : (V).ratPt, (pairPt x u).val.support ∈ D ∩ E ∧
      ∃ r, coord u = fun i ↦ coord s i + r * (coord t i - coord s i) := by
  obtain ⟨f, hf⟩ := exists_interp s t
  let c : L ⟶ X := (⟨(L).π, Category.comp_id _⟩ : L ⟶ base _) ≫ X.sectionEquiv x
  let g := pair c f
  have eq (a : (L).ratPt) : g.hom a.val.support = (pairPt x (f.pt a)).val.support := by
    have e : g.pt a = pairPt x (f.pt a) := prod_pt_ext
      (by unfold g; rw [← SFT.pt_comp, pair_fst, fst_pairPt]
          unfold c; rw [SFT.pt_comp, pt_sectionEquiv])
      (by unfold g; rw [← SFT.pt_comp, pair_snd, snd_pairPt])
    exact congrArg (fun z ↦ z.val.support) e
  let a (r : k) : (L).ratPt := mkPt _ (fun _ ↦ r)
  have f0 : f.pt (a 0) = s := coord_injective (by simp [hf, a])
  have f1 : f.pt (a 1) = t := coord_injective (by simp [hf, a])
  have D0 : g.hom (a 0).val.support ∈ D := by rw [eq, f0]; exact hs
  have E1 : g.hom (a 1).val.support ∈ E := by rw [eq, f1]; exact ht
  let U : (L).X.Opens := ⟨_, (hD.preimage g.hom.continuous).inter
    (hE.preimage g.hom.continuous)⟩
  have ne : (U : Set (L).X).Nonempty := nonempty_preirreducible_inter
    (hD.preimage g.hom.continuous) (hE.preimage g.hom.continuous) ⟨_, D0⟩ ⟨_, E1⟩
  obtain ⟨b, hb, _⟩ := exists_ratPt_mem_avoid ne one_ne_zero
  exact ⟨f.pt b, (eq b) ▸ (hb : g.hom b.val.support ∈ D ∩ E), _, hf b⟩

end Params

namespace Perturbation

local notation "V" => Params ι k

variable {P : Perturbation ι X}

lemma Model.meet_fiber [Infinite k] (M : P.Model)
    (z z' : M.C.ratPt) (e : M.p.pt z = M.p.pt z')
    {D E : Set M.C.X} (hD : IsOpen D) (hE : IsOpen E)
    (hz : z.val.support ∈ D) (hz' : z'.val.support ∈ E) :
    ∃ w : M.C.ratPt, M.p.pt w = M.p.pt z ∧ w.val.support ∈ D ∩ E := by
  obtain ⟨_, hD', rfl⟩ := M.i.hom.isEmbedding.isOpen_iff.mp hD
  obtain ⟨_, hE', rfl⟩ := M.i.hom.isEmbedding.isOpen_iff.mp hE
  obtain ⟨u, hu, r, eq⟩ := Params.meet_interp (M.f.pt z) (M.f.pt z') (M.p.pt z) hD' hE'
    (by rw [← pt_eq_pairPt]; exact hz)
    (by rw [e, ← pt_eq_pairPt]; exact hz')
  obtain ⟨w, ew, rfl⟩ := M.exists_pt (M.p.pt z) u (by
    rw [eq]; exact P.critical_interp _ _ _ (M.critical z) (by rw [e]; exact M.critical z') _)
  rw [← ew, ← M.pt_eq_pairPt] at hu
  exact ⟨w, ew, hu⟩

variable [IsAlgClosed k] [Smooth X.π]

lemma Model.dense_etale (M : P.Model) (hr : X.Renders P.h) (h2 : (2 : k) ≠ 0) :
    Dense {z | M.f.hom.EtaleAt z} := by
  refine dense_iff_inter_open.mpr fun D hD hne ↦ ?_
  obtain ⟨z, hz⟩ := exists_ratPt_mem hne hD.isLocallyClosed
  obtain ⟨z', e, hz'⟩ := M.exists_etale hr h2 (M.p.pt z)
  have he : IsOpen {z | M.f.hom.EtaleAt z} :=
    isOpen_iff_mem_nhds.mpr fun _ ↦ EtaleAt.eventually
  obtain ⟨w, _, h⟩ := M.meet_fiber z z' e.symm hD he hz hz'
  exact ⟨_, h⟩

/-- Generic Morse perturbation theorem. -/
theorem simple_morse (P : Perturbation ι X) (hr : X.Renders P.h) (h2 : (2 : k) ≠ 0) :
    ∃ U : (V).X.Opens, Dense (U : Set (V).X) ∧
      ∀ s : (V).ratPt, s.val.support ∈ U → X.SimpleMorse (P.fiber (Params.coord s)) := by
  obtain ⟨M⟩ := P.exists_model
  exact M.shrink hr (M.dense_etale hr h2)

end Perturbation

lemma Renders.surj_gradient {h : ι → X.X.Raw} (hr : X.Renders h)
    (x : X.ratPt) {κ : Type*} [Fintype κ] (z : κ → X.X.Raw)
    (hz : X.π.Chart x.val.support (fun i ↦ z i x.val.support)) (t : κ → k) :
    ∃ c : ι → k, ∀ i, ∑ j, c j * x.val.eval (X.π.derivRaw z i (h j)) = t i := by
  classical
  obtain ⟨c, hc⟩ := hr.jet x (X.π.linCombo t z x.val.support)
  have critical : X.π.Critical x.val (X.π.linCombo t z - X.π.linCombo c h) := by
    apply critical_of_mem_sq
    rw [ker_evalOs_eq_maximalIdeal]
    exact Ideal.pow_le_pow_right (by decide : 2 ≤ 3) hc
  refine ⟨c, fun i ↦ ?_⟩
  have e := critical (X.π.coordDir z x.val i)
  rw [Tangent.raw_sub, sub_eq_zero, Perturbation.tangent_linCombo,
    Perturbation.tangent_linCombo] at e
  simp only [← coordDir_raw]
  rw [← e]
  simp [hz.coordDir_raw_coord z]

namespace Perturbation

local notation "V" => Params ι k
local notation "TPr" => SFT.Hom.hom (X.fst V)
local notation "TPs" => SFT.Hom.hom (X.snd V)

lemma coord_gradient (P : Perturbation ι X) (hr : X.Renders P.h)
    (p : (X.prod V).ratPt) {κ : Type*} [Fintype κ] (z : κ → X.X.Raw)
    (hz : X.π.Chart (TPr p.val.support) (fun i ↦ z i (TPr p.val.support))) :
    (TPr).Coord p.val.support (fun i ↦
      (TPs).derivRaw (fun j ↦ (TPr).rawMap (z j)) i P.total p.val.support) := by
  have cv := (Params.chart ((TPs) p.val.support)).baseChange_raw _ (prod_pb X V).flip
  apply cv.coord.smoothAt.coord_of_surjective_raw p.val
  intro t
  obtain ⟨c, hc⟩ := hr.surj_gradient ((X.fst V).pt p) z hz t
  obtain ⟨v, hv⟩ := cv.coord.surjective_tangent_raw (p := p.val) _ c
  refine ⟨v, fun i ↦ ?_⟩
  let D := (TPs).derivRaw (fun j ↦ (TPr).rawMap (z j)) i
  have eq (g : X.X.Raw) := hz.derivRaw_baseChange z (prod_pb X V) i g
  have zero (g) : v.raw (D ((TPr).rawMap g)) = 0 :=
    (v.raw_congr (eq g)).trans (v.raw_base _)
  rw [total, map_add, Tangent.raw_add, zero, zero_add, map_sum, Tangent.raw_sum, ← hc i]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [derivRaw_mul, derivRaw_base, mul_zero, add_zero, Tangent.raw_mul, zero, mul_zero,
    zero_add, hv, p.val.eval_congr (eq _), ← eval_pt, mul_comm]
  rfl

variable [IsAlgClosed k] [Smooth X.π] {P : Perturbation ι X}

lemma Model.smooth_p (M : P.Model) (hr : X.Renders P.h) :
    Smooth M.p.hom := by
  have allrat (z : M.C.ratPt) : M.p.hom.SmoothAt z.val.support := by
    let x := TPr (M.i.hom z.val.support)
    obtain ⟨w, _, hw⟩ := (X.π.smoothAt x).exists_chart_raw
    have grad := P.coord_gradient hr (M.i.pt z) w hw
    have c := hw.baseChange_raw (y := M.i.hom z.val.support) w (prod_pb X V)
    rw [show (M.i.pt z).val.support = M.i.hom z.val.support from rfl] at grad
    exact grad.closed (M.i.hom.fpAt z.val.support) (M.crit.stalk_eq_span _ c)
  refine smooth_iff_forall_smoothAt.mpr fun z ↦ ?_
  by_contra hn
  have ho : IsOpen {z | M.p.hom.SmoothAt z} :=
    isOpen_iff_mem_nhds.mpr fun _ ↦ SmoothAt.eventually
  obtain ⟨w, hw⟩ := exists_ratPt_mem ⟨z, hn⟩ ho.isClosed_compl.isLocallyClosed
  exact hw (allrat w)

lemma Model.smooth (M : P.Model) (hr : X.Renders P.h) : Smooth M.C.π := by
  rw [← M.p.over]
  have := M.smooth_p hr
  infer_instance

lemma Model.preirreducibleSpace [PreirreducibleSpace X.X] (M : P.Model)
    (hr : X.Renders P.h) : PreirreducibleSpace M.C.X := by
  have := M.smooth_p hr
  have ho := M.p.hom.isOpenMap
  have lift (x : X.ratPt) (D : Set M.C.X) (hD : IsOpen D)
      (hx : x.val.support ∈ M.p.hom '' D) :
      ∃ z : M.C.ratPt, z.val.support ∈ D ∧ M.p.pt z = x := by
    obtain ⟨w, hw, ew⟩ := hx
    obtain ⟨z, hz, ez⟩ := exists_ratPt_mem (Z := D ∩ M.p.hom ⁻¹' {x.val.support})
      ⟨w, hw, ew⟩ (hD.isLocallyClosed.inter
      ((ratPt_closed x).preimage M.p.hom.continuous).isLocallyClosed)
    exact ⟨z, hz, X.support_injective ez⟩
  constructor
  intro D E hD hE hne hne'
  rw [Set.univ_inter] at hne hne'
  obtain ⟨x, hx, hy⟩ := exists_ratPt_mem
    (nonempty_preirreducible_inter (ho _ hD) (ho _ hE) (hne.image _) (hne'.image _))
    ((ho _ hD).inter (ho _ hE)).isLocallyClosed
  obtain ⟨z, hz, e⟩ := lift x D hD hx
  obtain ⟨z', hz', e'⟩ := lift x E hE hy
  obtain ⟨w, _, hw⟩ := M.meet_fiber z z' (e.trans e'.symm) hD hE hz hz'
  exact ⟨_, trivial, hw⟩

end Perturbation
end SFT
end AlgebraicGeometry
