module

public import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.ConcreteModuli.Path
import OAI.NumberTheory.Langlands.LatticeModifications.JetFil
import OAI.NumberTheory.Langlands.IsBCBasis
import OAI.NumberTheory.Langlands.IsBC.LiftEquiv

/-!
# Framed points as Laurent chains with bases

The equivalence is `frame`. We relate the two sides via lift matrices b:

* `Spans`: b's columns generate the endpoint.
* Any concrete bases have some lift matrix. Every lift satisfies `Spans`
  by Nakayama; every spanning matrix is invertible (clear denominators),
  gives bases, and any two spanning matrices give the same bases iff
  differing on the right by a congruence (`Lift.near`).
* On the abstract side `Columns` says the same things (lifts there are
  `Represents`). Its spanning condition agrees by `spans_iff`.

`motion` will also identify the action on vertices.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Orbits.ConcreteModuli
open AG Space _root_.OAI.NumberTheory.Langlands.Witt uAtlas Gauge _root_.CategoryTheory

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : Type} {w : List (Step n E)}

local notation "W" => WittVector p
local notation "K" => Laurent p
local notation "G" => Ghost p
local notation "ι" => Fin n

variable {l : ℕ}

private lemma entry_basis {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j : ι) :
    latEntry ι f (Pi.basisFun R ι j) = Pi.basisFun S ι j := by
  funext i
  simp [latEntry, Pi.single_apply]

section

variable {A : Type} [CommRing A] {c : Chains p w A}
local notation "J" => JetRing p l A
local notation "τ" => JetRing.of (p := p) (R := A) (l := l)

/-- Forming linear combinations of columns. -/
def run (M : Matrix ι ι (K A)) : (ι → W A) →ₗ[W A] (ι → K A) where
  toFun z := M.mulVec (latEntry ι Laurent.of z)
  map_add' _ _ := by rw [map_add, Matrix.mulVec_add]
  map_smul' _ _ := by
    rw [map_smulₛₗ, Matrix.mulVec_smul]
    exact IsScalarTower.algebraMap_smul (K A) _ _

lemma run_basis (M : Matrix ι ι (K A)) (j : ι) :
    run M (Pi.basisFun (W A) ι j) = fun i => M i j := by
  change M.mulVec _ = _
  rw [entry_basis, Pi.basisFun_apply, Matrix.mulVec_single_one]
  rfl

def Spans (c : Chains p w A) (X : MatFamily n E (K A)) : Prop :=
  ∀ e v, v ∈ c.L w.length e ↔ ∃ z, run (X e) z = v

variable {X : MatFamily n E (Laurent p A)} {β β' : Bases l c}

lemma exists_lift (β : Bases l c) : ∃ X, Lift β X := by
  choose v hv using fun e j =>
    (isBC_toChange τ _).surjective_of_ringHom JetRing.of_surjective (β e j)
  exact ⟨fun e => Matrix.of fun i j => (v e j).val i, fun e j => ⟨v e j, rfl, hv e j⟩⟩

lemma Lift.unique (h : Lift β X) (h' : Lift β' X) : β = β' := by
  funext e
  ext j
  obtain ⟨v, hv, he⟩ := h e j
  obtain ⟨w, hw, he'⟩ := h' e j
  rw [← he, ← he', show v = w from Subtype.ext (hv.trans hw.symm)]

lemma Lift.eval (h : Lift β X) (e) :
    ∃ r : (ι → W A) →ₗ[W A] c.L w.length e,
      (∀ z, (r z).val = run (X e) z) ∧
      ∀ z, toChange τ _ (r z) =
        ((Pi.basisFun J ι).equiv (β e) (Equiv.refl _)) (latEntry ι τ z) := by
  choose v hv he using h e
  let b := Pi.basisFun (W A) ι
  let r := b.constr (W A) v
  have hr (j) : r (b j) = v j := b.constr_basis _ _ _
  refine ⟨r, DFunLike.congr_fun (show Submodule.subtype _ ∘ₗ r = run (X e) from b.ext ?_),
    DFunLike.congr_fun (show (toChange τ _).comp r =
      ((Pi.basisFun J ι).equiv ..).toLinearMap.comp _ from b.ext ?_)⟩
  · intro; rw [LinearMap.comp_apply, hr, run_basis]; exact hv _
  · intro
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hr, he, entry_basis,
      LinearEquiv.coe_coe, Module.Basis.equiv_apply]
    rfl

lemma Lift.spans [ZeroCast A p] (hl : 0 < l) (h : Lift β X) : Spans c X := by
  intro e v
  obtain ⟨r, hr, he⟩ := h.eval e
  have surj := (isBC_latEntry ι τ).surjective_of_quotient (isBC_toChange τ _)
    (c.finiteProjective ..) JetRing.of_surjective
    (fun a => (JetRing.isUnit_of_iff (by exact_mod_cast hl) a).mp)
    r ((Pi.basisFun J ι).equiv ..).toLinearMap he (LinearEquiv.surjective _)
  constructor
  · intro hv
    obtain ⟨z, hz⟩ := surj ⟨v, hv⟩
    exact ⟨z, by rw [← hr, hz]⟩
  · rintro ⟨z, rfl⟩
    rw [← hr]; exact (r z).property

lemma Spans.unit (h : Spans c X) (e) : IsUnit (X e) := by
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro v
  obtain ⟨m, hm⟩ := c.spans w.length e v
  obtain ⟨z, hz⟩ := (h e _).mp hm
  let u := ((IsLocalization.Away.algebraMap_isUnit (S := K A) (p : W A)).pow m).unit
  refine ⟨(u⁻¹ : (K A)ˣ).val • latEntry ι Laurent.of z, ?_⟩
  rw [Matrix.mulVec_smul]
  change _ • run (X e) z = _
  rw [hz, ← IsScalarTower.algebraMap_smul (K A) _ v, map_pow]
  exact inv_smul_smul u v

lemma Spans.matrix (h : Spans c X) : ∃ b, Gauge.matrix b = X :=
  ⟨fun e => (h.unit e).unit, rfl⟩

variable [ZeroCast A p] [PerfectRing A p]

lemma Spans.lift (l : ℕ) (h : Spans c X) : ∃ β : Bases l c, Lift β X := by
  have step (e) :
      ∃ d : Module.Basis ι (W A) (c.L w.length e), ∀ j, (d j).val = (fun i => X e i j) := by
    let r := (run (X e)).codRestrict _ fun z => (h e _).mpr ⟨z, rfl⟩
    have surj : Function.Surjective r := by
      intro v
      obtain ⟨z, hz⟩ := (h e _).mp v.property
      exact ⟨z, Subtype.ext hz⟩
    have inj := (HasRank.pi ..).injective_of_surjective
      (by simpa using (chain_lattice c w.length e).hasRank) surj
    refine ⟨(Pi.basisFun (W A) ι).map (LinearEquiv.ofBijective r ⟨inj, surj⟩), fun j => ?_⟩
    rw [Module.Basis.map_apply]
    exact run_basis (X e) j
  choose d hd using step
  exact ⟨fun e => (isBC_toChange _ _).basis (d e), fun e j =>
    ⟨d e j, hd e j, ((isBC_toChange _ _).basis_apply (d e) j).symm⟩⟩

lemma Lift.near {b b' : Gauge n E (K A)} (hl : 0 < l) (h : Lift β (matrix b))
    (s : Spans c (matrix b')) :
    Lift β (matrix b') ↔ Gauge.Near (b⁻¹ * b') l := by
  -- Coordinates of b' in the b-basis
  choose z hz using fun e j =>
    (h.spans hl e _).mp ((s e _).mpr ⟨_, run_basis _ j⟩)
  let Z : MatFamily n E (W A) := fun e => Matrix.of fun i j => z e j i
  have hb : matrix b * MatFamily.laurent Z = matrix b' := by
    ext e i j : 2
    exact congrFun (hz e j) i
  have hZ : matrix (b⁻¹*b') = MatFamily.laurent Z := by
    rw [map_mul, ← hb, ← mul_assoc, matrix_inv_mul_matrix, one_mul]
  rw [Gauge.Near, hZ, ← map_one MatFamily.laurent, ← MatFamily.trunc_eq_iff, map_one]
  have hz' : MatFamily.map τ Z = 1 ↔ ∀ e j, latEntry ι τ (z e j) = Pi.basisFun J ι j := by
    have hi (i j) : (1 : Matrix ι ι J) i j = Pi.basisFun J ι j i := by
      simp [Matrix.one_apply, Pi.single_apply]
    constructor
    · intro he e j
      exact funext fun i => (congrArg (fun M => M e i j) he).trans (hi i j)
    · intro he
      ext e i j : 2
      exact (congrFun (he e j) i).trans (hi i j).symm

  rw [hz']
  refine forall_congr' fun e => forall_congr' fun j => ?_
  obtain ⟨r, hr, hτ⟩ := h.eval e
  have hzj := (hr (z e j)).trans (hz e j)
  rw [← ((Pi.basisFun J ι).equiv (β e) (Equiv.refl _)).injective.eq_iff,
    ← hτ, Module.Basis.equiv_apply]
  constructor
  · rintro ⟨v, hv, h'⟩
    rwa [show r _ = v from Subtype.ext (hzj.trans hv.symm)]
  · exact fun h' => ⟨_, hzj, h'⟩

end

section
variable {A : Type} [CommRing A] (b : Gauge n E (Laurent p A)) (e : E)

lemma emb_mulVec (v : ι → K A) :
    emb ((matrix b e).mulVec v) = MatUnit.aut (inGhost b e) (emb v) :=
  (MatUnit.aut_map _ _ v).symm

variable [ZeroCast A p] [PerfectRing A p]

lemma gauge_std :
    (Lat.gauge (inGhost b e) (Lat.std p n A)).sub = (run (matrix b e)).range.map emb := by
  let u := Lat.stdEquiv p n A
  have hz (z : ι → W A) :
      emb (run (matrix b e) z) = MatUnit.aut (inGhost b e) (u z).val := by
    refine (emb_mulVec b e _).trans (congrArg _ (funext fun j => ?_))
    exact (IsScalarTower.algebraMap_apply (W A) (K A) (G A) _).symm
  apply Submodule.ext
  intro v
  rw [Lat.gauge, Lat.mem_transport]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, he⟩ := u.surjective ⟨x, hx⟩
    exact ⟨_, ⟨z, rfl⟩, by rw [hz, he]⟩
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨_, (u z).property, (hz z).symm⟩

end

variable {k : Type} [Field k] [CharP k p] [IsAlgClosed k]
  {A : CommAlgCat.{0} k} [PerfectRing A p] {σ : Equiv.Perm E}

lemma spans_iff (y : paths p k w A) (b : Gauge n E (K A)) :
    Spans (path y) (matrix b) ↔
    y.val.1.tgt = ((Lats.std p n E A).gauge (inGhost b)).pt := by
  rw [← y.val.1.v_last _ le_rfl]
  refine Iff.trans ?_ funext_iff.symm
  refine forall_congr' fun e => ?_
  rw [← pt_vertex]
  change _ ↔ _ = (Lat.gauge (inGhost b e) (Lat.std p n A)).pt
  rw [Lat.pt_bijective.1.eq_iff, ← Lat.sub_injective.eq_iff, gauge_std,
    vertex_sub, (Submodule.map_injective_of_injective emb_inj).eq_iff, Submodule.ext_iff]
  rfl

variable (C : Columns p k σ w l A) (hl : 0 < l)

include C in
lemma spans (x : std p k σ w l A) (b) (h : Represents x b) :
    Spans (path ((trail ..).app x)) (matrix b) :=
  (spans_iff ..).mpr (C.endpoint x h)

include C hl in
lemma exists_frame (x : std p k σ w l A) :
    ∃ β : Bases l (path ((trail ..).app x)), ∀ X,
      Lift β X ↔ ∃ b, Represents x b ∧ matrix b = X := by
  obtain ⟨b, hb⟩ := C.lifts x
  obtain ⟨β, hβ⟩ := (spans C x b hb).lift l
  refine ⟨β, fun X => ?_⟩
  constructor
  · intro h
    obtain ⟨b', rfl⟩ := (h.spans hl).matrix
    exact ⟨_, (C.ambiguity x hb).mpr ((hβ.near hl (h.spans hl)).mp h), rfl⟩
  · rintro ⟨b', h, rfl⟩
    exact (hβ.near hl (spans C x b' h)).mpr ((C.ambiguity x hb).mp h)

def framed (x : std p k σ w l A) : Σ c : Chains p w A, Bases l c :=
  ⟨_, (exists_frame C hl x).choose⟩

lemma framed_lift (x : std p k σ w l A) (X) :
    Lift (framed C hl x).2 X ↔ ∃ b, Represents x b ∧ matrix b = X :=
  (exists_frame C hl x).choose_spec X

omit [CharP k p] [IsAlgClosed k] [PerfectRing A p] in
lemma lift_same {z z' : Σ c : Chains p w A, Bases l c} {X} (e : z.1 = z'.1)
    (h : Lift z.2 X) (h' : Lift z'.2 X) : z = z' := by
  cases z; cases z'; cases e
  cases h.unique h'
  rfl

lemma framed_bijective : Function.Bijective (framed C hl) := by
  constructor
  · intro x y e
    obtain ⟨b, hx⟩ := C.lifts x
    have h := (framed_lift C hl x _).mpr ⟨b, hx, rfl⟩
    rw [e] at h
    obtain ⟨b', hy, hb⟩ := (framed_lift C hl y _).mp h
    obtain rfl := matrix_injective hb
    exact (C.moduli ((trail ..).app x) _ (C.endpoint x hx)).unique
      ⟨rfl, hx⟩ ⟨path.injective (congrArg Sigma.fst e.symm), hy⟩
  · rintro ⟨c, β⟩
    obtain ⟨z, rfl⟩ := path.surjective c
    obtain ⟨X, h⟩ := exists_lift β
    obtain ⟨b, rfl⟩ := (h.spans hl).matrix
    obtain ⟨x, ⟨he, hb⟩, -⟩ := C.moduli z b ((spans_iff ..).mp (h.spans hl))
    exact ⟨x, lift_same (congrArg path he) ((framed_lift C hl x _).mpr ⟨_, hb, rfl⟩) h⟩

def frame : std p k σ w l A ≃ Σ c : Chains p w A, Bases l c :=
  Equiv.ofBijective _ (framed_bijective C hl)

lemma motion (x y : paths p k w A) (g : Gauge n E (K A))
    (h : y.val.1 = (chain.ghostAc ..).act (ghostGauge.pt (inGhost g)) x.val.1)
    (i e v) :
    (matrix g e).mulVec v ∈ (path y).L i e ↔ v ∈ (path x).L i e := by
  have hv : vertex y i e = Lat.gauge (inGhost g e) (vertex x i e) := by
    apply Lat.pt_bijective.1
    rw [pt_vertex, h, ← lat.ghost_pt, pt_vertex]
    rfl
  rw [← emb_mem, ← vertex_sub, hv, Lat.gauge, Lat.mem_transport_iff,
    emb_mulVec, LinearEquiv.symm_apply_apply, vertex_sub, emb_mem]

end OAI.NumberTheory.Langlands.LatticeModifications.Orbits.ConcreteModuli
