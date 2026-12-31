module

public import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.ConcreteModuli.ModuliAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.ChainPerfect
import OAI.NumberTheory.Langlands.LatticeModifications.Lattice
import OAI.NumberTheory.Langlands.LatticeModifications.StepBC

/-!
# Unframed moduli: equivalence of ghost paths starting standard with Laurent chains

We first show all vertex lattices of a ghost path starting standard
have columns in Laurent and span there (`Good`; invariant along edges).
Thus by comap they recover Laurent lattices. Conversely a Laurent
lattice as in `Chains` does give a `Lat` (in particular, rank lifts
from Laurent by finite projectivity). Step conditions are preserved by
the embedding. This yields a pointwise equivalence `path`. The last
lemmas specify it more closely, in particular `change_path` for the
base change on Laurent lattices.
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

lemma mod_map {R B V V' : Type} [CommRing R] [CommRing B]
    [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']
    (z : R) (π : R →+* B) (f : V →ₗ[R] V') (hf : Function.Injective f)
    (r : ℕ) (L M : Submodule R V) :
    IsModification z π r (L.map f) (M.map f) ↔ IsModification z π r L M := by
  let lift (N : Submodule R V) : ∀ x ∈ N, f x ∈ N.map f := fun _ h => ⟨_, h, rfl⟩
  have e : (RingHom.id B).comp π = π.comp (RingHom.id R) := rfl
  have iso : IsBC (f.restrict (lift L)) := IsBC.equiv (Submodule.equivMapOfInjective f hf L)
  constructor
  · intro h
    have le := (Submodule.map_le_map_iff_of_injective hf ..).mp h.le
    refine ⟨le, fun x hx => ?_, ?_⟩
    · obtain ⟨m, hm, he⟩ := h.smul_mem (lift L x hx)
      rw [← map_smul, hf.eq_iff] at he
      exact he ▸ hm
    · exact h.hasRank.equiv (LinearEquiv.ofBijective _ (IsBC.bijective_iff.mp
        (isBC_stepQuotMap e (lift L) (lift M) le iso spanMap_eq_map))).symm
  · intro h
    simpa only [spanMap_eq_map] using h.baseChange e (show RingHom.id R z = z from rfl) (lift L) iso

section Columns
variable {A : Type} [CommRing A]

/-- Embedding of Laurent columns in the big ambient. -/
def emb : (ι → K A) →ₗ[W A] Lat.Vec p n A where
  toFun v j := algebraMap (K A) (G A) (v j)
  map_add' _ _ := funext fun _ => map_add ..
  map_smul' r x := funext fun j =>
    show algebraMap (K A) (G A) (r • x j) = r • _ from by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]

lemma p_bijective (V : Type) [MulAction (K A) V] [SMul (W A) V]
    [IsScalarTower (W A) (K A) V] :
    Function.Bijective (fun v : V => (p : W A) • v) := by
  simpa only [IsScalarTower.algebraMap_smul] using
    (IsLocalization.Away.algebraMap_isUnit (S := K A) (p : W A)).smul_bijective (β := V)

variable [ZeroCast A p] [PerfectRing A p]

lemma inj : Function.Injective (algebraMap (K A) (G A)) := by
  rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (p : W A))]
  intro x y
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
    (Ghost.witt_injective ..).eq_iff]
  exact Laurent.of_injective.eq_iff

lemma emb_inj : Function.Injective (emb : (ι → K A) →ₗ[W A] _) :=
  fun _ _ h => funext fun j => inj (congrFun h j)

local notation "LatSub" => Submodule (W A) (ι → K A)

lemma chain_lattice (c : Chains p w A) (i e) : IsLattice (p : W A) n (c.L i e) := by
  have hr := (IsLocalization.injective_iff_isRegular (Submonoid.powers (p : W A))
    (S := K A)).mp Laurent.of_injective ⟨↑p, Submonoid.mem_powers _⟩
  have rk : HasRank (K A) (ι → K A) n := by simpa using HasRank.pi (K A) ι
  exact (isLattice_iff (K A) hr rk).mpr ⟨c.finiteProjective i e,
    (isLocalizedModule_iff_isBaseChange ..).mp
      (subtype_localized_iff.mpr ⟨p_bijective _, c.spans i e⟩)⟩

def send (c : Chains p w A) (i : ℕ) (e : E) : Lat p n A where
  sub := (c.L i e).map emb
  rank := (chain_lattice c i e).hasRank.equiv (Submodule.equivMapOfInjective emb emb_inj _)
  isBC := by
    apply (IsBC.equiv (Submodule.equivMapOfInjective emb emb_inj (c.L i e))).of_comp
    have : RingHomCompTriple (algebraMap (W A) (K A)) (algebraMap (K A) (G A))
        (algebraMap (W A) (G A)) := ⟨(IsScalarTower.algebraMap_eq ..).symm⟩
    exact (isBC_latEntry ι (algebraMap (K A) (G A))).comp
      (isBC_toSL_iff.mpr ((chain_lattice c i e).isBaseChange (K A)))

private lemma step_iff {X : Type} (D : ℕ → X → X → Prop) (s : Step n E) (x y : E → X) :
    Step.Rel D s x y ↔
      (if s.down then D s.rank (x s.factor) (y s.factor) else D s.rank (y s.factor) (x s.factor)) ∧
      (∀ i, i ≠ s.factor → x i = y i) :=
  ⟨fun h => ⟨h.active, h.inactive⟩, fun h => ⟨h.1, h.2⟩⟩

lemma edge_iff {x y : Lats p n E A} {L M : E → LatSub} (s : Step n E)
    (hx : ∀ e, (x e).sub = (L e).map emb) (hy : ∀ e, (y e).sub = (M e).map emb) :
    Lats.Edge s x y ↔
    Step.Rel (IsModification (p : W A) WittVector.constantCoeff) s L M := by
  have he (e) : x e = y e ↔ L e = M e := by
    rw [← Lat.sub_injective.eq_iff, hx, hy,
      (Submodule.map_injective_of_injective emb_inj).eq_iff]
  simp only [Lats.Edge, step_iff, Lat.Down, hx, hy, mod_map
    (p : W A) WittVector.constantCoeff (emb (n := n)) emb_inj, he]

lemma emb_mem (v : ι → K A) (L : LatSub) :
    emb v ∈ L.map emb ↔ v ∈ L := by simp [Submodule.mem_map, emb_inj.eq_iff]

lemma emb_std (v : ι → K A) :
    emb v ∈ (Lat.std p n A).sub ↔ ∀ j, ∃ z, Laurent.of z = v j := by
  simp only [Lat.mem_std]
  refine forall_congr' fun j => exists_congr fun z => ?_
  rw [IsScalarTower.algebraMap_apply _ (K A)]
  exact inj.eq_iff

/-- A ghost lattice with columns in Laurent and spanning there. -/
structure Good (L : Lat p n A) : Prop where
  range : L.sub ≤ LinearMap.range emb
  spans (v : ι → K A) : ∃ m : ℕ, emb ((p : W A) ^ m • v) ∈ L.sub

lemma good_std : Good (Lat.std p n A) where
  range v hv := by
    choose z hz using Lat.mem_std.mp hv
    refine ⟨fun j => Laurent.of (z j), funext fun j => ?_⟩
    exact (IsScalarTower.algebraMap_apply _ _ _ _).symm.trans (hz j)
  spans v := by
    obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
      IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers (p : W A)) v
    exact ⟨m, (emb_std _).mpr hm⟩

omit [ZeroCast A p] [PerfectRing A p] in
lemma good_down {L M : Lat p n A} {r} (h : Lat.Down r L M) : Good L ↔ Good M := by
  constructor
  · intro g
    refine ⟨h.le.trans g.range, fun v => ?_⟩
    obtain ⟨m, hm⟩ := g.spans v
    use m + 1
    rw [pow_succ', mul_smul, map_smul]
    exact h.smul_mem hm
  · intro g
    refine ⟨fun v hv => ?_, fun v => (g.spans v).imp (fun _ h' => h.le h')⟩
    obtain ⟨w, hw⟩ := g.range (h.smul_mem hv)
    obtain ⟨z, rfl⟩ := (p_bijective (p := p) (A := A) _).2 w
    rw [map_smul] at hw
    exact ⟨z, (p_bijective _).1 hw⟩

variable (p w A) in
abbrev StdChains := {c : Chain p w A // c.src = Lats.std p n E A}

lemma good_all (c : StdChains p w A) (i : ℕ) (e : E) : Good (c.val.v i e) := by
  induction i with
  | zero =>
    rw [c.val.v_zero, c.property]
    exact good_std
  | succ i ih =>
    by_cases h : i < w.length
    · have edge := c.val.edge i h
      by_cases he : e = w[i].factor
      · subst e
        have := edge.active
        split at this
        · exact (good_down this).mp ih
        · exact (good_down this).mpr ih
      · rwa [← edge.inactive e he]
    · rwa [c.val.v_last (i+1) (by omega), ← c.val.v_last i (by omega)]

lemma all_map (c : StdChains p w A) (i : ℕ) (e : E) :
    (c.val.v i e).sub = ((c.val.v i e).sub.comap emb).map emb :=
  (Submodule.map_comap_eq_self (good_all c i e).range).symm

def descend (c : StdChains p w A) : Chains p w A where
  L i e := (c.val.v i e).sub.comap emb
  finiteProjective i e := by
    have h := (c.val.v i e).rank
    rw [all_map c i e] at h
    exact (h.equiv (Submodule.equivMapOfInjective emb emb_inj _).symm).toFiniteProjective
  spans i e := (good_all c i e).spans
  start e v := by
    rw [c.val.v_zero, c.property]
    exact emb_std v
  edge i h := (edge_iff _ (all_map c _) (all_map c _)).mp (c.val.edge i h)
  tail i h := by rw [c.val.v_last i h, c.val.v_last _ le_rfl]

def ascend (c : Chains p w A) : StdChains p w A :=
  ⟨{ v := send c
     src := send c 0
     tgt := send c w.length
     v_zero := rfl
     v_last := fun i h => funext fun e =>
       Lat.ext (congrArg (Submodule.map emb) (congrFun (c.tail i h) e))
     edge := fun i h => (edge_iff _ (fun _ => rfl) (fun _ => rfl)).mpr (c.edge i h)
  }, funext fun e => Lat.ext (by
       have h : (Lat.std p n A).sub.comap emb = c.L 0 e :=
         Submodule.ext fun _ => (emb_std _).trans (c.start e _).symm
       show (c.L 0 e).map emb = _
       rw [← h, Submodule.map_comap_eq_self good_std.range]
       rfl)⟩

def chains : StdChains p w A ≃ Chains p w A where
  toFun := descend
  invFun := ascend
  left_inv c := Subtype.ext (Path.ext fun i => funext fun e => Lat.ext (all_map c i e).symm)
  right_inv c := Chains.ext (funext fun i => funext fun e =>
    Submodule.comap_map_eq_of_injective emb_inj (c.L i e))

end Columns

variable {k : Type} [Field k] [CharP k p] [IsAlgClosed k]
  {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]

def point (c : StdChains p w A) : paths p k w A :=
  ⟨(Chain.pt c.val, ⟨⟩), show c.val.src.pt = latSpace.std p n E A from by
    rw [c.property, Lats.pt_std]⟩

lemma bij : Function.Bijective (point : StdChains p w A → _) := by
  constructor
  · intro x y h
    exact Subtype.ext (Chain.pt_bijective.1 (congrArg (fun z : paths _ _ _ A => z.val.1) h))
  · rintro ⟨⟨z, ⟨⟩⟩, h⟩
    obtain ⟨c, rfl⟩ := Chain.pt_bijective.2 z
    exact ⟨⟨c, Lats.pt_bijective.1 (h.trans Lats.pt_std.symm)⟩, rfl⟩

def fromPoint : paths p k w A ≃ StdChains p w A :=
  (Equiv.ofBijective point bij).symm

def path : paths p k w A ≃ Chains p w A :=
  fromPoint.trans chains

def vertex (y : paths p k w A) (i : ℕ) (e : E) : Lat p n A :=
  (fromPoint y).val.v i e

lemma pt_vertex (y : paths p k w A) (i : ℕ) (e : E) :
    (vertex y i e).pt = y.val.1.v i e :=
  congrArg (fun z => z.val.1.v i e) (fromPoint.symm_apply_apply y)

lemma vertex_sub (y : paths p k w A) (i : ℕ) (e : E) :
    (vertex y i e).sub = ((path y).L i e).map emb :=
  all_map _ _ _

lemma vertex_map (φ : A ⟶ B) (y : paths p k w A) (i : ℕ) (e : E) :
    vertex ((paths ..).map φ y) i e = Lat.map φ.hom.toRingHom (vertex y i e) := by
  apply Lat.pt_bijective.1
  rw [Lat.pt_map, pt_vertex, pt_vertex]
  rfl

private lemma match_equiv {C : Type} [CommRing C] [ZeroCast C p] [PerfectRing C p]
    (L : Submodule (W C) (ι → K C)) (M : Lat.Sub p n C)
    (h : M = L.map emb) : ∃ α : L ≃ₗ[W C] M, ∀ x, (α x).val = emb x.val := by
  subst M
  exact ⟨Submodule.equivMapOfInjective emb emb_inj L, fun _ => rfl⟩

lemma change_path (φ : A ⟶ B) (y : paths p k w A) (i e) :
    ∃ f : (path y).L i e →ₛₗ[WittVector.map (p := p) φ.hom.toRingHom]
        (path ((paths ..).map φ y)).L i e,
      IsBC f ∧ ∀ v j, (f v).val j = Laurent.map φ.hom.toRingHom (v.val j) := by
  obtain ⟨α, ha⟩ := match_equiv _ _ (vertex_sub y i e)
  have h := vertex_sub ((paths ..).map φ y) i e
  rw [vertex_map] at h
  obtain ⟨β, hb⟩ := match_equiv _ _ h
  refine ⟨_, (IsBC.equiv β.symm).comp ((Lat.isBC_baseMap ..).comp (IsBC.equiv α)), ?_⟩
  intro v j
  apply inj
  change emb ((β.symm (Lat.baseMap _ _ (α v))).val) j = _
  rw [← hb, β.apply_symm_apply, Lat.baseMap_apply, ha]
  exact Ghost.map_laurent _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Orbits.ConcreteModuli
