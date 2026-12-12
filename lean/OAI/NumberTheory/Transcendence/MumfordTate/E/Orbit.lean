module

public import OAI.NumberTheory.Transcendence.MumfordTate.E.OrbitDefs
public import OAI.NumberTheory.Transcendence.Torsion.Components
import Mathlib.Topology.Algebra.Module.Compact

/-!
# Integral spans and local spans

The certificate `OrbitCert ρ e W d` yields an identification of the
linear span of the orbit at every p with the same lattice summand W
after base change:

* integrally up to d;
* exactly over the local field (`local_eq`);
* exactly with complex coefficients at that prime (`std_eq`);
* exactly in reduction away from d (`mod_eq`).

Also: congruence description of the module, uniqueness of W, and
recovery of the module from all its reductions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open Matrix Function

lemma Summand.isClosed_over {n R : Type*} [DecidableEq n] [Fintype n]
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    (W : Summand n) : IsClosed (W.over R : Set (n → R)) := by
  rw [show (W.over R : Set (n → R)) =
      {x | W.proj.map (Int.castRingHom R) *ᵥ x = x} from Set.ext W.mem_over_proj]
  exact isClosed_eq (continuous_const.matrix_mulVec continuous_id) continuous_id

namespace MumfordTate.E

variable {G n : Type*} [Group G] [DecidableEq n] [Fintype n]
variable (ρ : G →* GL n ZHat) (e : n → ℤ)

lemma mem_orbitSpan (g : G) :
    (ρ g).val *ᵥ (Int.cast ∘ e) ∈ orbitSpan ρ e :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g, rfl⟩)

lemma int_mem_orbitSpan : Int.cast ∘ e ∈ orbitSpan ρ e := by
  simpa using mem_orbitSpan ρ e 1

lemma isClosed_orbitSpan : IsClosed (orbitSpan ρ e : Set (n → ZHat)) :=
  Submodule.isClosed_topologicalClosure _

variable {ρ e} in
lemma orbitSpan_le {V : Submodule ZHat (n → ZHat)} (hc : IsClosed (V : Set (n → ZHat)))
    (h : ∀ g, (ρ g).val *ᵥ (Int.cast ∘ e) ∈ V) :
    orbitSpan ρ e ≤ V :=
  Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr (Set.range_subset_iff.mpr h)) hc

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Ordinary span after mapping ρ to R. -/
def orbitAt (f : ZHat →+* R) : Submodule R (n → R) :=
  Submodule.span R (Set.range (fun g => (ρ g).val.map f *ᵥ (Int.cast ∘ e)))

def entrywise {ι : Type*} (u : R →+* S) : (ι → R) →ₛₗ[u] (ι → S) where
  toFun x := u ∘ x
  map_add' x y := funext (fun i => map_add u (x i) (y i))
  map_smul' c x := funext (fun i => map_mul u c (x i))

lemma map_orbit (f : ZHat →+* R) (g : G) :
    (ρ g).val.map f *ᵥ (Int.cast ∘ e) = f ∘ ((ρ g).val *ᵥ (Int.cast ∘ e)) := by
  rw [show (Int.cast ∘ e : n → R) = f ∘ (Int.cast ∘ e) from by ext; simp]
  symm; exact funext (fun i => RingHom.map_mulVec f _ _ i)

lemma mem_orbitAt (f : ZHat →+* R) (g : G) :
    (ρ g).val.map f *ᵥ (Int.cast ∘ e) ∈ orbitAt ρ e f :=
  Submodule.subset_span ⟨g, rfl⟩

lemma mem_orbitAt' (f : ZHat →+* R) (g : G) :
    f ∘ ((ρ g).val *ᵥ (Int.cast ∘ e)) ∈ orbitAt ρ e f := by
  rw [← map_orbit]
  exact mem_orbitAt ρ e f g

variable {ρ e}

lemma orbitAt_le {f : ZHat →+* R} {V : Submodule R (n → R)}
    (h : ∀ g, (ρ g).val.map f *ᵥ (Int.cast ∘ e) ∈ V) :
    orbitAt ρ e f ≤ V :=
  Submodule.span_le.mpr (Set.range_subset_iff.mpr h)

lemma orbitAt_le' {f : ZHat →+* R} {V : Submodule R (n → R)}
    (h : ∀ g, f ∘ ((ρ g).val *ᵥ (Int.cast ∘ e)) ∈ V) :
    orbitAt ρ e f ≤ V :=
  orbitAt_le (fun g => by rw [map_orbit]; exact h g)

lemma map_mem_orbitAt {f : ZHat →+* R} (u : R →+* S)
    {x : n → R} (hx : x ∈ orbitAt ρ e f) :
    u ∘ x ∈ orbitAt ρ e (u.comp f) := by
  suffices orbitAt ρ e f ≤ (orbitAt ρ e (u.comp f)).comap (entrywise u) from this hx
  exact orbitAt_le' (fun g => mem_orbitAt' ρ e (u.comp f) g)

variable (ρ e) in
lemma orbitAt_comp (f : ZHat →+* R) (u : R →+* S) :
    orbitAt ρ e (u.comp f) =
      Submodule.span S ((fun x => u ∘ x) '' (orbitAt ρ e f : Set (n → R))) := by
  apply le_antisymm
  · exact orbitAt_le' (fun g => Submodule.subset_span ⟨_, mem_orbitAt' ρ e f g, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact map_mem_orbitAt u hx

lemma orbitAt_baseChange {f : ZHat →+* R} {W : Summand n}
    (h : orbitAt ρ e f = W.over R) (u : R →+* S) :
    orbitAt ρ e (u.comp f) = W.over S := by
  rw [orbitAt_comp, W.over_eq_span_map u, h]

lemma orbitAt_stable (f : ZHat →+* R) (g : G) {x : n → R} (hx : x ∈ orbitAt ρ e f) :
    (ρ g).val.map f *ᵥ x ∈ orbitAt ρ e f := by
  suffices orbitAt ρ e f ≤ (orbitAt ρ e f).comap ((ρ g).val.map f).mulVecLin from this hx
  refine orbitAt_le (fun g' => ?_)
  rw [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, ← Matrix.map_mul,
    ← Units.val_mul, ← map_mul]
  exact mem_orbitAt ρ e f _

lemma orbitSpan_stable (g : G) {x : n → ZHat} (hx : x ∈ orbitSpan ρ e) :
    (ρ g).val *ᵥ x ∈ orbitSpan ρ e := by
  suffices orbitSpan ρ e ≤ (orbitSpan ρ e).comap (ρ g).val.mulVecLin from this hx
  refine orbitSpan_le ?_ (fun g' => ?_)
  · exact (isClosed_orbitSpan ρ e).preimage
      (continuous_const.matrix_mulVec continuous_id)
  · rw [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, ← Units.val_mul, ← map_mul]
    exact mem_orbitSpan ρ e _

lemma image_orbitSpan [TopologicalSpace R] {f : ZHat →+* R}
    (hc : Continuous f) (ho : IsClosed (orbitAt ρ e f : Set (n → R)))
    {x : n → ZHat} (hx : x ∈ orbitSpan ρ e) :
    f ∘ x ∈ orbitAt ρ e f := by
  suffices orbitSpan ρ e ≤ (orbitAt ρ e f).comap (entrywise f) from this hx
  exact orbitSpan_le (ho.preimage (continuous_pi (fun i => hc.comp (continuous_apply i))))
    (fun g => mem_orbitAt' ρ e f g)

lemma proj_mem_orbitAt (p : Nat.Primes) {x : n → ZHat} (hx : x ∈ orbitSpan ρ e) :
    ZHat.proj p ∘ x ∈ orbitAt ρ e (ZHat.proj p) :=
  image_orbitSpan (ZHat.continuous_proj p)
    (Submodule.isCompact_of_fg (IsNoetherian.noetherian _)).isClosed hx

lemma local_mem_orbitAt (p : Nat.Primes) {x : n → ZHat} (hx : x ∈ orbitSpan ρ e) :
    ZHat.localMap p ∘ x ∈ orbitAt ρ e (ZHat.localMap p) := by
  unfold ZHat.localMap
  exact map_mem_orbitAt (f := ZHat.proj p) PadicInt.Coe.ringHom (proj_mem_orbitAt p hx)

lemma std_mem_orbitAt (p : Nat.Primes) {x : n → ZHat} (hx : x ∈ orbitSpan ρ e) :
    ZHat.std p ∘ x ∈ orbitAt ρ e (ZHat.std p) := by
  unfold ZHat.std
  exact map_mem_orbitAt (f := ZHat.proj p) (Arith.Local.stdEmbInt p.val) (proj_mem_orbitAt p hx)

lemma mod_mem_orbitAt (k : ℕ) [NeZero k] {x : n → ZHat} (hx : x ∈ orbitSpan ρ e) :
    ZHat.mod k ∘ x ∈ orbitAt ρ e (ZHat.mod k) :=
  image_orbitSpan (ZHat.continuous_mod k) (isClosed_discrete _) hx

lemma lift_orbitAt {f : ZHat →+* R} (hf : Surjective f)
    {x : n → R} (hx : x ∈ orbitAt ρ e f) :
    ∃ y ∈ orbitSpan ρ e, f ∘ y = x := by
  let : RingHomSurjective f := ⟨hf⟩
  have : orbitAt ρ e f ≤ (orbitSpan ρ e).map (entrywise f) :=
    orbitAt_le' (fun g => Submodule.mem_map.mpr ⟨_, mem_orbitSpan ρ e g, rfl⟩)
  exact Submodule.mem_map.mp (this hx)

omit [DecidableEq n] [Fintype n] in
lemma closed_mem_of_mod {V : Set (n → ZHat)} (hcV : IsClosed V) {x : n → ZHat}
    (h : ∀ k : ℕ+, ∃ y ∈ V, ZHat.mod k ∘ y = ZHat.mod k ∘ x) :
    x ∈ V := by
  let s (k : ℕ+) := V ∩ {y | ZHat.mod k ∘ y = ZHat.mod k ∘ x}
  have hc k : IsClosed (s k) :=
    hcV.inter (isClosed_eq
      (continuous_pi (fun i => (ZHat.continuous_mod _).comp (continuous_apply i)))
      continuous_const)
  obtain ⟨y, hy⟩ := ZHat.exists_all_pnat s hc h (fun _ _ d _ hz =>
    ⟨hz.1, funext (fun i => ZHat.mod_eq_of_dvd d (congrFun hz.2 i))⟩)
  have e : y = x := funext (fun i => ZHat.eq_of_mod (fun k _ =>
    congrFun (hy ⟨k, NeZero.pos k⟩).2 i))
  exact e ▸ (hy 1).1

lemma mem_orbitSpan_of_mod {x : n → ZHat}
    (h : ∀ k : ℕ+, ZHat.mod k ∘ x ∈ orbitAt ρ e (ZHat.mod k)) :
    x ∈ orbitSpan ρ e :=
  closed_mem_of_mod (isClosed_orbitSpan ρ e) (fun k =>
    lift_orbitAt (ZHat.surjective_mod _) (h k))

namespace OrbitCert

variable {W : Summand n} {d : ℕ} (h : OrbitCert ρ e W d)
include h

lemma int_mem : e ∈ W.over ℤ :=
  (W.map_mem_over_iff (Int.castRingHom ZHat) Int.cast_injective e).mp
    (h.upper (int_mem_orbitSpan ρ e))

lemma upperAt (f : ZHat →+* R) : orbitAt ρ e f ≤ W.over R :=
  orbitAt_le' (fun g => W.map_mem_over f (h.upper (mem_orbitSpan ρ e g)))

lemma lowerAt (f : ZHat →+* R)
    (hf : ∀ x ∈ orbitSpan ρ e, f ∘ x ∈ orbitAt ρ e f)
    {x : n → R} (hx : x ∈ W.over R) :
    d • x ∈ orbitAt ρ e f := by
  suffices W.over R ≤ (orbitAt ρ e f).comap (d • (LinearMap.id : (n → R) →ₗ[R] _)) from this hx
  refine W.over_le_of f (fun y hy => ?_)
  change d • (f ∘ y) ∈ orbitAt ρ e f
  rw [show d • (f ∘ y) = f ∘ (d • y) from funext (fun i => (map_nsmul f _ _).symm)]
  exact hf _ (h.lower hy)

lemma eqAt (f : ZHat →+* R)
    (hf : ∀ x ∈ orbitSpan ρ e, f ∘ x ∈ orbitAt ρ e f) (hd : IsUnit (d : R)) :
    orbitAt ρ e f = W.over R := by
  refine le_antisymm (h.upperAt f) (fun x hx => ?_)
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv'.mp hd
  rw [← one_smul R x, ← hu, mul_smul, Nat.cast_smul_eq_nsmul]
  exact Submodule.smul_mem _ _ (h.lowerAt f hf hx)

lemma proj_lower (p : Nat.Primes) {x : n → ℤ_[p.val]} (hx : x ∈ W.over ℤ_[p.val]) :
    d • x ∈ orbitAt ρ e (ZHat.proj p) :=
  h.lowerAt _ (fun _ => proj_mem_orbitAt p) hx

lemma mod_lower (k : ℕ) [NeZero k] {x : n → ZMod k} (hx : x ∈ W.over (ZMod k)) :
    d • x ∈ orbitAt ρ e (ZHat.mod k) :=
  h.lowerAt _ (fun _ => mod_mem_orbitAt k) hx

lemma mod_eq (k : ℕ) [NeZero k] (hd : IsUnit (d : ZMod k)) :
    orbitAt ρ e (ZHat.mod k) = W.over (ZMod k) :=
  h.eqAt _ (fun _ => mod_mem_orbitAt k) hd

lemma proj_eq (p : Nat.Primes) (hd : IsUnit (d : ℤ_[p.val])) :
    orbitAt ρ e (ZHat.proj p) = W.over ℤ_[p.val] :=
  h.eqAt _ (fun _ => proj_mem_orbitAt p) hd

lemma local_eq (p : Nat.Primes) :
    orbitAt ρ e (ZHat.localMap p) = W.over ℚ_[p.val] :=
  h.eqAt _ (fun _ => local_mem_orbitAt p)
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr h.d_pos.ne'))

lemma std_eq (p : Nat.Primes) :
    orbitAt ρ e (ZHat.std p) = W.over ℂ :=
  h.eqAt _ (fun _ => std_mem_orbitAt p)
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr h.d_pos.ne'))

lemma unique {W' : Summand n} {d' : ℕ} (h' : OrbitCert ρ e W' d') :
    W.over R = W'.over R :=
  Summand.over_eq ((h.std_eq ⟨2, Nat.prime_two⟩).symm.trans (h'.std_eq _))

lemma congr {W' : Summand n} (heq : W.over ℤ = W'.over ℤ) :
    OrbitCert ρ e W' d :=
  ⟨h.d_pos, fun _ hx => h.lower (Summand.over_le heq.ge hx),
    h.upper.trans (Summand.over_le heq.le)⟩

lemma multiple {k : ℕ} (hk : 0 < k) (hd : d ∣ k) :
    OrbitCert ρ e W k := by
  obtain ⟨c, rfl⟩ := hd
  exact ⟨hk, fun x hx => by rw [mul_smul]; exact h.lower (nsmul_mem hx _), h.upper⟩

/-- Congruence description inside the saturated submodule. -/
lemma mem_iff [NeZero d] (x : n → ZHat) :
    x ∈ orbitSpan ρ e ↔
      x ∈ W.over ZHat ∧ ZHat.mod d ∘ x ∈ orbitAt ρ e (ZHat.mod d) := by
  refine ⟨fun hx => ⟨h.upper hx, mod_mem_orbitAt d hx⟩, ?_⟩
  rintro ⟨hx, hx'⟩
  obtain ⟨y, hy, hy'⟩ := lift_orbitAt (ZHat.surjective_mod d) hx'
  choose z hz using fun i => (ZHat.mod_eq d _ _).mp (congrFun hy'.symm i)
  have eq : x - y = d • z := by
    funext i; rw [Pi.smul_apply, nsmul_eq_mul]; exact hz i
  have hxy : mv W.proj (x - y) = x - y :=
    (W.over ZHat).sub_mem hx (h.upper hy)
  rw [← sub_add_cancel x y, ← hxy, eq, mv_nsmul]
  exact (orbitSpan ρ e).add_mem (h.lower (W.mem_proj z)) hy

lemma stable (g : G) {x : n → ZHat} (hx : x ∈ W.over ZHat) :
    (ρ g).val *ᵥ x ∈ W.over ZHat := by
  have hp := W.mem_over.mp (h.upper (orbitSpan_stable g (h.lower hx)))
  rw [Summand.Mem, ← mv_eq_mulVec, mv_nsmul, mv_nsmul] at hp
  exact nsmul_right_injective h.d_pos.ne' hp

lemma stable_map (f : ZHat →+* R) (g : G) {x : n → R} (hx : x ∈ W.over R) :
    (ρ g).val.map f *ᵥ x ∈ W.over R := by
  suffices W.over R ≤ (W.over R).comap ((ρ g).val.map f).mulVecLin from this hx
  refine W.over_le_of f (fun y hy => ?_)
  rw [Submodule.mem_comap, mulVecLin_apply,
    show (ρ g).val.map f *ᵥ (f ∘ y) = f ∘ ((ρ g).val *ᵥ y)
      from funext (fun i => (RingHom.map_mulVec f _ y i).symm)]
  exact W.map_mem_over f (h.stable g hy)

end OrbitCert
end MumfordTate.E
end OAI.NumberTheory.Transcendence
