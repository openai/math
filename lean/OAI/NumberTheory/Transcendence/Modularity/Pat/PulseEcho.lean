module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.PulseFrame
public import OAI.NumberTheory.Transcendence.Modularity.Pat.PulseSound
import OAI.NumberTheory.Transcendence.Modularity.TesterFrob

/-!
# On clean symbols: tester action, trace, and integral script realization

Tester acts on packet summands by corresponding scalar. Via Frobenius
density, on any bounded weights and level these scalars are realized
simultaneously by a tame script over the tester coefficient ring.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Nat (Primes)
open Filter

namespace OAI.NumberTheory.Transcendence.Modularity.Pat.Pulse

open Arith Arith.Local GLAd
open scoped CScalar

/-! ## Weights and level finite sets -/

variable {p : Primes} {ρ : Res p} {s : Signs} {m i : ℕ}

def weight (j : Rows ρ) : ℕ × ℕ := (j.val.m, j.val.i)

/-- Row set fixed weight and level. -/
def flock (ρ : Res p) (w : Set (ℕ × ℕ)) (H : Subgroup GLAd) : Set (Rows ρ) :=
  {j | weight j ∈ w ∧ j.val.gl.Fixed H ≠ ⊥}

theorem flock_finite [Packets] {w} (hw : w.Finite)
    {H : Subgroup GLAd} (ho : IsOpen (H : Set GLAd)) :
    (flock ρ w H).Finite := by
  refine Set.Finite.subset (s := Subtype.val ⁻¹' ⋃ x ∈ w,
    (form x.2 '' {f : NF x.1 | (form x.2 f).gl.Fixed H ≠ ⊥})) ?_ ?_
  · exact (hw.biUnion (fun x _ => (packets_fixed_finite _ _ H ho).image _)).preimage
      Subtype.val_injective.injOn
  · exact fun j h => Set.mem_iUnion₂.mpr ⟨_, h.1, j.val.f, h.2, rfl⟩

variable {t : Test ℂ GLAd}

abbrev singleMult (ρ : Res p) (s : Signs) (t : Test ℂ GLAd) (m i : ℕ) :=
  rowsMult ρ {(m,i)} (signedMult p t s)

def line (f : Seen ρ t m i) : Rows ρ :=
  ⟨form i f.val, f.prop.2⟩

theorem line_injective : Function.Injective (line (ρ := ρ) (t := t) (m := m) (i := i)) := by
  intro f g e
  have := (Entry.mk.inj (congrArg Subtype.val e)).2.2
  exact Subtype.ext (eq_of_heq this)

theorem line_cover [Packets] :
    Function.support (singleMult ρ s t m i) ⊆
      Set.range (line (ρ := ρ) (t := t) (m := m) (i := i)) := by
  rintro ⟨⟨n,l,f⟩,hf⟩ hm
  change singleMult _ _ _ _ _ _ ≠ 0 at hm
  rw [singleMult, rowsMult] at hm
  split at hm
  · rename_i he
    obtain ⟨rfl,rfl⟩ : n = m ∧ l = i := Prod.mk.inj (Finset.mem_singleton.mp he)
    exact ⟨⟨f,audible_signed hm,hf⟩,rfl⟩
  · contradiction

theorem singleMult_finite [Packets] :
    (Function.support (singleMult ρ s t m i)).Finite :=
  (Set.finite_range _).subset line_cover

/-! ## Diagonal endomorphism -/

private theorem trace_pi {I : Type} [Fintype I] {V : I → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, Module.Finite ℂ (V i)]
    (u : Module.End ℂ (∀ i, V i)) (f : I → ℂ)
    (h : ∀ x i, u x i = f i • x i) :
    LinearMap.trace ℂ _ u = ∑ i, (Module.finrank ℂ (V i) : ℂ) * f i := by
  classical
  have he : u = ∑ i, f i • (LinearMap.single ℂ V i).comp (LinearMap.proj i) := by
    refine LinearMap.ext fun x => funext fun i => ?_
    simp [LinearMap.sum_apply, h]
    rw [Fintype.sum_eq_single i,Pi.single_eq_same]
    intro j hj
    rw [Pi.single_eq_of_ne (Ne.symm hj),smul_zero]
  rw [he,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.trace_comp_comm']
  have hu : (LinearMap.proj i).comp (LinearMap.single ℂ V i) = 1 :=
    LinearMap.ext (fun _ => by simp)
  rw [hu,LinearMap.trace_one,smul_eq_mul,mul_comm]

def diagHom {I J : Type} (V : I → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (g : I → J) :
    (J → ℂ) →ₐ[ℂ] Module.End ℂ (∀ i, V i) where
  toFun f := LinearMap.pi fun k => f (g k) • LinearMap.proj k
  map_add' _ _ := LinearMap.ext fun _ => funext fun _ => add_smul ..
  map_zero' := LinearMap.ext fun _ => funext fun _ => zero_smul ..
  map_one' := LinearMap.ext fun _ => funext fun _ => one_smul ..
  map_mul' _ _ := LinearMap.ext fun _ => funext fun _ => mul_smul ..
  commutes' _ := rfl

variable {D : Type} [Fintype D] [DecidableEq D]

section

variable {I J : Type} {V : I → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    {M : Type} [AddCommGroup M] [Module ℂ M]

def diagMat (g : I → J) (e : (∀ i, V i) ≃ₗ[ℂ] M) (b : Module.Basis D ℂ M) :
    (J → ℂ) →ₐ[ℂ] Matrix D D ℂ :=
  (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp
    ((e.conjAlgEquiv ℂ).toAlgHom.comp (diagHom V g))

variable (g : I → J) (e : (∀ i, V i) ≃ₗ[ℂ] M) (b : Module.Basis D ℂ M) (f : J → ℂ)

theorem diagMat_entry (l k) (x : ∀ i, V i) (hx : e x = b k) :
    diagMat g e b f l k = b.repr (e (fun i => f (g i) • x i)) l := by
  change LinearMap.toMatrix b b (e.conj (diagHom V g f)) l k = _
  rw [LinearMap.toMatrix_apply, ← hx, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  rfl

theorem diagMat_sheet {U : Type} {N : Submodule ℂ (Sheet m U ℂ)}
    (e : (∀ i, V i) ≃ₗ[ℂ] N)
    {d : D → Coord m U} {v} (b : SheetBasis d v N) (f : J → ℂ)
    (T : Sheet m U ℂ → Sheet m U ℂ)
    (ht : ∀ x, (e (fun i => f (g i) • x i)).val = T (e x).val)
    (l k) :
    diagMat g e b.basis f l k = (d l).get (T (v k)) := by
  obtain ⟨x,hx⟩ := e.surjective (b.basis k)
  rw [diagMat_entry _ _ _ _ _ _ x hx, b.basis_rev, ht, hx, b.basis_val]

theorem diagMat_trace [Fintype I] (h : ∀ i, Module.Finite ℂ (V i)) :
    (diagMat g e b f).trace = ∑ i, (Module.finrank ℂ (V i) : ℂ) * f (g i) := by
  change (LinearMap.toMatrix b b (e.conj (diagHom V g f))).trace = _
  rw [← LinearMap.trace_eq_matrix_trace,LinearMap.trace_conj']
  exact trace_pi _ _ (fun _ _ => rfl)

end

variable [Packets]

section

variable (E : EichlerMap p m i)

def stageEquiv (ρ : Res p) (s : Signs) (t : Test ℂ GLAd) :
    Stage ρ s t m i ≃ₗ[ℂ] clean E ρ s t :=
  LinearEquiv.ofInjective _ (play_injective E)

variable {d : D → Coord m t.IX} {v} (b : SheetBasis d v (clean E ρ s t))

def echo : (Rows ρ → ℂ) →ₐ[ℂ] Matrix D D ℂ :=
  diagMat (fun k => line k.1) (stageEquiv E ρ s t) b.basis

theorem echo_trace (f : Rows ρ → ℂ) :
    (echo E b f).trace = ∑ᶠ j, (2 : ℂ) * singleMult ρ s t m i j * f j := by
  rw [echo,diagMat_trace (h := fun _ => pieceFinite),
    Fintype.sum_prod_type,
    finsum_equals (line_injective (t := t) (m := m) (i := i))]
  · refine Finset.sum_congr rfl fun x _ => ?_
    change (∑ _ : Fin 2, ((signedMult p t s (line x).val : ℕ) : ℂ) * f (line x)) = _
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
      singleMult,rowsMult,ite_eq_left (by exact Finset.mem_singleton_self _),mul_assoc]
  · exact fun j hj => (line_cover (s := s)) (fun h => hj (by simp [h]))

theorem sound_play {f : Rows ρ → ℂ} {z : Script ℂ}
    (hz : z ∈ Weight.tame p)
    (hf : ∀ j, weight j = (m,i) → ∀ u ∈ j.val.gl.Fixed t.ker,
      Weight.act j.val.gl z u = f j • u)
    (x : Stage ρ s t m i) :
    play E ρ s t (fun k => f (line k.1) • x k) = sound z (play E ρ s t x) := by
  rw [play_apply, play_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, sound_atom E hz]
  exact congrArg _ (funext fun c => (hf (line k.1) rfl _
    (cols_fixed (allowed_read (x k)).cols c)).symm)

theorem echo_entry {f : Rows ρ → ℂ} {z : Script ℂ}
    (hz : z ∈ Weight.tame p)
    (hf : ∀ j, weight j = (m,i) → ∀ u ∈ j.val.gl.Fixed t.ker,
      Weight.act j.val.gl z u = f j • u)
    (l k) :
    echo E b f l k = (d l).get (sound z (v k)) := by
  exact diagMat_sheet (fun k => line k.1) (stageEquiv E ρ s t) b f (sound z)
    (fun x => sound_play E hz hf x) l k

end

/-! ## Script realization

Compare Weight.simultaneous; here it's important to take coefficients
in the *same ring as the tester's*.
-/

open MonoidAlgebra

variable {O : Type} [CommRing O] [Algebra O (OBar p)]

abbrev ocast (p : Primes) (O : Type) [CommRing O] [Algebra O (OBar p)] : O →+* ℂ :=
  (oToC p).comp (algebraMap _ _)

abbrev recite (p : Primes) {O : Type} [CommRing O] [Algebra O (OBar p)] :
    Script O →+* Script ℂ :=
  revise (ocast p O)

variable {H : Subgroup GLAd}

def attainable (O : Type) [CommRing O] [Algebra O (OBar p)]
    (H : Subgroup GLAd) (S : Set (Rows ρ)) : Subalgebra O (S → OBar p) where
  carrier := {f | ∃ z : Script O, recite p z ∈ Weight.tame p ∧
    ∀ j : S, ∀ v ∈ j.val.val.gl.Fixed H,
      Weight.act j.val.val.gl (recite p z) v = oToC p (f j) • v}
  add_mem' := by
    rintro _ _ ⟨z,hz,h⟩ ⟨w,hw,k⟩
    refine ⟨z+w,by rw [map_add]; exact add_mem hz hw, fun j v hv => ?_⟩
    rw [map_add,map_add,LinearMap.add_apply,h _ _ hv,k _ _ hv,Pi.add_apply,map_add,add_smul]
  mul_mem' := by
    rintro _ _ ⟨z,hz,h⟩ ⟨w,hw,k⟩
    refine ⟨z*w,by rw [map_mul]; exact mul_mem hz hw, fun j v hv => ?_⟩
    rw [map_mul,map_mul,Module.End.mul_apply,k _ _ hv,map_smul,h _ _ hv,Pi.mul_apply,
      map_mul,smul_smul,mul_comm]
  algebraMap_mem' x := by
    refine ⟨x • 1,?_,?_⟩
    · rw [recite,revise_smul,map_one]
      exact (Weight.tame p).smul_mem (one_mem _) _
    · intro j v hv
      rw [recite,revise_smul,map_one,map_smul,map_one]
      rfl

section
omit [Packets]

variable (O)

theorem T_recitable (q : Primes) :
    Weight.TOp q ∈ Set.range (recite p (O := O)) := by
  change _ ∈ RingHom.range _
  apply add_mem
  · exact sum_mem (fun _ _ => ⟨_,revise_of _ _⟩)
  · exact ⟨_,revise_of _ _⟩

theorem g_recitable (q : Primes) (g : GLq q) :
    Weight.locOp g ∈ Set.range (recite p (O := O)) := ⟨_,revise_of _ _⟩

end

abbrev Family (ρ : Res p) := Rows ρ → GR GQ (OBar p)

def Attaches (r : Family ρ) : Prop :=
  ∀ j : Rows ρ, j.val.Attached ρ (r j)

def singOut (O : Type) [CommRing O] [Algebra O (OBar p)] (r : Family ρ) :
    tester O r →+* (Rows ρ → ℂ) :=
  RingHom.pi fun j => (oToC p).comp (tester.eval O r j).toRingHom

variable [FrobeniusDensity] [Algebra ℤ_[p] O] [IsScalarTower ℤ_[p] O (OBar p)]
variable {w : Set (ℕ × ℕ)} {r : Family ρ}

theorem attainable_all (hr : Attaches r)
    (hw : w.Finite) (ho : IsOpen (H : Set GLAd)) :
    tester O (r ∘ (Subtype.val : flock ρ w H → Rows ρ)) ≤ attainable O H (flock ρ w H) := by
  have : Finite (flock ρ w H) := (flock_finite hw ho).to_subtype
  apply tester.le_of_frob (fun _ => (hr _).continuous)
  filter_upwards [R.eventually_single GLq.K (ho.mem_nhds H.one_mem), eventually_cofinite_ne p]
    with q hq hp
  have good (j : flock ρ w H) : j.val.val.Good q :=
    Entry.good_of_gl _ ((bot_lt_iff_ne_bot.mpr j.prop.2).trans_le (fixed_le_fixedAt _ hq)).ne'
  constructor
  · obtain ⟨z,ez⟩ := T_recitable (p := p) O q
    refine ⟨z,ez.symm ▸ (Weight.TOp_mem hp).1, fun j v hv => ?_⟩
    rw [ez,Weight.act_TOp,Entry.T_gl _ (fixed_le_fixedAt _ hq hv),
      ← (hr j.val).trace_frob hp (good j)]
    rfl
  · obtain ⟨z,ez⟩ := g_recitable (p := p) O q (GLq.z q (GLq.πq q))
    have ew : recite p ((q.val : O) • z) =
        (q.val : ℂ) • Weight.locOp (GLq.z q (GLq.πq q)) := by
      rw [← ez,recite,revise_smul,map_natCast]
    refine ⟨_,ew.symm ▸ (Weight.tame p).smul_mem (Weight.locOp_mem hp _).1 _, fun j v _ => ?_⟩
    rw [ew,map_smul,LinearMap.smul_apply,Weight.act_locOp, ← GLq.S,
      Entry.S_gl _ (good j),smul_smul, ← (hr j.val).det_frob hp (good j)]
    rfl

/-- Realize tester scalars on a level, finite set of weights. -/
theorem script (hr : Attaches r)
    (hw : w.Finite) (ho : IsOpen (H : Set GLAd)) (x : tester O r) :
    ∃ z : Script O, recite p z ∈ Weight.tame p ∧
      ∀ j, weight j ∈ w → ∀ v ∈ j.val.gl.Fixed H,
        Weight.act j.val.gl (recite p z) v = singOut O r x j • v := by
  obtain ⟨z,hz,h⟩ := attainable_all hr hw ho
    (tester.reindex_mem O r x _)
  refine ⟨z,hz,fun j hw v hv => ?_⟩
  by_cases he : j.val.gl.Fixed H = ⊥
  · rw [he,Submodule.mem_bot] at hv
    rw [hv, map_zero, smul_zero]
  exact h ⟨j,hw,he⟩ v hv

end OAI.NumberTheory.Transcendence.Modularity.Pat.Pulse
