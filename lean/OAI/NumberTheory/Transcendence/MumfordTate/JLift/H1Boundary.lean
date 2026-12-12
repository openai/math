module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.H1Independence
public import OAI.NumberTheory.Transcendence.Arith.LocalTate.Inequality

/-!
# Counting boundaries

For the positive slope argument we compare subspaces of crossed homomorphisms
with coefficients twisted by a scalar period L. View as cycle-valued via L.

* Plus space: require becoming a boundary at first-order jets (i.e., mod t).
* Boundary space: actually a boundary in cycles, up to the Kummer term.
  This is contained in plus.
* There is a dimension lower bound on boundary space by independence
  and jet interpolation.
* To prove our goal it's enough to prove the spaces equal.
* We can shrink the group (descent by uniqueness).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.FF.H1

open Arith.Local Deep Matrix Model Period Module
open Arith

variable {p : ℕ} [Fact p.Prime] {M : Model p} {h : ℕ}
variable {w : Type} [Fintype w] [DecidableEq w]
variable {G : Subgroup (GQp p)} {d : ℤ}

local notation "D" => (w → M.E h)
local notation "X" => (w → M.C h)

namespace Rep

variable (W : Rep M h G w) (l : Log p)

def AtJet (i : ZMod h) (n : ℕ) (z : G → X) : Prop :=
  ∃ b, ∀ g, jetVec M i n (z g) = W.actJ i n g b - b

structure Good (d : ℤ) (z : G → X) : Prop where
  cont : Continuous z
  mul : ∀ g k, z (g*k) = z g + W.act g (z k)
  sect : ∀ g, Sect d (z g)
  mod_t : ∀ i, W.AtJet i 1 z

def goodSpace (d : ℤ) : Submodule ℚ_[p] (G → X) where
  carrier := {z | W.Good d z}
  zero_mem' := ⟨continuous_const, by simp, fun _ => Sect.zero,
    fun _ => ⟨0, by simp⟩⟩
  add_mem' := by
    intro y z (hy : W.Good _ y) (hz : W.Good _ z)
    refine ⟨hy.cont.add hz.cont, fun g k => ?_,
      fun _ => (hy.sect _).add (hz.sect _), fun i => ?_⟩
    · simp only [Pi.add_apply, hy.mul, hz.mul, map_add]
      abel
    obtain ⟨a, ha⟩ := hy.mod_t i
    obtain ⟨b, hb⟩ := hz.mod_t i
    exact ⟨a + b, fun _ => by rw [Pi.add_apply, map_add, ha, hb, map_add]; abel⟩
  smul_mem' := by
    intro c y (hy : W.Good _ y)
    refine ⟨continuous_const.smul hy.cont, fun g k => ?_, fun _ => (hy.sect _).smul c,
      fun i => ?_⟩
    · simp only [Pi.smul_apply, hy.mul, map_smul, smul_add]
    obtain ⟨a, ha⟩ := hy.mod_t i
    exact ⟨c • a, fun _ => by rw [Pi.smul_apply, map_smul, ha, map_smul, smul_sub]⟩

def allowed (d : ℤ) : Submodule ℚ_[p] D :=
  if d = h then W.fixed else ⊥

lemma mem_allowed (v) :
    v ∈ W.allowed d ↔ v ∈ W.fixed ∧ (d ≠ h → v = 0) := by
  by_cases h : d = h
  · simp [allowed, h]
  rw [allowed, ite_eq_right h, Submodule.mem_bot]
  exact ⟨by rintro rfl; exact ⟨W.fixed.zero_mem, fun _ => rfl⟩, fun e => e.2 h⟩

def potentials (d : ℤ) : Submodule ℚ_[p] (X × D) where
  carrier := {s | Sect d s.1 ∧ s.2 ∈ W.allowed d}
  zero_mem' := ⟨Sect.zero, (W.allowed d).zero_mem⟩
  add_mem' hs ht := ⟨hs.1.add ht.1, (W.allowed d).add_mem hs.2 ht.2⟩
  smul_mem' c _ hs := ⟨hs.1.smul c, (W.allowed d).smul_mem c hs.2⟩

variable [NeZero h]

def boundary : (X × D) →ₗ[ℚ_[p]] (G → X) where
  toFun s g := W.act g s.1 - s.1 + l.κ g.val • (T M h).V s.2
  map_add' s t := by
    funext g; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, smul_add]; abel
  map_smul' c s := by
    funext g; simp [smul_add, smul_sub, smul_comm _ c]

lemma boundary_apply (x v g) :
    W.boundary l (x,v) g = W.act g x - x + l.κ g.val • (T M h).V v := rfl

def solved (d : ℤ) : Submodule ℚ_[p] (G → X) :=
  (W.potentials d).map (W.boundary l)

lemma mem_solved (z) :
    z ∈ W.solved l d ↔ ∃ x v, Sect d x ∧ v ∈ W.fixed ∧ (d ≠ h → v = 0) ∧
      ∀ g, z g = W.act g x - x + l.κ g.val • (T M h).V v := by
  constructor
  · rintro ⟨⟨x,v⟩, hs, rfl⟩
    obtain ⟨hv, hd⟩ := (W.mem_allowed _).mp hs.2
    exact ⟨x, v, hs.1, hv, hd, fun g => W.boundary_apply ..⟩
  · rintro ⟨x, v, hx, hv, hd, he⟩
    exact ⟨(x,v), ⟨hx, (W.mem_allowed _).mpr ⟨hv,hd⟩⟩, (funext he).symm⟩

lemma cobdry (x : X) (hx : Sect d x) : (fun g => W.act g x - x) ∈ W.solved l d :=
  (W.mem_solved ..).mpr ⟨x, 0, hx, W.fixed.zero_mem, fun _ => rfl, by simp⟩

omit [Fintype w] [DecidableEq w] in
private lemma T_sect {v : D} (hv : d ≠ h → v = 0) :
    Sect d ((T M h).V v) := by
  by_cases he : d = h
  · rw [he]
    exact (T M h).V_sect v
  rw [hv he, map_zero]
  exact Sect.zero

lemma slice_continuous {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : A → B → B) (cf : Continuous (fun s : A × B => f s.1 s.2)) (x : B) :
    Continuous (fun g => f g x) := cf.comp (continuous_id.prodMk continuous_const)

lemma solved_good : W.solved l d ≤ W.goodSpace d := by
  intro z hz
  obtain ⟨x,v,hx,hv,hd,he⟩ := (W.mem_solved ..).mp hz
  refine ⟨?_, fun g k => ?_, fun g => ?_, fun i => ⟨jetVec M i 1 x, fun g => ?_⟩⟩

  · rw [show z = _ from funext he]
    have ca : Continuous (fun g => W.act g x) :=
      slice_continuous (fun g x => W.act g x) W.act_continuous x
    exact (ca.sub continuous_const).add
      ((l.cont.comp' continuous_subtype_val).smul continuous_const)
  · rw [he, he, he, Subgroup.coe_mul, l.cocycle, act_mul, map_add, map_sub, map_smul,
      period_equiv, cyclo_op, hv g, map_smul, add_smul, mul_smul]
    abel
  · rw [he]
    exact ((W.act_sect _ hx).sub hx).add ((T_sect hd).smul _)
  · have h0 : jetVec M i 1 ((T M h).V v) = 0 := (T M h).jet_V v i
    rw [he, map_add, map_sub, jet_equiv, map_smul, h0, smul_zero, add_zero]

private lemma boundary_zero (hd : 0 < d) (hu : W.Unram)
    (s) (hs : s ∈ W.potentials d) (he : W.boundary l s = 0) : s = 0 := by
  obtain ⟨x,v⟩ := s
  have h (g) : W.act g x - x = l.κ g.val • (T M h).V (-v) := by
    rw [map_neg, smul_neg, ← add_eq_zero_iff_eq_neg]
    exact congrFun he g
  have hv := ((W.mem_allowed _).mp hs.2).1
  obtain rfl : v = 0 := neg_eq_zero.mp (W.detect l hu x hs.1 _ (W.fixed.neg_mem hv) h)
  exact Prod.ext (W.vanish hu x hs.1 hd.ne' (by simpa [sub_eq_zero] using h)) rfl

/-- Goal over one group. -/
def Goal (d : ℤ) : Prop :=
  ∀ z, W.Good d z → (∀ i n, W.AtJet i n z) → z ∈ W.solved l d

/-! ### Shrinking the group

Uniqueness of solutions allows descent from an open normal subgroup.
Solutions are fixed points of an affine action.
-/

private def aff (z : G → X) (g : G) (s : X × D) : X × D :=
  (W.act g s.1 - z g + l.κ g.val • (T M h).V (W.op g s.2), W.op g s.2)

private lemma aff_mul {z} (hz : W.Good d z) (g k s) :
    W.aff l z (g*k) s = W.aff l z g (W.aff l z k s) := by
  refine Prod.ext ?_ (W.op_mul ..)
  simp only [aff, op_mul, act_mul, hz.mul, Subgroup.coe_mul, l.cocycle,
    map_add, map_sub, map_smul, period_equiv, cyclo_op, add_smul, mul_smul]
  abel

private def Fix (d : ℤ) (z : G → X) (s : X × D) : Prop :=
  Sect d s.1 ∧ (d ≠ h → s.2 = 0) ∧ ∀ g, W.aff l z g s = s

private lemma fix_iff (z s) :
    W.Fix l d z s ↔ s ∈ W.potentials d ∧ W.boundary l s = z := by
  obtain ⟨x,v⟩ := s
  change (Sect d x ∧ (d ≠ h → v = 0) ∧ _) ↔ (Sect d x ∧ v ∈ W.allowed d) ∧ _
  rw [mem_allowed, mem_fixed]
  simp only [aff, Prod.mk.injEq]

  constructor
  · rintro ⟨hx, hd, he⟩
    refine ⟨⟨hx, fun _ => (he _).2, hd⟩, funext fun g => ?_⟩
    obtain ⟨hg, hv⟩ := he g
    rw [hv] at hg
    rw [boundary_apply, ← sub_eq_zero]
    calc
      _ = (W.act g x - z g + l.κ g.val • (T M h).V v) - x := by abel
      _ = 0 := sub_eq_zero.mpr hg
  · rintro ⟨⟨hx, hv, hd⟩, rfl⟩
    exact ⟨hx, hd, fun g => ⟨by rw [hv, boundary_apply]; abel, hv g⟩⟩

private lemma solved_fix (z) :
    z ∈ W.solved l d ↔ ∃ s, W.Fix l d z s :=
  exists_congr (fun s => (W.fix_iff l z s).symm)

private lemma fix_unique (hu : W.Unram) (hd : 0 < d)
    (z s t) (hs : W.Fix l d z s) (ht : W.Fix l d z t) : s = t := by
  rw [fix_iff] at hs ht
  exact sub_eq_zero.mp (W.boundary_zero l hd hu _
    ((W.potentials d).sub_mem hs.1 ht.1) (by rw [map_sub, hs.2, ht.2, sub_self]))

lemma shrink (hu : W.Unram) (hd : 0 < d) (U : OpenNormalSubgroup (GQp p))
    (inc : U.toSubgroup ≤ G) (hu' : (W.res inc U.isOpen).Goal l d) :
    W.Goal l d := by
  intro z hz hj
  let H := U.toSubgroup
  let r := Subgroup.inclusion inc
  let R := W.res inc U.isOpen
  let z' := z ∘ r
  have hj' (i n) : R.AtJet i n z' := by
    obtain ⟨b, hb⟩ := hj i n
    exact ⟨b, fun k => hb (r k)⟩
  have hz' : R.Good d z' := {
    cont := hz.cont.comp (show Continuous r from continuous_subtype_val.subtype_mk _)
    mul := fun g k => hz.mul (r g) (r k)
    sect := fun g => hz.sect (r g)
    mod_t := fun i => hj' i 1 }
  obtain ⟨s,hs⟩ := (R.solved_fix ..).mp (hu' z' hz' hj')
  refine (W.solved_fix ..).mpr ⟨s, hs.1, hs.2.1, fun g => ?_⟩
  refine R.fix_unique l (hu.res _ _) hd _ _ _ ?_ hs
  have h0 (he : d ≠ h) : W.op g s.2 = 0 := by rw [hs.2.1 he, map_zero]
  refine ⟨((W.act_sect _ hs.1).sub (hz.sect _)).add ((T_sect h0).smul _), h0, fun k => ?_⟩
  let t : H := ⟨_, U.isNormal'.conj_mem' k.val k.prop g.val⟩
  have he : (r k) * g = g * (r t) := by
    apply Subtype.ext
    change k.val * g.val = g.val * (g.val⁻¹ * k.val * g.val)
    rw [mul_assoc _ k.val, mul_inv_cancel_left]
  have ht : W.aff l z (r t) s = s := hs.2.2 t
  change W.aff l z (r k) (W.aff l z g s) = _
  rw [← W.aff_mul l hz, he, W.aff_mul l hz, ht]

/-! ### Twisting and the plus bound -/

variable (L : Period M h d)

variable (G w) in
def byPeriod : (G → D) →ₗ[ℚ_[p]] (G → X) where
  toFun y g := L.V (y g)
  map_add' _ _ := funext fun _ => map_add L.V _ _
  map_smul' _ _ := funext fun _ => map_smul L.V _ _

def P : Submodule ℚ_[p] (G → D) :=
  (W.goodSpace d).comap (byPeriod w G L)

def B : Submodule ℚ_[p] (G → D) :=
  (W.solved l d).comap (byPeriod w G L)

omit [NeZero h] in
lemma mem_P (y) : y ∈ W.P L ↔ W.Good d (fun g => L.V (y g)) := Iff.rfl

lemma mem_B (y) : y ∈ W.B l L ↔ (fun g => L.V (y g)) ∈ W.solved l d := Iff.rfl

lemma B_le : W.B l L ≤ W.P L := Submodule.comap_mono (W.solved_good l)

lemma plus_crossed (y) (hy : y ∈ W.P L) :
    LocalTate.Crossed (fun g x => (W.plus L).op g x) y := by
  rw [mem_P] at hy
  refine ⟨L.V_embedding.continuous_iff.mpr hy.cont, fun g k => L.V_injective ?_⟩
  rw [map_add, ← period_equiv]
  exact hy.mul g k

omit [Fintype w] [DecidableEq w] in
private lemma lift (z : G → X) (hz : ∀ g, Sect d (z g))
    (hj : ∀ g i, jetVec M i (L.r i) (z g) = 0) :
    ∃ y, byPeriod w G L y = z := by
  choose y hy using fun g => L.V_range _ (hz g) (hj g)
  exact ⟨y, funext hy⟩

lemma of_full (hf : W.B l L = W.P L) : W.Goal l d := by
  intro z hz hj
  choose b hb using fun i => hj i (L.r i)
  obtain ⟨x,hx,hb'⟩ := L.interpolateVec b
  let c g := W.act g x - x
  have hc : c ∈ W.solved l d := W.cobdry l x hx
  have hs : W.Good d (z - c) := (W.goodSpace d).sub_mem hz (W.solved_good l hc)
  have hj' (g i) : jetVec M i (L.r i) ((z-c) g) = 0 := by
    rw [Pi.sub_apply, map_sub, hb]
    unfold c
    rw [map_sub, jet_equiv, hb', sub_self]
  obtain ⟨y,he⟩ := lift L _ hs.sect hj'
  rw [← he] at hs
  have hy : y ∈ W.B l L := hf.symm ▸ (show y ∈ W.P L from hs)
  rw [← sub_add_cancel z c, ← he]
  exact (W.solved l d).add_mem hy hc

local notation "J" => (L.Active → w → K G)

/-- Interpolating fixed jets, keeping the kernel. -/
private lemma free (hu : W.Unram) :
    ∃ f : (D × J) →ₗ[ℚ_[p]] X, Function.Injective f ∧
      (∀ u, Sect d (f u)) ∧
      (∀ u g i, jetVec M i (L.r i) (W.act g (f u) - f u) = 0) := by
  let proj (i : ZMod h) : J →ₗ[ℚ_[p]] (w → K G) :=
    if hi : i ∈ L.Active then LinearMap.proj (⟨i,hi⟩ : L.Active) else 0
  choose b inject fix using fun i => W.jet_inv hu i (L.r i)
  obtain ⟨x,hx⟩ := L.interpolate_linear (fun i => (b i).comp (proj i))
  let f : (D × J) →ₗ[ℚ_[p]] X :=
    L.V.comp (LinearMap.fst ..) + x.comp (LinearMap.snd ..)
  have hf (u) : f u = L.V u.1 + x u.2 := rfl
  have hj (u i) : jetVec M i (L.r i) (f u) = b i (proj i u.2) := by
    rw [hf, map_add, L.jet_V, zero_add]
    exact (hx u.2).2 i
  refine ⟨f, ?_, fun u => (L.V_sect u.1).add (hx u.2).1, fun u g i => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro u h0

    have h2 : u.2 = 0 := by
      funext i
      have e : proj i u.2 = 0 := by
        apply inject i ((L.mem_active i).mp i.prop)
        rw [← hj, h0, map_zero, map_zero]
      unfold proj at e
      rw [dite_eq_left i.prop] at e
      exact e
    rw [hf, h2, map_zero, add_zero] at h0
    exact Prod.ext ((map_eq_zero_iff _ L.V_injective).mp h0) h2
  · rw [map_sub, jet_equiv, hj, fix, sub_self]

/-- Compatibility with the Kummer period. -/
def Compat : Prop := d = h → L.τ = (T M h).τ

local notation "Param" => ((D × J) × (W.allowed d))

private lemma boundary_free (hu : W.Unram) (hd : 0 < d) (hc : Compat L) :
    ∃ f : Param →ₗ[ℚ_[p]] (G → X), Function.Injective f ∧
      ∀ u, f u ∈ W.solved l d ∧ ∃ y, byPeriod w G L y = f u := by
  obtain ⟨x,inj,hx,hj⟩ := W.free L hu
  let s : Param →ₗ[ℚ_[p]] (X × D) := x.prodMap (W.allowed d).subtype
  let f := (W.boundary l).comp s
  have hs (u) : s u ∈ W.potentials d := ⟨hx u.1, u.2.prop⟩
  refine ⟨f, ?_, fun u => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro u h0
    have he := W.boundary_zero l hd hu _ (hs u) h0
    exact Prod.ext ((map_eq_zero_iff _ inj).mp (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))

  · have hm : f u ∈ W.solved l d := ⟨_, hs u, rfl⟩
    have hg : W.Good d (f u) := W.solved_good l hm
    refine ⟨hm, lift L _ hg.sect (fun g i => ?_)⟩
    have ht : (T M h).V u.2.val = L.V u.2.val := by
      by_cases he : d = h
      · rw [V_eq, V_eq, hc he]
      rw [((W.mem_allowed _).mp u.2.prop).2 he, map_zero, map_zero]
    change jetVec M i (L.r i) (W.boundary l (x u.1, u.2.val) g) = 0
    rw [boundary_apply, map_add, hj, map_smul, ht, L.jet_V, smul_zero, add_zero]

variable (M h w) in
omit [DecidableEq w] in
lemma dim_D : finrank ℚ_[p] D = Fintype.card w * h := by
  simp [finrank_pi_fintype, finrank_E]

/-- Dimension target for twist-plus space. -/
def target : ℕ :=
  Fintype.card w * h + L.Active.card * (Fintype.card w * G.index) +
    finrank ℚ_[p] (W.allowed d)

/-- Boundary lower bound. -/
lemma lower (hu : W.Unram) (hd : 0 < d) (hc : Compat L)
    [FiniteDimensional ℚ_[p] (W.B l L)] :
    W.target L ≤ finrank ℚ_[p] (W.B l L) := by
  obtain ⟨f,inj,hf⟩ := W.boundary_free l L hu hd hc
  have sub : f.range ≤ (W.B l L).map (byPeriod w G L) := by
    rintro _ ⟨u,rfl⟩
    obtain ⟨hm,y,hy⟩ := hf u
    rw [← hy] at hm
    exact ⟨y, hm, hy⟩
  have := K_finite W.isOpen
  have dim : finrank ℚ_[p] Param = W.target L := by
    simp [target, finrank_prod, finrank_pi_fintype, finrank_E, K_dim W.isOpen]
  rw [← dim, ← LinearMap.finrank_range_of_inj inj]
  exact (Submodule.finrank_mono sub).trans (Submodule.finrank_map_le ..)

/-! ### Using the residual inequality -/

variable (w) in
def pairing (c : Dual ℚ_[p] (M.E h)) : D →ₗ[ℚ_[p]] D →ₗ[ℚ_[p]] ℚ_[p] :=
  LinearMap.mk₂ _ (fun x y => c (x ⬝ᵥ y))
    (by intros; rw [add_dotProduct, map_add]) (by intros; rw [smul_dotProduct, map_smul])
    (by intros; rw [dotProduct_add, map_add]) (by intros; rw [dotProduct_smul, map_smul])

def Crossed := LocalTate.Crossed (fun g x => W.op g x)

variable (U : Rep M h G w)

def Bound : Prop :=
  ∃ c, LocalTate.Inequality G (fun g x => W.op g x) (fun g x => U.op g x) (pairing w c)

omit [DecidableEq w] [NeZero h] in
lemma pairing_apply (c : Dual ℚ_[p] (M.E h)) (x y : D) : pairing w c x y = c (x ⬝ᵥ y) :=
  LinearMap.mk₂_apply ..

lemma shrink_bound [LocalTate.Residual] :
    ∃ H : OpenNormalSubgroup (GQp p), ∃ i : H.toSubgroup ≤ G,
      Bound (W.res i H.isOpen) (U.res i H.isOpen) := by
  obtain ⟨c,hc⟩ := Projective.exists_dual_ne_zero ℚ_[p] (one_ne_zero (α:=M.E h))
  have hp : Function.Injective (pairing w c) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    funext j
    change x j = 0
    by_contra hj
    have hz : c (x ⬝ᵥ Pi.single j (x j)⁻¹) = 0 := by rw [← pairing_apply, hx, LinearMap.zero_apply]
    rw [dotProduct_single, mul_inv_cancel₀ hj] at hz
    exact hc hz

  obtain ⟨H,i,b⟩ := LocalTate.exists_inequality W.isOpen
    (fun g x => W.op g x) (fun g x => U.op g x) W.op_continuous U.op_continuous
    W.op_one U.op_one (pairing w c) hp rfl
  exact ⟨H,i,c,b⟩

/-- Triviality of the cup product (using the E pairing). -/
def Cup (x y : G → D) : Prop :=
  ∃ b : G → M.E h, Continuous b ∧
    ∀ g k, LocalTate.χ g.val • b k - b (g*k) + b g = x g ⬝ᵥ U.op g (y k)

lemma cup_scalar (c) (x y) (hxy : U.Cup x y) :
    LocalTate.CupZero (pairing w c) (fun g v => U.op g v) x y := by
  obtain ⟨b,cb,eq⟩ := hxy
  refine ⟨_, c.continuous_of_finiteDimensional.comp cb, fun g k => ?_⟩
  rw [pairing_apply, ← eq, map_add, map_sub, map_smul]
  rfl

/-- It's enough to supply a minus space with cup vanishing and a lower bound. -/
lemma close (hu : W.Unram) (hd : 0 < d) (hc : Compat L) (bound : Bound (W.plus L) U)
    (S : Submodule ℚ_[p] (G → D)) (crossed : ∀ y ∈ S, U.Crossed y)
    (cup : ∀ x ∈ W.P L, ∀ y ∈ S, U.Cup x y)
    (dim : FiniteDimensional ℚ_[p] S →
      (G.index + 2) * (Fintype.card w * h) ≤ W.target L + finrank ℚ_[p] S) :
    W.Goal l d := by
  obtain ⟨c,hc'⟩ := bound
  obtain ⟨fp,fs,hle⟩ := hc' (W.P L) S (W.plus_crossed L) crossed
    (fun x hx y hy => U.cup_scalar c x y (cup x hx y hy))

  rw [dim_D] at hle
  have ht := Nat.le_of_add_le_add_right (hle.trans (dim fs))
  have := Submodule.finiteDimensional_of_le (W.B_le l L)
  exact W.of_full l L (Submodule.eq_of_le_of_finrank_le (W.B_le l L)
    (ht.trans (W.lower l L hu hd hc)))

end Rep
end OAI.NumberTheory.Transcendence.FF.H1
