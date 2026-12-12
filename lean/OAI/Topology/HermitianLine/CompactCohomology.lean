import OAI.Topology.HermitianLine.CompactCochains

/-!
Cohomology classes with compact support and their pullbacks and extensions by zero.
-/

namespace OAI.Topology.HermitianLine

noncomputable section

open Function Set Filter _root_.Topology TopologicalSpace

namespace Hc

def cycles (X : Type) [TopologicalSpace X] [T2Space X] (n : ℕ) :
    AddSubgroup (Cochain X (n+1)) := (d _).ker

def boundaries (X : Type) [TopologicalSpace X] [T2Space X] (n : ℕ) :
    AddSubgroup (cycles X n) := (d _).range.comap (cycles X n).subtype

end Hc

def Hc (X : Type) [TopologicalSpace X] [T2Space X] (n : ℕ) :=
  ↥(Hc.cycles X n) ⧸ Hc.boundaries X n
deriving AddCommGroup

namespace Hc

variable {X Y Z : Type}
  [TopologicalSpace X] [T2Space X]
  [TopologicalSpace Y] [T2Space Y]
  [TopologicalSpace Z] [T2Space Z]
variable {f : X → Y} {g : Y → Z} {n : ℕ}

def mk : cycles X n →+ Hc X n := QuotientAddGroup.mk' _

def cl (u : Cochain X (n+1)) (h : d _ u = 0) : Hc X n := mk ⟨u, h⟩

theorem cl_surj (x : Hc X n) :
    ∃ u : Cochain X (n+1), ∃ h, cl u h = x := by
  obtain ⟨⟨u, h⟩, e⟩ := QuotientAddGroup.mk'_surjective (boundaries X n) x
  exact ⟨u, h, e⟩

section
variable {u v : Cochain X (n+1)} {h : d _ u = 0} {k : d _ v = 0}

theorem cl_congr (e : u = v) : cl u h = cl v k := by cases e; rfl

theorem cl_zero : cl (0 : Cochain X (n+1)) (map_zero _) = 0 := map_zero mk

theorem cl_add (hu : d _ u = 0) (hv : d _ v = 0) :
    cl (u + v) (by rw [map_add, hu, hv, zero_add]) = cl u hu + cl v hv :=
  map_add mk ⟨u, hu⟩ ⟨v, hv⟩

theorem cl_sub (hu : d _ u = 0) (hv : d _ v = 0) :
    cl (u - v) (by rw [map_sub, hu, hv, sub_self]) = cl u hu - cl v hv :=
  map_sub mk ⟨u, hu⟩ ⟨v, hv⟩

theorem cl_zsmul (m : ℤ) (hu : d _ u = 0) :
    cl (m • u) (by rw [map_zsmul, hu, smul_zero]) = m • cl u hu :=
  map_zsmul mk m ⟨u, hu⟩

theorem cl_eq_zero : cl u h = 0 ↔ ∃ t, d n t = u :=
  QuotientAddGroup.eq_zero_iff _

theorem cl_eq : cl u h = cl v k ↔ ∃ t, d n t = u - v :=
  QuotientAddGroup.eq_iff_sub_mem

end

structure CochainMap (X Y : Type) [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] where
  apply (n : ℕ) : Cochain X n →+ Cochain Y n
  comm {n : ℕ} (u : Cochain X n) : apply _ (d n u) = d n (apply n u)

namespace CochainMap

theorem preserves_cycles (F : CochainMap X Y) {u : Cochain X n} (h : d n u = 0) :
    d n (F.apply n u) = 0 := by rw [← F.comm,h,map_zero]

def onCycles (F : CochainMap X Y) (n : ℕ) : cycles X n →+ cycles Y n :=
  ((F.apply _).comp (cycles X n).subtype).codRestrict (cycles Y n)
    (fun x => F.preserves_cycles x.property)

def H (F : CochainMap X Y) (n : ℕ) : Hc X n →+ Hc Y n :=
  QuotientAddGroup.map _ _ (F.onCycles n) (by
    intro u hu
    change ∃ t, d n t = u.val at hu
    change ∃ t, d n t = F.apply _ u.val
    obtain ⟨t, e⟩ := hu
    exact ⟨F.apply _ t, by rw [← e,F.comm]⟩)

theorem H_cl (F : CochainMap X Y) (u : Cochain X (n+1)) (h : d _ u = 0) :
    F.H n (cl u h) = cl (F.apply _ u) (F.preserves_cycles h) := rfl

end CochainMap

def pullMap (hf : IsProperMap f) : CochainMap Y X := ⟨cochainPull hf, cochainPull_d hf⟩

def pushMap (hf : IsOpenEmbedding f) : CochainMap X Y := ⟨cochainPush hf, cochainPush_d hf⟩

def pull (hf : IsProperMap f) (n : ℕ) : Hc Y n →+ Hc X n :=
  (pullMap hf).H n

def push (hf : IsOpenEmbedding f) (n : ℕ) : Hc X n →+ Hc Y n :=
  (pushMap hf).H n

theorem pull_cl (hf : IsProperMap f) (u : Cochain Y (n+1)) (h : d _ u = 0) :
    pull hf n (cl u h) = cl (cochainPull hf _ u) ((pullMap hf).preserves_cycles h) := rfl

theorem push_cl (hf : IsOpenEmbedding f) (u : Cochain X (n+1)) (h : d _ u = 0) :
    push hf n (cl u h) = cl (cochainPush hf _ u) ((pushMap hf).preserves_cycles h) := rfl

theorem pull_id (x : Hc X n) : pull isProperMap_id n x = x := by
  obtain ⟨u, h, rfl⟩ := cl_surj x
  rw [pull_cl]
  exact cl_congr (cochainPull_id u)

theorem push_id (x : Hc X n) : push IsOpenEmbedding.id n x = x := by
  obtain ⟨u, h, rfl⟩ := cl_surj x
  rw [push_cl]
  exact cl_congr (cochainPush_id u)

theorem pull_congr {f' : X → Y} {hf : IsProperMap f} {hf' : IsProperMap f'} (e : f = f') :
    pull hf n = pull hf' n := by cases e; rfl

theorem push_congr {f' : X → Y} {hf : IsOpenEmbedding f} {hf' : IsOpenEmbedding f'}
    (e : f=f') : push hf n = push hf' n := by cases e; rfl

theorem pull_comp (hf : IsProperMap f) (hg : IsProperMap g) (x : Hc Z n) :
    pull (hg.comp hf) n x = pull hf n (pull hg n x) := by
  obtain ⟨u, h, rfl⟩ := cl_surj x
  erw [pull_cl, pull_cl]
  exact cl_congr (cochainPull_comp hf hg u)

theorem push_comp (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) (x : Hc X n) :
    push (hg.comp hf) n x = push hg n (push hf n x) := by
  obtain ⟨u, h, rfl⟩ := cl_surj x
  erw [push_cl, push_cl]
  exact cl_congr (cochainPush_comp _ _ _)

set_option maxHeartbeats 1600000 in
theorem base_change
    {W : Type} [TopologicalSpace W] [T2Space W]
    {p : W → X} {i : W → Z} {j : X → Y} {q : Z → Y}
    (hp : IsProperMap p) (hi : IsOpenEmbedding i)
    (hj : IsOpenEmbedding j) (hq : IsProperMap q)
    (he : j ∘ p = q ∘ i) (hc : q ⁻¹' range j ⊆ range i) (x : Hc X n) :
    pull hq n (push hj n x) = push hi n (pull hp n x) := by
  obtain ⟨u, h, rfl⟩ := cl_surj x
  erw [push_cl, pull_cl, pull_cl, push_cl]
  exact cl_congr (cochainBase_change _ _ _ _ he hc u)

set_option maxHeartbeats 1600000 in
theorem pull_push_zero (hf : IsOpenEmbedding f)
    {p : Z → Y} (hp : IsProperMap p)
    (h : ∀ z, p z ∉ range f) (x : Hc X n) :
    pull hp n (push hf n x) = 0 := by
  obtain ⟨u, _, rfl⟩ := cl_surj x
  erw [push_cl, pull_cl]
  exact (cl_congr (cochainPull_push_zero _ _ h u)).trans cl_zero

set_option maxHeartbeats 1600000 in
theorem pull_push (hf : IsOpenEmbedding f) (hp : IsProperMap f) (x : Hc X n) :
    pull hp n (push hf n x) = x := by
  obtain ⟨u, _, rfl⟩ := cl_surj x
  erw [push_cl, pull_cl]
  exact cl_congr (raw_inj (cochainPush_ext hf u).1)

theorem pull_left_inv (hf : IsProperMap f)
    {p : Y → X} (hp : IsProperMap p)
    (e : p ∘ f = id) (x : Hc X n) : pull hf n (pull hp n x) = x := by
  rw [← pull_comp, pull_congr (hf' := isProperMap_id) e, pull_id]

/-- Transport by homeomorphism. Forward is push, inverse pull. -/
def homeomorphEquiv (e : X ≃ₜ Y) (n : ℕ) : Hc X n ≃+ Hc Y n where
  toFun := push e.isOpenEmbedding n
  map_add' := map_add _
  invFun := pull e.isProperMap n
  left_inv := pull_push _ _
  right_inv y := by
    apply (Function.LeftInverse.injective
      (pull_left_inv e.symm.isProperMap e.isProperMap (funext e.apply_symm_apply)))
    exact pull_push _ _ _

theorem tr_eq_push (e : X ≃ₜ Y) (x : Hc X n) :
    homeomorphEquiv e n x = push e.isOpenEmbedding n x := rfl

theorem tr_eq_pull (e : X ≃ₜ Y) (x : Hc X n) :
    homeomorphEquiv e n x = pull e.symm.isProperMap n x :=
  (homeomorphEquiv e n).eq_symm_apply.mp
    (pull_left_inv e.isProperMap e.symm.isProperMap (funext e.symm_apply_apply) x).symm

def phase (u : X → Circle) (hu : Continuous u) (h : u =ᶠ[cocompact X] 1) :
    Hc X 1 :=
  cl (unitCochain u h) ((d_unit_zero _).mpr hu)

def lineClass (L : Line X) (hL : L.LocallyTrivial) (h : L.CompactlySupported) :
    Hc X 2 :=
  cl (lineCochain L hL h) (d_line_zero _)

theorem phase_surj (x : Hc X 1) : ∃ u hu h, phase u hu h = x := by
  obtain ⟨b, h, rfl⟩ := cl_surj x
  exact ⟨b.unit, (d_unit_zero _).mp h, b.unit_compactlySupported, rfl⟩

theorem lineClass_surj (x : Hc X 2) : ∃ L hL h, lineClass L hL h = x := by
  obtain ⟨c, _, rfl⟩ := cl_surj x
  exact ⟨_, c.locallyTrivial, c.line_compactlySupported, rfl⟩

theorem phase_eq_zero {u : X → Circle} {hu : Continuous u} {h : u =ᶠ[cocompact X] 1} :
    phase u hu h = 0 ↔
      ∃ a : X → ℝ, Continuous a ∧ a =ᶠ[cocompact X] 0 ∧ Circle.exp ∘ a = u := by
  rw [phase, cl_eq_zero]
  exact ⟨fun ⟨a, e⟩ => ⟨_, a.continuous, a.real_compactlySupported, (d_real_eq _ _).mp e⟩,
    fun ⟨a, ha, h, e⟩ => ⟨realCochain a ha h, (d_real_eq _ _).mpr e⟩⟩

theorem lineClass_eq_zero {L : Line X} {hL : L.LocallyTrivial} {h : L.CompactlySupported} :
    lineClass L hL h = 0 ↔
      ∃ u, L.IsSection u ∧ u =ᶠ[cocompact X] 1 := by
  rw [lineClass, cl_eq_zero]
  exact ⟨fun ⟨u, e⟩ => ⟨_, (d_unit_eq _ _).mp e, u.unit_compactlySupported⟩,
    fun ⟨u, hu, h⟩ => ⟨unitCochain u h, (d_unit_eq _ _).mpr hu⟩⟩

/-- Raw representative. -/
def Represents (v : Raw X (n+1)) (x : Hc X n) : Prop :=
  ∃ (u : Cochain X (n+1)) (hu : d _ u = 0), raw u = v ∧ cl u hu = x

theorem cl_rep (u : Cochain X (n+1)) (hu : d _ u = 0) :
    Represents (raw u) (cl u hu) := ⟨u, hu, rfl, rfl⟩

theorem rep_zero : Represents (X := X) (n := n) 0 0 :=
  ⟨0, map_zero _, map_zero _, cl_zero⟩

namespace Represents
variable {u v : Raw X (n+1)} {x y : Hc X n}

theorem admissible (h : Represents u x) : u ∈ Admissible _ := by
  obtain ⟨a, _, rfl, _⟩ := h
  exact a.admissible

theorem compactlySupported (h : Represents u x) : ∀ᶠ t in cocompact X, u t = 0 := by
  obtain ⟨a, _, rfl, _⟩ := h
  exact a.tail

theorem uniq (h : Represents u x) (k : Represents u y) : x = y := by
  obtain ⟨a, _, rfl, rfl⟩ := h
  obtain ⟨b, _, e, rfl⟩ := k
  exact cl_congr (raw_inj e.symm)

theorem add (h : Represents u x) (k : Represents v y) : Represents (u+v) (x+y) := by
  obtain ⟨a, ha, rfl, rfl⟩ := h
  obtain ⟨b, hb, rfl, rfl⟩ := k
  rw [← cl_add, ← map_add]
  exact cl_rep _ _

theorem sub (h : Represents u x) (k : Represents v y) : Represents (u-v) (x-y) := by
  obtain ⟨a, ha, rfl, rfl⟩ := h
  obtain ⟨b, hb, rfl, rfl⟩ := k
  rw [← cl_sub, ← map_sub]
  exact cl_rep _ _

theorem neg (h : Represents u x) : Represents (-u) (-x) := by
  simpa only [zero_sub] using rep_zero.sub h

theorem zsmul (h : Represents u x) (m : ℤ) : Represents (m • u) (m • x) := by
  obtain ⟨a, ha, rfl, rfl⟩ := h
  rw [← cl_zsmul, ← map_zsmul]
  exact cl_rep _ _

theorem pull' {p : Y → X} (h : Represents u x) (hp : IsProperMap p) :
    Represents (rawPull hp.continuous _ u) (pull hp n x) := by
  obtain ⟨a, ha, rfl, rfl⟩ := h
  rw [pull_cl]
  exact cl_rep (cochainPull hp _ a) _

theorem push' {w : Raw Y (n+1)} (h : Represents u x) (hf : IsOpenEmbedding f)
    (e : rawPull hf.continuous _ w = u) (z : ∀ y ∉ range f, w y = 0) :
    Represents w (push hf n x) := by
  obtain ⟨a, ha, rfl, rfl⟩ := h
  rw [push_cl]
  refine ⟨_, _, ?_, rfl⟩
  have k := cochainPush_ext hf a
  funext y
  by_cases hy : y ∈ range f
  · obtain ⟨x, rfl⟩ := hy
    rw [← sub_eq_zero, ← Pi.sub_apply, ← rawPull_zero_iff hf, map_sub, k.1, e, sub_self]
    rfl
  · rw [k.2 y hy, z y hy]

end Represents

abbrev IsPhase (u : X → Circle) (x : Hc X 1) := Represents (n := 1) u x

abbrev IsLineClass (L : Line X) (x : Hc X 2) := Represents (n := 2) L x

theorem phase_spec (u : X → Circle) (hu h) : IsPhase u (phase u hu h) :=
  cl_rep (unitCochain u h) _

theorem lineClass_spec (L : Line X) (hL h) : IsLineClass L (lineClass L hL h) :=
  cl_rep (lineCochain L hL h) _

namespace IsPhase
variable {u v : X → Circle} {x y : Hc X 1}

theorem continuous (h : IsPhase u x) : Continuous u := by
  obtain ⟨a, ha, rfl, _⟩ := h
  exact (d_unit_zero _).mp ha

theorem tail (h : IsPhase u x) : u =ᶠ[cocompact X] 1 := h.compactlySupported

theorem eq_zero (h : IsPhase u x) :
    x = 0 ↔ ∃ a : X → ℝ, Continuous a ∧ a =ᶠ[cocompact X] 0 ∧ Circle.exp ∘ a = u := by
  rw [h.uniq (phase_spec u h.continuous h.tail), phase_eq_zero]

theorem one : IsPhase (X := X) 1 0 := rep_zero

theorem mul (h : IsPhase u x) (k : IsPhase v y) : IsPhase (u*v) (x+y) := h.add k

theorem div (h : IsPhase u x) (k : IsPhase v y) : IsPhase (u/v) (x-y) := h.sub k

theorem inv (h : IsPhase u x) : IsPhase u⁻¹ (-x) := h.neg

theorem zpow (h : IsPhase u x) (m : ℤ) : IsPhase (u^m) (m • x) := h.zsmul m

theorem pull {p : Y → X} (h : IsPhase u x) (hp : IsProperMap p) :
    IsPhase (u ∘ p) (Hc.pull hp 1 x) := h.pull' hp

theorem push (h : IsPhase u x) (hf : IsOpenEmbedding f)
    {w : Y → Circle} (e : w ∘ f = u) (z : ∀ y ∉ range f, w y = 1) :
    IsPhase w (Hc.push hf 1 x) :=
  h.push' (w := w) hf e z

end IsPhase

namespace IsLineClass
variable {L M : Line X} {x y : Hc X 2}

theorem locallyTrivial (h : IsLineClass L x) : L.LocallyTrivial := h.admissible

theorem tail (h : IsLineClass L x) : L.CompactlySupported := h.compactlySupported

theorem eq_zero (h : IsLineClass L x) :
    x = 0 ↔ ∃ u, L.IsSection u ∧ u =ᶠ[cocompact X] 1 := by
  rw [h.uniq (lineClass_spec L h.locallyTrivial h.tail), lineClass_eq_zero]

theorem one : IsLineClass (X := X) 1 0 := rep_zero

theorem mul (h : IsLineClass L x) (k : IsLineClass M y) : IsLineClass (L*M) (x+y) := h.add k

theorem div (h : IsLineClass L x) (k : IsLineClass M y) : IsLineClass (L/M) (x-y) := h.sub k

theorem inv (h : IsLineClass L x) : IsLineClass L⁻¹ (-x) := h.neg

theorem pull {p : Y → X} (h : IsLineClass L x) (hp : IsProperMap p) :
    IsLineClass (L.pull p) (Hc.pull hp 2 x) := h.pull' hp

theorem push (h : IsLineClass L x) (hf : IsOpenEmbedding f)
    {N : Line Y} (e : N.pull f = L) (z : ∀ y ∉ range f, N.val y = 1) :
    IsLineClass N (Hc.push hf 2 x) :=
  h.push' (w := N) hf e z

end IsLineClass

theorem cl_inj_zero {u v : Cochain X 1} {h : d 1 u = 0} {k : d 1 v = 0}
    (e : cl (n := 0) u h = cl v k) : u = v := by
  obtain ⟨a, ha⟩ := cl_eq.mp e
  rw [d_zero] at ha
  exact sub_eq_zero.mp ha.symm

theorem push_injective_zero (hf : IsOpenEmbedding f) : Injective (push hf 0) := by
  intro x y e
  obtain ⟨u, h, rfl⟩ := cl_surj x
  obtain ⟨v, k, rfl⟩ := cl_surj y
  rw [push_cl, push_cl] at e
  exact cl_congr (cochainPush_inj hf (cl_inj_zero e))

theorem vanishes_above_two : Subsingleton (Hc X (n+3)) := by
  constructor
  intro x y
  obtain ⟨u, _, rfl⟩ := cl_surj x
  obtain ⟨v, _, rfl⟩ := cl_surj y
  exact cl_congr ((cochain_subsingleton_of_high u).trans (cochain_subsingleton_of_high v).symm)

end Hc

end

end OAI.Topology.HermitianLine
