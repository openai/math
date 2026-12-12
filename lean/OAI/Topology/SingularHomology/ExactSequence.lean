import Mathlib.Algebra.FiveLemma
import Mathlib.Tactic.Abel

/-!
A short exact sequence of nonnegatively graded chain complexes induces a natural long exact sequence
on homology.
-/

/-! ## Linear language for singular chains -/

namespace OAI.Topology.SingularHomology

open Function
noncomputable section
universe u
variable (R : Type*) [CommRing R]

structure Complex where
 M : ℕ → Type u
 [addGroup : ∀ n, AddCommGroup (M n)]
 [moduleStructure : ∀ n, Module R (M n)]
 d : ∀ n, M (n+1) →ₗ[R] M n
 d_sq : ∀ n x, d n (d (n+1) x) = 0

attribute [instance] Complex.addGroup Complex.moduleStructure
variable {R}
namespace Complex
variable (A B C : Complex R)

/-- Kernel of degree -1 differential. -/
def cycles : ∀ n, Submodule R (A.M n)
| 0=> ⊤
| n+1=> LinearMap.ker (A.d n)
abbrev boundaries (n) := LinearMap.range (A.d n)

@[simp] lemma mem_cycles_zero (x) : x ∈ A.cycles 0 := Submodule.mem_top

lemma mem_cycles_succ (n x) : x ∈ A.cycles (n+1) ↔ A.d n x = 0 := Iff.rfl

@[simp] lemma d_mem_cycles (n x) : A.d n x ∈ A.cycles n := by
 cases n with
 | zero=> simp
 | succ n=> exact A.d_sq n x

lemma boundaries_le_cycles (n) : A.boundaries n ≤ A.cycles n := by rintro _ ⟨x,rfl⟩; exact A.d_mem_cycles n x

/-- Quotient relation `z₁-z₂=∂w`. -/
def boundariesInCycles (n) := (A.boundaries n).comap (A.cycles n).subtype

abbrev Homology (n) := A.cycles n ⧸ (A.boundariesInCycles n)

def quotientMap (n) : A.cycles n →ₗ[R] A.Homology n := (A.boundariesInCycles n).mkQ

def cycleClass {n} (x) (hx : x ∈ A.cycles n) : A.Homology n := A.quotientMap n ⟨x, hx⟩

lemma exists_representative (n) (x : A.Homology n) : ∃ c h, A.cycleClass c h = x := by
 obtain ⟨⟨c, h⟩, rfl⟩ := (A.boundariesInCycles n).mkQ_surjective x; exact ⟨c, h, rfl⟩

lemma cycleClass_eq_iff {n : ℕ} {x y} (hx : x ∈ A.cycles n) (hy : y ∈ A.cycles n) :
    A.cycleClass x hx = A.cycleClass y hy ↔ x-y ∈ A.boundaries n :=
     Submodule.Quotient.eq _

lemma cycleClass_eq_zero_iff {n x} (hx : x ∈ A.cycles n) :
    A.cycleClass x hx = 0 ↔ x ∈ A.boundaries n :=
  Submodule.Quotient.mk_eq_zero _

@[simp] lemma cycleClass_zero (n) (h) : A.cycleClass (n := n) 0 h = 0 := map_zero _

lemma cycleClass_add {n x y} (hx : x ∈ A.cycles n) (hy : y ∈ A.cycles n) :
    A.cycleClass (x+y) (Submodule.add_mem _ hx hy) = A.cycleClass x hx + A.cycleClass y hy :=
  map_add (A.quotientMap n) ⟨x, hx⟩ ⟨y, hy⟩

lemma cycleClass_smul {n x} (r : R) (hx : x ∈ A.cycles n) :
    A.cycleClass (r • x) (Submodule.smul_mem _ _ hx) = r • A.cycleClass x hx :=
  map_smul (A.quotientMap n) r ⟨x, hx⟩

lemma subsingleton_homology_iff (n) :
    Subsingleton (A.Homology n) ↔ A.cycles n ≤ A.boundaries n := by
 constructor
 · intro k _ x; exact (A.cycleClass_eq_zero_iff x).mp (Subsingleton.elim ..)
 intro h; refine ⟨fun x y => ?_⟩; obtain ⟨x, v, rfl⟩ := A.exists_representative n x; obtain ⟨y, t, rfl⟩ := A.exists_representative n y
 exact (A.cycleClass_eq_iff v t).mpr (h ((A.cycles n).sub_mem v t))

end Complex
open Complex
variable {A B C : Complex R}

@[ext] structure ChainMap (A B : Complex R) where
 f : ∀ n, A.M n →ₗ[R] B.M n
 comm (n) x : f n (A.d n x) = B.d n (f (n+1) x)

namespace ChainMap
variable (g : ChainMap B C) (f l : ChainMap A B)

lemma maps_cycles {n x} (h : x ∈ A.cycles n) : f.f n x ∈ B.cycles n := by
 cases n with
 | zero=> simp
 | succ n=> rw [B.mem_cycles_succ,← f.comm,(A.mem_cycles_succ ..).1 h,map_zero]

lemma maps_boundaries {n x} (h : x ∈ A.boundaries n) : f.f n x ∈ B.boundaries n := by
 obtain ⟨y, rfl⟩ := h; exact ⟨_, (f.comm ..).symm⟩

def homologyMap (n) : A.Homology n →ₗ[R] B.Homology n :=
   (A.boundariesInCycles n).mapQ (B.boundariesInCycles n) ((f.f n).restrict (p := A.cycles n)
       (q := B.cycles n) (fun _ => f.maps_cycles)) (fun _ => f.maps_boundaries)

@[simp] lemma homologyMap_cycleClass {n x} (hx : x ∈ A.cycles n) :
    f.homologyMap n (A.cycleClass x hx) = B.cycleClass _ (f.maps_cycles hx) := rfl

protected def comp : ChainMap A C :=
  ⟨fun n => (g.f n).comp (f.f n), fun n x => by simp only [LinearMap.comp_apply, f.comm, g.comm]⟩

@[simp] lemma homologyMap_comp (n) :
    (g.comp f).homologyMap n = (g.homologyMap n).comp (f.homologyMap n) := by
 apply LinearMap.ext; intro x; obtain ⟨c, h, rfl⟩ := A.exists_representative n x; rfl

protected def id (A : Complex R) : ChainMap A A := ⟨fun _ => LinearMap.id, fun _ _ => rfl⟩

@[simp] lemma homologyMap_id (A : Complex R) (n) :
    (ChainMap.id A).homologyMap n = LinearMap.id := by
 apply LinearMap.ext; intro x; obtain ⟨c, h, rfl⟩ := A.exists_representative n x; rfl

instance : Zero (ChainMap A B) := ⟨⟨fun _ => 0, by simp⟩⟩

def QuasiIso : Prop := ∀ n, Bijective (f.homologyMap n)

def homologyEquiv (q : f.QuasiIso) (n) := LinearEquiv.ofBijective (f.homologyMap n) (q n)

theorem quasiIso_comp (e : f.QuasiIso) (u : g.QuasiIso) : (g.comp f).QuasiIso :=
  fun n => by rw [homologyMap_comp]; exact (u n).comp (e n)

theorem injective_iff (n) :
    Injective (f.homologyMap n) ↔ ∀ x ∈ A.cycles n, f.f n x ∈ B.boundaries n → x ∈
      A.boundaries n := by
 constructor
 · intro h x hx hy; exact (A.cycleClass_eq_zero_iff hx).1 (h ((f.homologyMap_cycleClass hx).trans (((B.cycleClass_eq_zero_iff (f.maps_cycles hx)).2 hy).trans (map_zero _).symm)))
 intro u; apply LinearMap.ker_eq_bot.mp; apply eq_bot_iff.mpr; rintro x hx; obtain ⟨c, e, rfl⟩ := A.exists_representative n x
 rw [LinearMap.mem_ker, f.homologyMap_cycleClass, B.cycleClass_eq_zero_iff] at hx; rw [Submodule.mem_bot, A.cycleClass_eq_zero_iff]; exact u c e hx

theorem surjective_iff (n) :
    Surjective (f.homologyMap n) ↔ ∀ y ∈ B.cycles n, ∃ x ∈ A.cycles n, f.f n x - y ∈
      B.boundaries n := by
 constructor
 · intro h y e; obtain ⟨x, q⟩ := h (B.cycleClass y e); obtain ⟨x, v, rfl⟩ := A.exists_representative n x; exact ⟨x, v, (B.cycleClass_eq_iff _ _).1 (show B.cycleClass _ (f.maps_cycles v) = _ from q)⟩
 intro h y; obtain ⟨y, l, rfl⟩ := B.exists_representative n y; obtain ⟨x, hx, b⟩ := h y l; exact ⟨_, (f.homologyMap_cycleClass hx).trans ((B.cycleClass_eq_iff _ l).mpr b)⟩

theorem quasiIso_of_bijective (e : ∀ n, Bijective (f.f n)) : f.QuasiIso := by
 intro n; constructor
 · apply (f.injective_iff n).mpr; rintro x _ ⟨y, b⟩; obtain ⟨u, rfl⟩ := (e _).2 y; rw [← f.comm] at b; exact ⟨u, (e _).1 b⟩
 apply (f.surjective_iff n).mpr; intro y h; obtain ⟨u, rfl⟩ := (e _).2 y; refine ⟨u, ?_, by simp⟩; cases n with
 | zero=> simp
 | succ n=> rw [B.mem_cycles_succ, ← f.comm] at h; exact (e _).1 (h.trans (map_zero _).symm)

structure Homotopy where
 h : ∀ n, A.M n →ₗ[R] B.M (n+1)
 comm_zero : ∀ x, f.f 0 x - l.f 0 x = B.d 0 (h 0 x)
 comm_succ : ∀ n x, f.f (n+1) x-l.f (n+1) x = B.d _ (h (n+1) x) + h n (A.d n x)

theorem homologyMap_eq_of_homotopy (h : f.Homotopy l) (n) : f.homologyMap n = l.homologyMap n := by
 apply LinearMap.ext; intro x; obtain ⟨c, t, rfl⟩ := A.exists_representative n x; rw [f.homologyMap_cycleClass, l.homologyMap_cycleClass, B.cycleClass_eq_iff]; refine ⟨h.h n c, ?_⟩; cases n with
 | zero=> exact (h.comm_zero ..).symm
 | succ n=> rw [h.comm_succ n c,(A.mem_cycles_succ ..).1 t,map_zero,add_zero]

end ChainMap

/-- Degreewise `ShortExact`. -/
structure ShortExact {A B C : Complex R} (f : ChainMap A B) (g : ChainMap B C) : Prop where
 injective (n) : Injective (f.f n)
 surjective (n) : Surjective (g.f n)
 exactAt (n) : Exact (f.f n) (g.f n)

end

end OAI.Topology.SingularHomology

/-! ## The connecting homomorphism -/

namespace OAI.Topology.SingularHomology

open Function
noncomputable section
variable {R : Type*} [CommRing R] {A B C D A' B' C' : Complex R}

lemma ChainMap.homologyMap_comm {f : ChainMap A B} {g : ChainMap B C} {u : ChainMap A D}
    {v : ChainMap D C} (e : g.comp f = v.comp u) (n : ℕ) :
    (g.homologyMap n).comp (f.homologyMap n) = (v.homologyMap n).comp (u.homologyMap n) := by
  rw [← homologyMap_comp, ← homologyMap_comp, e]

variable {f : ChainMap A B} {g : ChainMap B C}
namespace ShortExact
variable (s : ShortExact f g)
include s
lemma comp_eq_zero (n) (x) : g.f n (f.f n x) = 0 := (s.exactAt n).apply_apply_eq_zero x

lemma reflects_cycles {n x} (h : f.f n x ∈ B.cycles n) : x ∈ A.cycles n := by
 cases n with
 | zero=> simp
 | succ n=> rw [B.mem_cycles_succ,← f.comm] at h; exact s.injective _ (h.trans (map_zero _).symm)

lemma preimage_cycle (n x) (y : B.M (n+1)) (hx : f.f n x = B.d n y) : x ∈ A.cycles n :=
  s.reflects_cycles (hx.symm ▸ B.d_mem_cycles n y)

lemma image_cycle (n x) (y : B.M (n+1)) (hx : f.f n x = B.d n y) : g.f _ y ∈ C.cycles (n+1) := by
 rw [C.mem_cycles_succ, ← g.comm, ← hx, s.comp_eq_zero]

private def ConnectingRelation (n) (z : C.Homology (n+1)) (a : A.Homology n) :=
  ∃ x y, ∃ (h : f.f n x = B.d n y),
     z = C.cycleClass _ (s.image_cycle n x y h) ∧ a = A.cycleClass x (s.preimage_cycle n x y h)

private lemma exists_related (n) (z : C.Homology (n+1)) : ∃ a, s.ConnectingRelation n z a := by
 obtain ⟨z, v, rfl⟩ := C.exists_representative _ z; obtain ⟨y, rfl⟩ := s.surjective _ z; obtain ⟨x, hx⟩ := (s.exactAt n _).1 ((g.comm ..).trans ((C.mem_cycles_succ ..).1 v)); exact ⟨_, x, y, hx, rfl, rfl⟩

private lemma related_unique {n z a b} (h : s.ConnectingRelation n z a)
    (k : s.ConnectingRelation n z b) :
    a = b := by
 obtain ⟨x, y, h, rfl, rfl⟩ := h; obtain ⟨x', y', k, e, rfl⟩ := k
 apply (A.cycleClass_eq_iff _ _).mpr; rw [C.cycleClass_eq_iff] at e; obtain ⟨v, hv⟩ := e; obtain ⟨c, rfl⟩ := s.surjective _ v; rw [← g.comm] at hv
 obtain ⟨w, hw⟩ := (s.exactAt (n+1) (y-y'-B.d _ c)).1 (by rw [map_sub, map_sub, hv, sub_self]); refine ⟨w, s.injective n ?_⟩; rw [f.comm, hw, map_sub, map_sub, B.d_sq, sub_zero, map_sub, h, k]

private def connectingFun (n) (z : C.Homology (n+1)) := (s.exists_related n z).choose

private lemma connectingFun_eq_iff {n z a} : s.connectingFun n z = a ↔ s.ConnectingRelation n z a :=
    ⟨fun hh => hh ▸ (s.exists_related n z).choose_spec, fun e => s.related_unique
        (s.exists_related n z).choose_spec e⟩

def connecting (n) : C.Homology (n+1) →ₗ[R] A.Homology n where
 toFun := s.connectingFun n
 map_add' x y := by
   apply s.connectingFun_eq_iff.mpr

   obtain ⟨c, d, e, v, w⟩ := s.connectingFun_eq_iff.mp (show s.connectingFun n x = _ from rfl); obtain ⟨c', d', e', v', w'⟩ := s.connectingFun_eq_iff.mp (show s.connectingFun n y = _ from rfl)
   refine ⟨c+c', d+d', by rw [map_add, map_add, e, e'], ?_, ?_⟩
   · rw [v, v', ← C.cycleClass_add]; congr 1; exact (map_add ..).symm
   rw [w, w', ← A.cycleClass_add]
 map_smul' r x := by
   change s.connectingFun n (r • x) = r • s.connectingFun n x
   apply s.connectingFun_eq_iff.mpr; obtain ⟨c, d, e, v, w⟩ := s.connectingFun_eq_iff.mp (show s.connectingFun n x = _ from rfl)
   refine ⟨r • c, r • d, by rw [map_smul, map_smul, e], ?_, ?_⟩
   · rw [v, ← C.cycleClass_smul]; congr 1; exact (map_smul ..).symm
   rw [w, ← A.cycleClass_smul]

lemma connecting_apply {n x y} (h : f.f n x = B.d n y) :
    s.connecting n (C.cycleClass _ (s.image_cycle n x y h)) = A.cycleClass _
      (s.preimage_cycle n x y h) :=
  s.connectingFun_eq_iff.mpr ⟨x, y, h, rfl, rfl⟩

lemma exact_left (n) : Exact (s.connecting n) (f.homologyMap n) := by
 intro x; obtain ⟨x, h, rfl⟩ := A.exists_representative _ x; constructor
 · intro t; rw [f.homologyMap_cycleClass, B.cycleClass_eq_zero_iff] at t; obtain ⟨c, k⟩ := t; exact ⟨_, s.connecting_apply k.symm⟩
 rintro ⟨y, w⟩; rw [← w]; obtain ⟨x, y, h, v, w⟩ := s.connectingFun_eq_iff.mp (show s.connectingFun n y = _ from rfl); erw [show s.connecting n _ = _ from w, f.homologyMap_cycleClass, B.cycleClass_eq_zero_iff]; exact ⟨_, h.symm⟩

lemma exact_middle (n) : Exact (f.homologyMap n) (g.homologyMap n) := by
 intro y; constructor
 · obtain ⟨y, v, rfl⟩ := B.exists_representative n y; rw [g.homologyMap_cycleClass, C.cycleClass_eq_zero_iff]; rintro ⟨x, e⟩; obtain ⟨z, rfl⟩ := s.surjective _ x; rw [← g.comm] at e
   obtain ⟨x, h⟩ := (s.exactAt n (y-B.d n z)).1 (by rw [map_sub, e, sub_self]); have w : x ∈ A.cycles n := s.reflects_cycles (h.symm ▸ (B.cycles n).sub_mem v (B.d_mem_cycles n z)); refine ⟨_, (f.homologyMap_cycleClass w).trans ((B.cycleClass_eq_iff _ _).2 ⟨-z, ?_⟩)⟩; rw [map_neg, h]; abel
 rintro ⟨x, rfl⟩; obtain ⟨x, h, rfl⟩ := A.exists_representative n x; rw [f.homologyMap_cycleClass, g.homologyMap_cycleClass, C.cycleClass_eq_zero_iff, s.comp_eq_zero]; exact Submodule.zero_mem _

lemma connecting_image_eq_zero (n x) (h : x ∈ B.cycles (n+1)) :
    s.connecting n (C.cycleClass _ (g.maps_cycles h)) = 0 :=
    (s.connecting_apply (by exact (map_zero (f.f n)).trans ((B.mem_cycles_succ ..).1 h).symm)).trans
      (A.cycleClass_zero ..)

lemma exact_right (n) : Exact (g.homologyMap (n+1)) (s.connecting n) := by
 intro x; constructor
 · intro h; obtain ⟨c, d, e, rfl, v⟩ := s.connectingFun_eq_iff.mp h; rw [eq_comm, A.cycleClass_eq_zero_iff] at v; obtain ⟨z, rfl⟩ := v
   rw [f.comm] at e
   have t : (d-f.f (n+1) z) ∈ B.cycles (n+1) := by rw [B.mem_cycles_succ,map_sub,e,sub_self]
   refine ⟨_, (g.homologyMap_cycleClass t).trans ?_⟩; congr 1; rw [map_sub, s.comp_eq_zero, sub_zero]
 rintro ⟨y, rfl⟩; obtain ⟨c, h, rfl⟩ := B.exists_representative _ y; exact s.connecting_image_eq_zero n c h

lemma surjective_zero : Surjective (g.homologyMap 0) := by
 intro x; obtain ⟨y, h, rfl⟩ := C.exists_representative _ x; obtain ⟨z, rfl⟩ := s.surjective _ y; exact ⟨_, g.homologyMap_cycleClass (B.mem_cycles_zero z)⟩

variable {f' : ChainMap A' B'} {g' : ChainMap B' C'} (t : ShortExact f' g') {a : ChainMap A A'}
  {b : ChainMap B B'}
 {c : ChainMap C C'}

lemma connecting_natural (k : f'.comp a = b.comp f) (l : g'.comp b = c.comp g) (n : ℕ) :
     (t.connecting n).comp (c.homologyMap (n+1)) = (a.homologyMap n).comp (s.connecting n) := by
 apply LinearMap.ext; intro x; obtain ⟨u, v, e, rfl, _⟩ := s.connectingFun_eq_iff.mp (show s.connectingFun n x = _ from rfl)
 simp only [LinearMap.comp_apply, c.homologyMap_cycleClass, s.connecting_apply e,
     a.homologyMap_cycleClass]
 have r {w} : f'.f n (a.f n w) = b.f n (f.f n w) :=
   DFunLike.congr_fun (congrFun (congrArg ChainMap.f k) _) _
 have y : f'.f n (a.f n u)= B'.d n (b.f (n+1) v) := by rw [r,e,b.comm]
 rw [← t.connecting_apply y]; congr 2; exact (DFunLike.congr_fun (congrFun (congrArg ChainMap.f l) _) v).symm

include t in
lemma quasiIso_right (k : f'.comp a = b.comp f) (l : g'.comp b = c.comp g) (α : a.QuasiIso)
    (β : b.QuasiIso) :
    c.QuasiIso := by
 intro n; cases n with
 | zero=> exact LinearMap.bijective_of_surjective_of_bijective_of_right_exact _ _ _ _ _ _ _ (ChainMap.homologyMap_comm k _) (ChainMap.homologyMap_comm l 0) (s.exact_middle _) (t.exact_middle _) (α _).2 (β 0) s.surjective_zero t.surjective_zero
 | succ n=> exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective _ _ _ _ _ _ _ _ _ _ _ _ _ (ChainMap.homologyMap_comm k _) (ChainMap.homologyMap_comm l (n+1)) (s.connecting_natural t k l n) (ChainMap.homologyMap_comm k n) (s.exact_middle _) (s.exact_right _) (s.exact_left _) (t.exact_middle _) (t.exact_right _) (t.exact_left _) (α _).2 (β _) (α _) (β n).1

end ShortExact
end

end OAI.Topology.SingularHomology

/-! ## Subcomplexes and quotients -/

namespace OAI.Topology.SingularHomology

open Set Function
noncomputable section
variable {R : Type*} [CommRing R] {C D : Complex R}

variable (C) in
@[ext] structure Subcomplex where
 chains (n : ℕ) : Submodule R (C.M n)
 d_mem : ∀ ⦃n x⦄, x ∈ chains (n+1) → C.d n x ∈ chains n

namespace Subcomplex

instance : PartialOrder (Subcomplex C) := PartialOrder.lift chains (fun _ _ t => Subcomplex.ext t)

instance : Max (Subcomplex C) := ⟨fun A B => ⟨fun n => A.chains n ⊔ B.chains n, fun n x l => by
 obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp l; rw [map_add]; exact Submodule.add_mem _ ((show A.chains n ≤ A.chains n⊔B.chains n from le_sup_left) (A.d_mem hy)) ((show B.chains n ≤ A.chains n⊔B.chains n from le_sup_right) (B.d_mem hz))⟩⟩

instance : Min (Subcomplex C) :=
  ⟨fun A B => ⟨fun n => A.chains n ⊓ B.chains n, fun _ _ t => ⟨A.d_mem t.1, B.d_mem t.2⟩⟩⟩

instance : Lattice (Subcomplex C) where
 sup := (· ⊔ ·)
 inf := (· ⊓ ·)
 le_sup_left _ _ _ := le_sup_left
 le_sup_right _ _ _ := le_sup_right
 sup_le _ _ _ h k n := sup_le (h n) (k n)
 inf_le_left _ _ _ := inf_le_left
 inf_le_right _ _ _ := inf_le_right
 le_inf _ _ _ h k n := le_inf (h n) (k n)

variable (A B : Subcomplex C)

def complex : Complex R where
 M n := A.chains n
 d _ := (C.d _).restrict (fun _ x => A.d_mem x)
 d_sq n x := Subtype.ext (C.d_sq n x.val)

def inclusion : ChainMap A.complex C := ⟨fun _ => (A.chains _).subtype, fun _ _ => rfl⟩
/-- Relative chains. -/
def quotientComplex : Complex R where
 M n := C.M n ⧸ A.chains n
 d n := (A.chains (n+1)).mapQ (A.chains n) (C.d n) (fun _ h => A.d_mem h)
 d_sq n x := by
   obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective (A.chains _) x; change (A.chains n).mkQ (C.d n (C.d (n+1) z)) = 0; rw [C.d_sq, map_zero]

def projection : ChainMap C A.quotientComplex := ⟨fun _ => (A.chains _).mkQ, fun _ _ => rfl⟩

theorem shortExact : ShortExact A.inclusion A.projection :=
  ⟨fun _ => Subtype.val_injective, fun n => (A.chains n).mkQ_surjective,
      fun _ => LinearMap.exact_subtype_mkQ _⟩
/-- A chain criterion for equality in the quotient complex. -/
lemma projection_eq_zero_iff {n x} : A.projection.f n x = 0 ↔ x ∈ A.chains n :=
  Submodule.Quotient.mk_eq_zero _

lemma projection_eq_iff {n x y} : A.projection.f n x = A.projection.f n y ↔ x-y ∈ A.chains n :=
  Submodule.Quotient.eq _

lemma projection_mem_cycles {n x} :
    A.projection.f (n+1) x ∈ A.quotientComplex.cycles (n+1) ↔ C.d n x ∈ A.chains n := by
  rw [Complex.mem_cycles_succ, ← A.projection.comm, A.projection_eq_zero_iff]

lemma projection_mem_boundaries {n x} :
    A.projection.f n x ∈ A.quotientComplex.boundaries n ↔ ∃ y, x-C.d n y ∈ A.chains n := by
 constructor; rintro ⟨t, b⟩
 · obtain ⟨y, rfl⟩ := A.shortExact.surjective _ t; rw [← A.projection.comm] at b; exact ⟨_, A.projection_eq_iff.mp b.symm⟩
 rintro ⟨y, h⟩; exact ⟨_, (A.projection.comm n y).symm.trans (A.projection_eq_iff.mpr h).symm⟩

variable {A B}

def inclusionOfLE (h : A ≤ B) : ChainMap A.complex B.complex :=
  ⟨fun n => Submodule.inclusion (h n), fun _ _ => rfl⟩

variable {F : Subcomplex D} {f : ChainMap C D}
section

variable (w : ∀ n, A.chains n ≤ (F.chains n).comap (f.f n))

def restrictMap : ChainMap A.complex F.complex :=
  ⟨fun n => (f.f n).restrict (w n), fun n x => Subtype.ext (f.comm n x.val)⟩

def quotientMap : ChainMap A.quotientComplex F.quotientComplex :=
 ⟨fun n => (A.chains n).mapQ (F.chains n) (f.f n) (w n), fun n x => by
   obtain ⟨u, rfl⟩ := A.shortExact.surjective _ x; exact congrArg (F.chains n).mkQ (f.comm n u)⟩

lemma inclusion_restrictMap : F.inclusion.comp (restrictMap w) = f.comp A.inclusion :=
  ChainMap.ext rfl

lemma projection_quotientMap : F.projection.comp f = (quotientMap w).comp A.projection :=
  ChainMap.ext rfl

lemma quasiIso_quotientMap (h : f.QuasiIso) (a : (restrictMap w).QuasiIso) :
    (quotientMap w).QuasiIso :=
  A.shortExact.quasiIso_right F.shortExact (inclusion_restrictMap w) (projection_quotientMap w) a h

end

def quotientMapOfLE (h : A ≤ B) : ChainMap A.quotientComplex B.quotientComplex :=
  quotientMap (f := ChainMap.id C) (fun n => h n)

end Subcomplex
end

end OAI.Topology.SingularHomology
