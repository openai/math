module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.FFamily
public import OAI.NumberTheory.Transcendence.Modularity.LLC.FReciprocity
public import OAI.NumberTheory.Transcendence.Modularity.LLC.TDS
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-! # Fibered structure on a colimit of sections
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing


open CategoryTheory Opposite
open Nat (Primes)

namespace Frames.Family

variable {q : Primes} {d : ℕ} {F : Frames q d}
variable {H : Type*} [Group H] {C : Type*} [Category* C]
  (T : F.Family H C) (E : Cᵒᵖ ⥤ ModuleCat ℂ)

variable {m n : DLvl q d}

/-- Fiber at a finite-level point. -/
abbrev fiber (y : F.X m) := E.obj (op (T.obj y))

/-- Pullback between fibers. -/
def bk {x : F.X m} {y : F.X n} (f : T.obj x ⟶ T.obj y) :
    T.fiber E y →ₗ[ℂ] T.fiber E x := (E.map f.op).hom

lemma bk_id (x : F.X m) : T.bk E (𝟙 (T.obj x)) = LinearMap.id := by simp [bk]

lemma bk_comp {l : DLvl q d} {x : F.X l} {y : F.X m} {z : F.X n}
    (f : T.obj x ⟶ T.obj y) (g : T.obj y ⟶ T.obj z) :
    T.bk E (f ≫ g) = T.bk E f ∘ₗ T.bk E g := by simp [bk]

lemma bk_bijective {x : F.X m} {y : F.X n} (f : T.obj x ⟶ T.obj y) [IsIso f] :
    Function.Bijective (T.bk E f) :=
  ConcreteCategory.bijective_of_isIso (E.map f.op)

def loopRep (m : DLvl q d) (x : F.Pt) :
    Representation ℂ (x.stab × H) (T.fiber E (x m)) where
  toFun a := T.bk E (T.loop x m a)
  map_one' := by rw [loop_one, bk_id]; rfl
  map_mul' _ _ := by rw [loop_mul, bk_comp]; rfl

abbrev stalk (m : DLvl q d) (x : F.Pt) : Rep ℂ (x.stab × H) :=
  Rep.of (T.loopRep E m x)

/-- Compatibility of an actual colimit representation with a
finite-level decomposition into the fibers of `T`, with coefficients `E`. -/
structure Slices (s : DSys q d) (ρ : Representation ℂ (Away q × H) s.Col) where
  plain (g) : ρ (g,1) = s.colim.ρ (g,1)
  slice (i : DLvl q d) : s.V i →ₗ[ℂ] ∀ y : F.X i, T.fiber E y
  bij (i) : Function.Bijective (slice i)
  act {i j : DLvl q d} {g : Away q} (r : Reach i j g) (v) (z : F.X j) :
    slice j (s.act r v) z =
      T.bk E (T.map r 1 (x := z) rfl) (slice i v (F.move r z))
  extra (i : DLvl q d) (h : H) (v : s.V i) :
    ∃ w, s.incl i w = ρ (1,h) (s.incl i v) ∧
      ∀ z, slice i w z =
        T.bk E (T.map (.one le_rfl) h (F.forget_self z)) (slice i v z)

namespace Slices

variable {T E} {s : DSys q d} {ρ : Representation ℂ (Away q × H) s.Col}
  (L : T.Slices E s ρ)

lemma act_of {g : Away q} (r : Reach m n g) (v : s.V m) {y : F.X n} {z : F.X m}
    (e : F.move r y = z) :
    L.slice n (s.act r v) y = T.bk E (T.map r 1 e) (L.slice m v z) := by
  subst z
  exact L.act ..

variable (i : DLvl q d) (x : F.Pt)

def ev : s.Col →ₗ[ℂ] T.fiber E (x i) :=
  s.lift (fun m =>
    T.bk E (T.transport x i 1 1 (show x.shift 1 m = x m by simp))
      ∘ₗ LinearMap.proj (x m) ∘ₗ L.slice m) (by
    intro m n p v
    simp only [LinearMap.comp_apply, LinearMap.proj_apply]
    rw [show s.push p v = s.act (Reach.one p) v from rfl,
        L.act_of _ v (x.compat p)]
    rw [← LinearMap.comp_apply, ← bk_comp]
    congr 2
    exact T.transport_map (one_mul _) (one_mul _))

lemma ev_incl (v : s.V m) :
    L.ev i x (s.incl m v) =
      T.bk E (T.transport x i 1 1 (show x.shift 1 m = x m by simp)) (L.slice m v (x m)) :=
  rfl

lemma shift (g : Away q) (v : s.V m) {y : F.X m} (e : x.shift g m = y) :
    L.ev i x (ρ (g,1) (s.incl m v)) =
      T.bk E (T.transport x i g 1 e) (L.slice m v y) := by
  obtain ⟨n,r⟩ := (Reach.eventually m g).exists
  rw [L.plain, s.ρ_away_incl g r, ev_incl, L.act_of _ v ((x.move r).trans e),
    ← LinearMap.comp_apply, ← bk_comp]
  congr 2
  exact T.transport_map (one_mul _) (one_mul _)

lemma shift_pair (g : Away q) (h : H) (v : s.V m) {y : F.X m} (e : x.shift g m = y) :
    L.ev i x (ρ (g,h) (s.incl m v)) =
      T.bk E (T.transport x i g h e) (L.slice m v y) := by
  obtain ⟨w,r,hw⟩ := L.extra m h v
  rw [show (g,h) = (g,1) * (1,h) by simp, map_mul, Module.End.mul_apply, ← r,
    L.shift i x _ w e, hw, ← LinearMap.comp_apply, ← bk_comp]
  congr 2
  exact T.transport_map (mul_one _) (one_mul _)

lemma equiv (a : x.stab) (h : H) (c : s.Col) :
    L.ev i x (ρ (a.1,h) c) =
      T.loopRep E i x (a,h) (L.ev i x c) := by
  obtain ⟨m,v,rfl⟩ := s.exists_incl c
  have eq := x.mem_stab.mp a.2
  change _ = T.bk E (T.loop x i (a,h)) _
  rw [L.shift_pair i x _ h v (show x.shift a.1 m = x m by rw [eq]),
    ev_incl, ← LinearMap.comp_apply, ← bk_comp]
  symm
  congr 2
  exact T.transport_comp eq (mul_one _) (mul_one _)

lemma separate (G : F.Good) (v : s.Col)
    (hv : ∀ (j : F.Orbit) g, L.ev i j.out (ρ (g,1) v) = 0) :
    v = 0 := by
  obtain ⟨m,w,rfl⟩ := s.exists_incl v
  suffices w = 0 by rw [this,map_zero]
  apply (L.bij m).injective
  rw [map_zero]
  funext y
  obtain ⟨j,g,e⟩ := G.cover y
  change L.slice m w y = 0
  apply (T.bk_bijective E (T.transport _ i g 1 e)).injective
  rw [map_zero, ← L.shift]; exact hv ..

/-- A colimit of sections has a fibered decomposition as needed
for reciprocity. -/
def fibered (G : F.Good) :
    F.Fibered (Rep.of ρ) (fun j => T.stalk E i j.out) where
  ev j := L.ev i j.out
  equiv j := L.equiv i j.out
  separate := L.separate i G
  interpolate m j g rep w := by
    choose v hv using (fun y =>
      (T.bk_bijective E (T.transport _ i _ 1 (rep y))).surjective (w y))
    obtain ⟨a,ha⟩ := (L.bij m).surjective v
    refine ⟨s.incl m a,fun k hk => ?_,fun y => ?_⟩
    · change ρ (k,1) _ = _
      rw [L.plain]
      apply s.ρ_incl_K
      change depthEmbed q (k,1) ∈ _
      rw [depthEmbed_away]
      exact hk
    · change L.ev i _ (ρ _ _) = _
      rw [L.shift i _ _ a (rep y), ha]
      exact hv y

end Slices

end Frames.Family

end OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing
