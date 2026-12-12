module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.FFrames
public import OAI.NumberTheory.Transcendence.Modularity.LLC.FAwayK
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmPi
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmMult

/-! # Frobenius reciprocity over away towers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing


open Representation
open Nat (Primes)

namespace Frames

variable {q : Primes} {d : ℕ} (F : Frames q d)
variable {H : Type*} [Group H]
  (S : Rep ℂ (Away q × H))
  (V : ∀ i : F.Orbit, Rep ℂ (i.out.stab × H))

/-- A representation decomposes into fibers over an away tower.
`ev i` is evaluation at `i.out`, the base frame in orbit `i`.
`interpolate` asserts surjectivity, on vectors fixed by level
`m`, of the joint evaluation on representatives over each point
at level `m`. -/
structure Fibered where
  ev : ∀ i, S →ₗ[ℂ] (V i)
  equiv (i : F.Orbit) (a : i.out.stab) (h : H) (v : S) :
    ev i (S.ρ (a.1,h) v) = (V i).ρ (a,h) (ev i v)
  separate (v : S) : (∀ i g, ev i (S.ρ (g,1) v) = 0) → v = 0
  interpolate (m : DLvl q d) (j : F.X m → F.Orbit) (g : F.X m → Away q)
    (rep : ∀ y, (j y).out.shift (g y) m = y) (w : ∀ y, V (j y)) :
    ∃ v, (∀ k ∈ m.awayK, S.ρ (k,1) v = v) ∧ ∀ y, ev (j y) (S.ρ (g y,1) v) = w y

namespace Fibered

variable {F S V} (p : F.Fibered S V) (σ : Rep ℂ (Away q))

def map : (S.mult σ).Hom'
    (Rep.pi fun i => (V i).mult (σ.res' i.out.stab)) :=
  Rep.piLift fun i =>
    { toFun := fun f =>
        { toLinearMap := p.ev i ∘ₗ f.toLinearMap
          isIntertwining' := fun a => LinearMap.ext fun x => by
            change p.ev i (f (σ.ρ a.val x)) = _
            rw [Rep.mult_apply_ρ, p.equiv]
            rfl }
      map_add' := fun f f' => DFunLike.ext _ _ fun x => map_add (p.ev i) (f x) (f' x)
      map_smul' := fun c f => DFunLike.ext _ _ fun x => map_smul (p.ev i) c (f x)
      isIntertwining' := fun h => LinearMap.ext fun f =>
        DFunLike.ext _ _ fun x => p.equiv i 1 h (f x) }

lemma map_injective : Function.Injective (p.map σ) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  refine DFunLike.ext _ _ fun x => p.separate _ fun i g => ?_
  rw [← Rep.mult_apply_ρ]
  exact DFunLike.congr_fun (congrFun hf i) _

private lemma left {G : Type*} [Group G] (S' : Rep ℂ (G × H)) (g h : G) (v : S') :
    S'.ρ (g*h,1) v = S'.ρ (g,1) (S'.ρ (h,1) v) := by
  rw [← Module.End.mul_apply, ← map_mul, Prod.mk_mul_mk, one_mul]

variable {σ} (G : F.Good)
  (L : ∀ i, (V i).mult (σ.res' i.out.stab))

include G
private lemma also {x : σ} {v : S} {m : DLvl q d} {i j : F.Orbit}
    (hx : ∀ k ∈ m.awayK, σ.ρ k x = x)
    (hv : ∀ k ∈ m.awayK, S.ρ (k,1) v = v)
    {g h : Away q} (eq : i.out.shift g m = j.out.shift h m)
    (hh : p.ev j (S.ρ (h,1) v) = L j (σ.ρ h x)) :
    p.ev i (S.ρ (g,1) v) = L i (σ.ρ g x) := by
  obtain rfl := G.orbit_unique eq
  obtain ⟨a,k,hk,rfl⟩ := G.ambiguity eq
  rw [map_mul, Module.End.mul_apply, hx _ hk, map_mul, Module.End.mul_apply,
      left, hv _ hk, left, p.equiv, hh]
  exact ((V i).mult_apply_ρ _ (L i) a _).symm

private lemma realize (hs : σ.IsSmooth) (x : σ) :
    ∃ v, ∀ i g, p.ev i (S.ρ (g,1) v) = L i (σ.ρ g x) := by
  obtain ⟨m,-,hx⟩ := (DLvl.awayK_basis q d).eventually_iff.mp (hs x)
  choose j h eq using (G.cover (m := m))
  obtain ⟨v,hv,hh⟩ := p.interpolate m j h eq (fun y => L (j y) (σ.ρ (h y) x))
  exact ⟨v,fun i g => p.also G L hx hv (eq _).symm (hh _)⟩

omit G in
lemma ext_v {u v : S} (e : ∀ i g, p.ev i (S.ρ (g,1) u) = p.ev i (S.ρ (g,1) v)) :
    u = v :=
  sub_eq_zero.mp (p.separate _ (by intro i g; rw [map_sub,map_sub,e,sub_self]))

lemma map_surjective (hs : σ.IsSmooth) : Function.Surjective (p.map σ) := by
  intro L
  choose f hf using p.realize G L hs
  let t : σ →ₗ[ℂ] S :=
    { toFun := f
      map_add' := fun a b => p.ext_v (by intros; simp only [hf,map_add])
      map_smul' := fun c a => p.ext_v (by intros; simp only [hf,map_smul,RingHom.id_apply]) }
  refine ⟨{ toLinearMap := t, isIntertwining' := ?_ },?_⟩
  · intro g
    exact LinearMap.ext fun x => p.ext_v (fun i h => by
      change p.ev i (S.ρ (h,1) (f _)) = p.ev i (S.ρ (h,1) (S.ρ (g,1) (f x)))
      rw [hf, ← left, ← Module.End.mul_apply, ← map_mul, hf])
  · refine funext fun i => DFunLike.ext _ _ fun x => ?_
    change p.ev i (f x) = _
    simpa only [Prod.mk_one_one, map_one, Module.End.one_apply] using hf x i 1

include p in
/-- Frobenius reciprocity in a fibered decomposition. -/
theorem decompose (hs : σ.IsSmooth) :
    (S.mult σ).IsEquiv
      (Rep.pi fun i => (V i).mult (σ.res' i.out.stab)) :=
  ⟨(p.map σ).ofBijective ⟨p.map_injective σ,p.map_surjective G hs⟩⟩

end Fibered

end Frames

end OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing
