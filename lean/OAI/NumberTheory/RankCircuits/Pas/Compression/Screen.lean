module
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Hot
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Depth
public import OAI.NumberTheory.RankCircuits.Pas.Block.Sieve

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth Square
open Igneous Igneous.Freeze
open Classical

@[internal] def fleck {S : Obj.{0}} (p : HPrime) (k : S ⟶ᵢ fixed ℤ) : S ⟶ᵢ fixed ℤ :=
  ★(fun i => (k i) % (p.val : ℤ))

@[internal] def fleckStep {S : Obj.{0}} (p : HPrime) (k : S ⟶ᵢ fixed ℤ) :=
  fleck p (drive • k)

namespace Compression
variable {S : Obj.{0}} {m : ℕˢ}

@[internal] def smallAxis (x : HP S (HFin (2*m))) : HP S (HFin m) :=
  hpSub x ★(Port.half m)

@[internal] def bit (x : HP S (HFin (2*m))) : HP S (fixed Bool) :=
  hpSub x ★(Port.coin m)

@[internal] def bitShift (x : HP S (HFin (2*m))) : S ⟶ᵢ fixed ℤ :=
  ★(x.coinCut)

@[internal] def denMatrix (S : Obj.{0}) (m : ℕˢ) : zMat S := ★(Port.denMatrix S m)


variable {z : Archive} (T : Torch z) (p : HPrime)

lemma sound (ht : TestPrime z.E p) :
    ∀ k σ q, UnitOver p (tilt T.c T.y σ k q) := by
  intro k σ q
  obtain ⟨i⟩ := (inferInstance : Nonempty z.Spect)
  simpa only [T.rock_apply,iconst_apply] using T.rock_cooled ht (iconst _ k) σ i q


@[internal] def cast (u : Swarm z) : z.main.localMat p :=
  z.main.atPrime p (T.branch u)

lemma cast_ok (ht : TestPrime z.E p) {u} (hu : Cooled p u) :
    z.main.OkLocal (cast T p u) :=
  (hu.unitLocal T ht).1

@[internal] def flaw (x : HP z.Spect (HFin m)) (t : Steps z) : z.main.localMat p :=
  let E := z.hitch p (hpShift x t)
  cast T p ((T.rock (fleckStep p (hpNode x + t)))⁻¹) *
    E * cast T p (T.rock (fleckStep p (hpNode x))) - E

lemma flaw_ok (ht : TestPrime z.E p) (x : HP z.Spect (HFin m)) (t : Steps z) :
    z.main.OkLocal (flaw T p x t) :=
  .sub (.mul (.mul (cast_ok T p ht (T.rock_cooled ht _).inv)
    (z.hitch_ok _ _)) (cast_ok T p ht (T.rock_cooled ht _))) (z.hitch_ok _ _)

section
open EC

variable {E : Env} {J : Job E}
variable {S I : Type} {m : ℕ}

private def batch (p : Nat.Primes) (c : ℕ) (y : Dot E → Z)
    (σ : J.Gal) (a k : ℤ) : Keys.Board J → J.K :=
  Keys.tilt J c y σ ((a • k) % (p.val : ℤ))


private def mix [Fintype (S × I)] (A : Keys.Action J I)
    (p : Nat.Primes) (c : ℕ) (y : Dot E → Z) (σ : J.Gal) (a : ℤ)
    (x : Port S (Fin m)) (t : S → ℤ) :=
  let R := batch p c y σ a
  let D := strandZ I J.K (x.vary fun s => shiftM m (t s))
  bundle (fun s => Keys.mat A ((R ((x.get s : ℤ)+t s))⁻¹)) *
    D * bundle (fun s => Keys.mat A (R (x.get s))) - D

private lemma finite_compress (p : Nat.Primes) (ht : J.Test p)
    (f : Finite S) (r : Finite I) [ft : Fintype (S × I)]
    (x : Port S (Fin (2*m))) (t : ℤ) (e : ℕ) (h : p.val * e ≤ m+1)
    (a : ℤ) (c : ℕ) (y : Dot E → Z) (A : Keys.Action J I)
    (hs : ∀ k σ q, Keys.tilt J c y σ k q ≠ 0 ∧
      ∀ w : FinEmb J.K p, ‖w (Keys.tilt J c y σ k q)‖ = 1) :
    ∃ B C : Matrix S S ℤ, ∀ v : FinEmb J.K p, ∀ σ : J.Gal,
      clipMat (verticalAt v σ) e
        (strandZ I J.K (Port.denMatrix S (2*m)) * mix A p c y σ a x (fun _ => t)) =
      clipMat (verticalAt v σ) e
        (strandZ I J.K B * mix A p c y σ a (x.sub (Port.half m)) x.coinCut * strandZ I J.K C) := by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite I
  obtain rfl : ft = instFintypeProd S I := Subsingleton.elim ..
  obtain ⟨B,C,g⟩ := Port.clip_sieve_eq (I := I) (K := J.K) p x t e h
  refine ⟨B,C,fun v σ => ?_⟩
  let R := batch p c y σ a
  have pr : Function.Periodic R p.val := fun k => by
    unfold R batch
    simp only [smul_eq_mul, mul_add, Int.add_mul_emod_self_right]
  refine g (verticalAt v σ) (fun k => Keys.mat A (R k)) (fun k => Keys.mat A (R k)⁻¹)
    ?_ ?_ (pr.comp (Keys.mat A)) (pr.comp (fun u => Keys.mat A u⁻¹)) ?_
  · intro k i j
    rw [tin_iff]
    exact Keys.floor_mat _ ht _ (fun q => ((hs _ _ _).2 _).le) ..
  · intro k i j
    rw [tin_iff]
    refine Keys.floor_mat _ ht _ (fun q => ?_) ..
    rw [Pi.inv_apply,map_inv₀,norm_inv]
    exact le_of_eq (by unfold R batch; rw [(hs _ _ _).2,inv_one])
  · intro k
    rw [Keys.mat_comm]
    exact Keys.mat_inv_right _ _ (fun q => (hs _ _ _).1)

end

private abbrev recall {α : Sort*} {x : α} (_ : x=x) := x

set_option synthInstance.maxSize 4096

lemma flaw_compress (ht : TestPrime z.E p)
    (x : HP z.Spect (HFin (2*m))) (t : ℤˢ) (e : ℕˢ) (h : p.nat * e ≤ m+1) :
    ∃ A B, z.main.MatchTint e
      (z.hitch p (denMatrix z.Spect (2*m)) * flaw T p x (iconst _ t))
      (z.hitch p A * flaw T p (smallAxis x) (bitShift x) * z.hitch p B) := by
  have hs := sound T p ht
  have f : HFinite z.Spect := inferInstance
  have r : HFinite (Rest z) := inferInstance
  have a := Eq.refl drive
  have c := Eq.refl T.c
  have y := Eq.refl T.y
  have l := Eq.refl T.keys
  standardize with h ht hs f r a c y l
  let := f
  let := r
  exact @finite_compress _ _ _ _ _ p ht f r (Fintype.ofFinite _) x t e h
    (recall a) (recall c) (recall y) (recall l) hs


end Compression
end OAI.NumberTheory.RankCircuits.Pas
