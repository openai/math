/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Mail.Bundle

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

open Spectrum DeskTheory WPrism.Ray
variable {S : Scene} {α : Type}

namespace Cabin
variable {P} (X : Cabin P)

variable {L : Type}
local notation "I" => Gal(K/ℚ) × L

/-- Collapse each lane by CRT -/
def braid : (I → P.T) →ₗ[P.T] (L → P.F) where
  toFun x i := P.stitch X.j X.m (fun σ => P.ι (x (σ,i)))
  map_add' := by intro x y; ext; simp [stitch_eq,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro t x; ext
    simp [stitch_eq,Algebra.smul_def,Finset.mul_sum,mul_left_comm]

lemma braid_at (x : I → P.T) (σ i) :
    P.atX (X.beta σ) (X.braid x i) = P.atX (X.beta σ) (P.ι (x (σ,i))) :=
  P.stitch_at ..

lemma braid_sep (x : I → P.T) : X.braid x ∈ lanes L X.sep :=
  mem_lanes.mpr (fun _ => P.stitch_sep _ _ (fun _ => P.ι_lat _ _))

def weave (K : P.Rack L) : Plane P I := K.comap X.braid

variable {K₁ : P.Rack L}

lemma weave_in (g : lanes L X.ghost ≤ K₁) {x : I → P.T} {y} (m : y ∈ K₁)
    (e : ∀ σ i, P.atX (X.beta σ) (P.ι (x (σ,i))) = P.atX (X.beta σ) (y i)) :
    x ∈ X.weave K₁ := by
  change X.braid x ∈ K₁
  suffices h : X.braid x - y ∈ lanes L X.ghost from
    sub_add_cancel (X.braid x) y ▸ add_mem (g h) m

  apply mem_lanes.mpr; intro i
  rw [Pi.sub_apply,ghost,P.mem_I,map_sub,sub_eq_zero]
  exact P.combine_B _ _ (fun σ => (X.braid_at x σ i).trans (e σ i))

lemma weave_cost (g : lanes L X.ghost ≤ K₁) :
    P.len (X.weave K₁) ⊤ = P.len K₁ (lanes L X.sep) := by
  suffices e : rix (X.weave K₁) ⊤ = rix K₁ (lanes L X.sep) by rw [len,len,e]
  refine rix_via X.braid (fun _ _ => Iff.rfl) (fun _ _ => X.braid_sep _) ?_
  intro y m
  choose r e using (fun i => (P.sep_iff _ _).mp (mem_lanes.mp m i))
  refine ⟨fun j => r j.2 j.1,trivial,g (mem_lanes.mpr (fun i => ?_))⟩
  rw [Pi.sub_apply,ghost,P.mem_I,map_sub,sub_eq_zero]
  exact e i

lemma weave_floor (D : P.Pane)
    (pk : ∀ x ∈ lanes L X.sep, (↑(P.pp ^ D.k) : P.F) • x ∈ K₁)
    (ud : ∀ x ∈ lanes L X.sep, (↑(P.uu ^ D.d) : P.F) • x ∈ K₁) :
    D.plinth I ≤ X.weave K₁ := by
  intro x m
  change X.braid x ∈ K₁
  choose y z e using fun i => mem_box.mp (mem_lanes.mp m i)
  have t : x = P.pi ^ D.k • y + P.U ^ D.d • z := funext e
  rw [t,map_add,map_smul,map_smul]
  rw [pp_pow] at pk
  rw [uu_pow] at ud
  rw [← algebraMap_smul P.F (P.pi ^ D.k), ← algebraMap_smul P.F (P.U ^ D.d)]
  exact add_mem (pk _ (X.braid_sep _)) (ud _ (X.braid_sep _))

lemma warp (g : lanes L X.ghost ≤ K₁) [DecidableEq I] (i : I) :
    Pi.single i (X.beta i.1) ∈ X.weave K₁ := by
  refine X.weave_in g (zero_mem K₁) (fun σ j => ?_)
  rcases eq_or_ne (σ,j) i with e|n
  · subst i; simp [P.atX_self]
  · simp [n]
end Cabin
end OAI.NumberTheory.RankCircuits.Square
