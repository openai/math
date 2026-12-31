module

public import OAI.NumberTheory.Langlands.LatticeModifications.ScepterBalance
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Consistent
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Predict
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion.Run
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.MatchBase
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Formula theorem for balance -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space GD

namespace Counter

variable {R : Roster} {S : Shape R} {σ : Type}

lemma whereAll_cons (Q : Counter S σ) (d r) :
    Q.whereAll (d :: r) = Q.extent d ∩ Q.whereAll r := by
  ext; simp [whereAll]

lemma Healthy.whereAll {Q : Counter S σ} (h : Q.Healthy) (r) :
    ∃ z : Q.Pixel, z.set = Q.whereAll r := by
  induction r with
  | nil => exact ⟨⊤,by simp [Counter.whereAll]⟩
  | cons d _ ih =>
      obtain ⟨z,e⟩ := ih
      exact ⟨h.pixel d ⊓ z, by rw [whereAll_cons, ← e]; rfl⟩

namespace Battalion

variable [Finite σ] {B : Battalion S σ} {i j : B.I} [B.Rich]

lemma Move.whereAll (f : B.Move i j) (r) :
    (B.q j).whereAll (r.map f.depth) = f.region ((B.q i).whereAll r) := by
  induction r with
  | nil => ext; simp [region,Counter.whereAll]
  | cons d _ ih =>
    rw [List.map_cons,whereAll_cons,f.extent_depth,ih,← f.region_inter,whereAll_cons]

lemma Fades.joint {x : (B.q i).desk.Poly} (r) (hr : r ≠ [])
    (h : Fades i ((B.q i).whereAll r) x) :
    Later i (fun j f => (B.q j).desk.ZeroOn (r.map f.depth) (f.poly x)) := by
  generalize hn : r.length = n
  induction n generalizing i with
  | zero => simp [hr] at hn
  | succ _ ih =>
    rcases r with _|⟨d,_|⟨e,r⟩⟩
    · contradiction
    · exact h.single (by simp [Counter.whereAll])
    refine (later_fuse d e).bind ?_
    rintro j f ⟨c,k⟩
    have v := h.move f
    rw [← f.whereAll, List.map_cons,List.map_cons, whereAll_cons,whereAll_cons,
      ← Set.inter_assoc, ← fuse k, ← whereAll_cons] at v
    refine (ih _ (by simp) v (by simpa using Nat.succ.inj hn)).mono fun _ g w => ?_
    simp only [List.map_cons,List.map_map] at w
    have a := (k.map g.hom).zeroOn w
    simp only [List.map_cons,Move.comp_poly,Move.comp_depth]
    have e : r.map (g.comp f).depth = r.map (g.depth ∘ f.depth) :=
      List.map_congr_left fun _ _ => g.comp_depth f _
    rw [e]
    exact a

end Battalion
end Counter

namespace Mint.City

open Counter Battalion

private lemma extends_on_relation
    {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module ℚ V] [Module ℚ W]
    (L : Submodule ℚ (V × W)) (f : W →ₗ[ℚ] ℂ)
    (h : ∀ w, (0,w) ∈ L → f w = 0) :
    ∃ m : V →ₗ[ℚ] ℂ, ∀ v w, (v,w) ∈ L → m v = f w := by
  let a := (LinearMap.fst ℚ V W).comp L.subtype
  let b := (f.comp (LinearMap.snd ℚ V W)).comp L.subtype
  have e : LinearMap.ker a ≤ LinearMap.ker b := by
    rintro ⟨⟨v,w⟩,p⟩ (eq : v = 0)
    subst v
    exact h _ p
  obtain ⟨m,r⟩ := ((LinearMap.ker a |>.liftQ b e).comp
    a.quotKerEquivRange.symm.toLinearMap).exists_extend
  refine ⟨m,fun v w p => ?_⟩
  simpa [a,b] using DFunLike.congr_fun r
    (a.quotKerEquivRange ((LinearMap.ker a).mkQ ⟨(v,w),p⟩))

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ]
    {A : Type} [Preorder A] {T : Node.Tower R.k A}
    {C : City S σ T} [C.Flourishes] [C.Detects]
    {i : C.Site} {j : ℕ} {κ : Type*} [Fintype κ]
    {c : κ → ℂ} {p : i.Q.desk.Poly}

private lemma on_pixel {z : i.Q.Pixel} {x : κ → (i.spot z).K} {q : κ → i.Q.desk.Poly}
    (b : (i.spot z).Balance (i.Q.value z) j x c p)
    (e : ∀ k, (i.spot z).Match (i.Q.value z) j (x k) (q k)) :
    Fades i z.set ((∑ k, c k • q k) - p) := by
  apply run_zero.mp
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun g => ?_
  let f := g.comp (run i z.set).toLinearMap
  let L : Submodule ℚ ((i.spot z).K × i.Q.desk.Poly) :=
    { carrier := {w | (i.spot z).Match (i.Q.value z) j w.1 w.2}
      zero_mem' := .zero
      add_mem' := Node.Match.add
      smul_mem' := fun _ _ h => Node.Match.smul h _ }
  obtain ⟨m,h⟩ := extends_on_relation L (f.restrictScalars ℚ) (by
    intro w e
    change g (run i z.set w) = 0
    rw [run_zero.mpr (Detects.detect e),map_zero])
  change f _ = 0
  rw [map_sub, sub_eq_zero, ← b m f h, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [h _ _ (e k), map_smul]; rfl

theorem reflect {x : κ → i.view.K} {s : κ → i.Q.desk.Script}
    {r : List i.Q.E}
    (e : ∀ k, i.Entries (s k) j (x k))
    (hr : r ≠ [])
    (b : i.view.BalanceOn i.Q.H j (i.Q.whereAll r) x c p) :
    Later i (fun l f => (C.battalion.q l).desk.SumFormula
      (fun k => f.script (s k)) c (r.map f.depth) (f.poly p)) := by
  classical
  let α := ∀ k, { m // m ∈ s k }
  let rs (a : α) := r ++ Finset.univ.toList.map (fun k => (a k).val.1)
  let num (a : α) := (∑ k, c k • (a k).val.2) - p
  have h (a : α) : Fades i (i.Q.whereAll (rs a)) (num a) := by
    obtain ⟨z,u⟩ := i.healthy.whereAll (rs a)
    have w (v) := z.mem v
    rw [u] at w
    rw [← u]
    exact on_pixel (z:=z) (x:=fun k => (i.near z).kPull (x k))
      (q:=fun k => (a k).val.2) (j:=j) (c:=c) (p:=p)
      (b (i.near z) z.reduced fun v d m => w v d (List.mem_append_left _ m))
      (fun k => e k (a k).property (i.near z) z.reduced (fun v =>
        w v _ (List.mem_append_right _ (List.mem_map.mpr ⟨k,by simp,rfl⟩))))
  have : Later i (fun l f => ∀ a, (C.battalion.q l).desk.ZeroOn
      ((rs a).map f.depth) (f.poly (num a))) :=
    Later.fin fun a => (h a).joint (hr := by simp [rs,hr])
  refine this.mono fun l f u d q m => ?_
  choose d' q' m' hd hq using fun k => f.hom.mem_script.mp (m k)
  rw [show d = f.depth ∘ d' from funext fun k => (hd k).symm,
    show q = f.poly ∘ q' from funext fun k => (hq k).symm]
  simpa only [rs,num,List.map_append,List.map_map,map_sub,map_sum,map_smul] using!
    u (fun k => ⟨(d' k,q' k),m' k⟩)

end Mint.City
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

end
