module

public import OAI.NumberTheory.Langlands.LatticeModifications.Panel
public import OAI.NumberTheory.Langlands.FlagPoint.AlgebraBasic
import OAI.Algebra.Langlands.SpanSquare

/-!
# Transport of flags in residue bundles

Pointwise equivalence, natural on perfect rings.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space _root_.CategoryTheory

namespace latSpace

open Algebra.Langlands

section
variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {m : ℕ} {r : Fin m → ℕ}
  (f : M ≃ₗ[R] N) (x : FlagPoint R M r)

lemma flag_mem (v i) :
    f v ∈ (x.map (IsBC.equiv f)).F i ↔ v ∈ x.F i := by
  rw [FlagPoint.map_F,spanMap_eq_map]
  constructor
  · rintro ⟨w,hw,e⟩
    exact (f.injective e : w = v) ▸ hw
  · exact fun h => ⟨_,h,rfl⟩

lemma flag_linv :
    (x.map (IsBC.equiv f)).map (IsBC.equiv f.symm) = x := by
  apply FlagPoint.ext
  funext i
  refine Submodule.ext (fun v => ?_)
  conv_lhs => rw [← f.symm_apply_apply v]
  rw [flag_mem,flag_mem]

def flagsVia : FlagPoint R M r ≃ FlagPoint R N r where
  toFun := FlagPoint.map (IsBC.equiv f)
  invFun := FlagPoint.map (IsBC.equiv f.symm)
  left_inv := flag_linv f
  right_inv := flag_linv f.symm

end

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type}
  {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
  {L : Lats p n E A} {x : latSpace p k n E A} {y : latSpace p k n E B}
  {m : ℕ} {r : Fin m → ℕ}

def flags (e : E) (h : L.pt = x) :
    FlagPoint A (L e).Red r ≃ FlagPoint A ((red p k n e).obj x) r :=
  flagsVia (lat.redEquiv (congrFun h e))

lemma mem_flags (e : E) (h : L.pt = x) (F : FlagPoint A (L e).Red r) (v i) :
    lat.redEquiv (congrFun h e) v ∈ (flags e h F).F i ↔ v ∈ F.F i :=
  flag_mem (N := (red p k n e).obj x) ..

lemma map_flags (e : E) (φ : A ⟶ B) (g : (latSpace ..).map φ x = y)
    (h : L.pt = x) (h' : (L.map φ.hom.toRingHom).pt = y)
    (F : FlagPoint A (L e).Red r) :
    (flags e h F).map ((red p k n e).isBC φ g) =
      flags e h' (F.map (((L e).isBC_baseMap _).change (τ := φ.hom.toRingHom) rfl)) := by
  apply FlagPoint.ext; funext i
  apply spanMap_square
  intro v
  obtain ⟨v,rfl⟩ := (L e).surjective_red v
  have eg : (lat ..).map φ (x e) = y e := congrFun g e
  let M := L.map φ.hom.toRingHom e
  have hx : (L e).pt = x e := congrFun h e
  have hy : M.pt = y e := congrFun h' e
  let w := (L e).baseMap φ.hom.toRingHom v
  have j : Change.map (τ := φ.hom.toRingHom) (by rfl)
      ((L e).baseMap φ.hom.toRingHom) ((L e).red v) = M.red w :=
    Change.map_toChange ..
  change (lat.red ..).map φ eg (lat.redEquiv hx _) = lat.redEquiv hy _
  erw [j,lat.redEquiv_red,lat.redEquiv_red]
  exact lat.map_residue _ _ _ _ _ _ (fun _ => rfl)

end latSpace

end OAI.NumberTheory.Langlands.LatticeModifications
