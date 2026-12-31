module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedPostmark
import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Field
import OAI.NumberTheory.Langlands.LatticeModifications.GluePoint

/-!
# Volume at every rational lattice

Intro sampler normalization; lines 225–229.
-/

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.J
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E}
    {A : CommAlgCat.{0} k}

variable [PerfectRing A p] (hA : IsField A)

include hA

omit [Finite E] in
private lemma faithful :
    Function.Injective ((lat p k n).map (fromBase A)) := by
  let : Field A := hA.toField
  let : Field (baseAlg k) := inferInstanceAs (Field k)
  intro x y h
  obtain ⟨x,rfl⟩ := Lat.pt_bijective.surjective x
  obtain ⟨y,rfl⟩ := Lat.pt_bijective.surjective y
  rw [← Lat.pt_map, ← Lat.pt_map] at h
  have e := Lat.pt_bijective.injective h
  rw [le_antisymm (Lat.map_le_map_iff.mp e.le) (Lat.map_le_map_iff.mp e.ge)]

set_option backward.isDefEq.respectTransparency.types false in
omit [Finite E] in
private lemma single {f g : pt k ⟶ marked p k σ ([] : List (Step n E))}
    (h : (f.app (A := A) ⟨⟩).1.src = (g.app (A := A) ⟨⟩).1.src) : f = g := by
  suffices s : f.app (A := baseAlg k) ⟨⟩ = g.app (A := baseAlg k) ⟨⟩ by
    apply Space.hom_ext
    intro B _
    exact (f.naturality (fromBase B) ⟨⟩).trans
      ((congrArg _ s).trans (g.naturality (fromBase B) ⟨⟩).symm)
  change (f.app ((pt k).map (fromBase _) ⟨⟩)).1.src =
    (g.app ((pt k).map (fromBase _) ⟨⟩)).1.src at h
  rw [Hom.naturality, Hom.naturality] at h
  apply Subtype.ext
  apply Path.ext_of_le
  intro j hj
  rw [Nat.eq_zero_of_le_zero hj, Path.v_zero, Path.v_zero]
  exact funext fun i => faithful hA (congrFun h i)

section
variable [PostmarkAPI p k n E]
open latSpace

private lemma fixed_std (j : J p k n σ) :
    (translate j).app (std p n E A) = std p n E A ↔ j ∈ unit p k n σ := by
  rw [← PostmarkAPI.seal_std (a := 0), Postmark.Seal, Postmark.mark_std]
  exact ⟨fun e => single hA e.symm,
    fun e => congrArg (fun f : pt k ⟶ marked p k σ ([] : List (Step n E)) =>
      (f.app (A := A) ⟨⟩).1.src) e.symm⟩

private lemma move {L : latSpace p k n E A}
    (hL : (F p k n 1 σ).app L = L) :
    ∃ j : J p k n σ, (translate j).app (std p n E A) = L := by
  let : Field A := hA.toField
  have each (x y : lat p k n A) : Commens x y := by
    obtain ⟨x,rfl⟩ := Lat.pt_bijective.surjective x
    obtain ⟨y,rfl⟩ := Lat.pt_bijective.surjective y
    exact (x.commens y).map Lat.shrinkHom_pt
  let m : marked p k σ ([] : List (Step n E)) A :=
    ⟨(chain.nil ..).app L, hL.symm, Commens.pi fun _ => each _ _⟩
  obtain ⟨a,h⟩ := marked.piece_covers m
  let l : pegs p k n σ a A := ⟨m,h⟩
  obtain ⟨z,hz⟩ := PostmarkAPI.cover σ a (Space.point l (IsLocalRing.closedPoint A))
  obtain ⟨t,et⟩ := (PostmarkAPI.open_peg z).exists_lift_localRing l hz
  obtain ⟨j,hj⟩ := PostmarkAPI.exists_seal z
  refine ⟨j, ?_⟩
  change z.mark = _ at hj
  have hm : z.mark.app t = m := congrArg Subtype.val et
  rw [hj] at hm
  exact congrArg (fun x => x.1.src) hm

end
omit hA

open latSpace MeasureTheory

omit [PerfectRing A p] [Finite E] in
private lemma mul_app (i j : J p k n σ) (L : latSpace p k n E A) :
    (translate (i*j)).app L = (translate i).app ((translate j).app L) := by
  change (ghostAc p k n E).act (J.point A (i*j)) L = _
  rw [map_mul]; exact Gr.Ac.mul_act ..

omit [PerfectRing A p] [Finite E] in
private lemma one_app (L : latSpace p k n E A) :
    (translate (1 : J p k n σ)).app L = L := by
  change (ghostAc p k n E).act (J.point A (1 : J p k n σ)) L = _
  rw [map_one, Gr.Ac.one_act]

include hA

/-- Volume one at every rational lattice, by conjugacy (empty-marked-chain
description gives a translator and identifies the standard stabilizer,
working also at a perfect extension-field point). -/
public theorem rational_volume [PostmarkAPI p k n E] [Valid p k n σ]
    {L : latSpace p k n E A} (hL : (F p k n 1 σ).app L = L) :
    IsOpen {j : J p k n σ | (translate j).app L = L} ∧
    haar p k n σ {j | (translate j).app L = L} = 1 := by
  obtain ⟨g,hg⟩ := move hA hL
  have c := Valid.co (p := p) (k := k) (n := n) (σ := σ)
  suffices e : {j : J p k n σ | (translate j).app L = L} =
      (· * g) ⁻¹' ((g⁻¹ * ·) ⁻¹' (unit p k n σ : Set _)) by
    rw [e, measure_preimage_mul_right, measure_preimage_mul]
    exact ⟨(c.isOpen.preimage (continuous_const.mul continuous_id')).preimage
      (continuous_id'.mul continuous_const), Valid.one⟩
  rw [← hg]
  ext j
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, ← fixed_std hA]
  rw [mul_app, mul_app]
  constructor
  · intro h
    rw [h, ← mul_app, inv_mul_cancel, one_app]
  · intro h
    apply congrArg (translate g).app at h
    rwa [← mul_app, mul_inv_cancel, one_app] at h

end OAI.NumberTheory.Langlands.LatticeModifications.J
