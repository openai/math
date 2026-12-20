module
public import OAI.NumberTheory.RankCircuits.Cipher.Strip

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Igneous.Rack
open Cipher EC Leaf
variable {E : Env} {r : Rack} {u : Job E} {A : Type}

namespace Pattern
variable {D : Type} [Finite D] (P : r.Pattern u A D)

def swing (x : D → ZMod E.ℓ) : r.Letters u :=
  ∑ᶠ j, (x j).val • (fun k => r.chop u k.1 (P.mark j k) : r.Letters u)

omit [Finite D] in
theorem swing_row [Fintype D] (x) (k) :
    P.swing x k = r.chop u k.1 (∑ j, (x j).val • P.mark j k) := by
  rw [swing, finsum_eq_sum_of_fintype,Finset.sum_apply,map_sum]
  simp only [Pi.smul_apply,map_nsmul]

theorem modulate_shift (i t b) :
    modulate t b (P.shift i) = P.swing (P.payload b i) := by
  let := Fintype.ofFinite D
  funext k
  rw [swing_row]
  change r.chop u k.1 (∑ c, signal t b c • P.shift i (k,c)) = _
  congr 1
  symm
  refine Fintype.sum_of_injective (P.col i) (P.col i).injective _ _ ?_ ?_
  · intro c h
    simp only [shift]
    rw [Function.extend_apply' _ _ _ h, Pi.zero_apply,smul_zero]
  · intro j
    simp only [shift]
    rw [(P.col i).injective.extend_apply]
    rw [← natCast_zsmul]; rfl

private def patch (d : r.Letters u → Equiv.Perm (r.Bits E)) : Equiv.Perm (r.Packet u) where
  toFun p := (p.1,d p.2.2.1 p.2.1,p.2.2)
  invFun p := (p.1,(d p.2.2.1).symm p.2.1,p.2.2)
  left_inv p := by simp
  right_inv p := by simp

theorem reads [Finite A] [Nonempty A] (h : Cover P.code)
    (c : ℕ) (q : r.Letters u → A)
    (m : ∀ y, Cover (fun x => q (y - P.swing x)))
    (mild : ∀ y z, q (y + c • z) = q y) :
    ∃ d, (P.strip c).Reads (fun p => q p.2.2.1) d := by
  choose w t using (fun y => h.exists_perm (m y))
  let d (y) := (P.separate.trans ((Equiv.piCongrRight
    (fun _ => w y)).prodCongr (Equiv.refl _))).trans P.separate.symm
  have spec y b : P.separate (d y b) =
      (fun i => w y (P.payload b i), (P.separate b).2) := by
    unfold d
    rw [Equiv.trans_apply,P.separate.apply_symm_apply]
    rfl
  refine ⟨patch d, fun p => P.clear_same (p:=patch d p) (q:=p) rfl
    (by have k := congrArg Prod.snd (spec p.2.2.1 p.2.1); exact k) c, ?_⟩
  rintro i _ ⟨x,_,rfl⟩ ⟨a,b,y,e⟩
  change P.code ((P.separate
    (d (y + modulate a b (P.shift i + c • x)) b)).1 i) = q y
  simp only [spec,t,map_add,map_nsmul,P.modulate_shift]
  rw [add_comm (P.swing _) _, ← add_assoc, add_sub_cancel_right, mild]

end Pattern
end Igneous.Rack
end OAI.NumberTheory.RankCircuits
