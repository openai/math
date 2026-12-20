module
public import OAI.NumberTheory.RankCircuits.Crystal.Wave
public import OAI.NumberTheory.RankCircuits.Lantern.Codon
public import OAI.NumberTheory.EllipticRank.Brief.Small

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
open NSA Igneous ScaleSeq Growth Ramp
open scoped Rack

set_option synthInstance.maxSize 4096

@[internal] def CoupleEnd (E : EC.Env) : Obj := ★[u := job E](Wire.Duo u →+ Wire.Duo u)

variable {E : EC.Env}

@[brief] theorem terse_duet (a : Duet) : Terse a := by
  apply terse_info (by brief)
  have h : info Duet = hlog (levelCount * (copyCount * (copyCount : ℝˢ))) := by
    standardize; simp
  let x : ℝˢ := levelCount * (copyCount * (copyCount : ℝˢ))
  have hx : 1 ≤ x := by unfold x; trop
  have l : 0 ≤ hlog x ∧ hlog x ≤ x := by
    standardize with hx
    exact ⟨Real.log_nonneg hx,Real.log_le_self (by linarith)⟩
  rw [h]; unfold x at l; trop

theorem info_couple : info (Couple E) ≺ Q 502 := by
  rw [Couple,GridM,info_array,info_grid,master_cast,
      show hcard Legs = 2 by standardize; simp]
  norm_num
  trop

@[brief] theorem terse_cord (x : Cord E) : Terse x := by
  apply terse_info (by brief)
  rw [Cord,info_array]
  have h : 0 ≤ (hcard Col : ℝˢ) := by standardize; positivity
  trop [col_card_bound,info_couple (E:=E)]

namespace Wire
open EC

variable {u : Job E}

private def ax (i : Fin 2) : Grid u.d :=
  Grid.ofPair (if i = 0 then (1,0) else (0,1))

private def byColumns (f : Duo u →+ Duo u) (i j : Fin 2) : Duo u :=
  f (Pi.single i (ax j))

private lemma byColumns_injective : Function.Injective (@byColumns E u) := by
  intro f g e
  apply AddMonoidHom.ext; intro x
  conv => lhs; rw [← Finset.univ_sum_single x]
  conv => rhs; rw [← Finset.univ_sum_single x]
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h j : f (Pi.single i (ax j)) = g (Pi.single i (ax j)) :=
    congrFun (congrFun e i) j
  obtain ⟨⟨a,b⟩,he⟩ := Grid.ofPair.surjective (x i)
  have : x i = a.val • ax 0 + b.val • ax 1 := by
    simp [← he,ax,← map_nsmul,← map_add,nsmul_eq_mul]
  rw [this]
  simp only [Pi.single_add,Pi.single_smul,map_add,map_nsmul,h]

end Wire

@[brief] theorem terse_end (f : CoupleEnd E) : Terse f := by
  let c : CoupleEnd E ⟶ᵢ Legs ⟶ᵢ Legs ⟶ᵢ Couple E := ★(Wire.byColumns)
  apply Brief.of_injective (by brief) (f:=c) (by brief) (by
    unfold Function.Injective; standardize; exact Wire.byColumns_injective)
  apply terse_info (by brief)
  rw [info_array,info_array,show hcard Legs = 2 by standardize; simp]
  norm_num
  trop [info_couple (E:=E)]

@[brief] theorem terse_aut (f : CoupleAut E) : Terse f := by
  let c : CoupleAut E ⟶ᵢ CoupleEnd E := ★(fun f => f.toAddMonoidHom)
  apply Brief.of_injective (by brief) (f:=c) (by brief) (by
    unfold Function.Injective; standardize; intro f g h
    exact AddEquiv.ext (fun x => DFunLike.congr_fun h x))
  exact terse_end _

namespace Wire

private def chip {r : Rack} (u : EC.Job E) (s : r.Move) (b : r.Tile) :
    r.Col → r.Col → ZMod u.d :=
  fun i j => (s.paint b).mat.val i j

private lemma chip_sound {r : Rack} (u : EC.Job E) (s t : r.Move) (b : r.Tile)
    (e : chip u s b = chip u t b) :
    Rack.paintPacket u (s.paint b) = Rack.paintPacket u (t.paint b) := by
  apply Equiv.ext; intro x
  refine Prod.ext ?_ rfl
  funext i
  change stir _ _ _ = stir _ _ _
  rw [stir_apply,stir_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zsmul_eq_mul,zsmul_eq_mul]
  exact congrArg (· * _) (congrFun (congrFun e _) j)

end Wire

@[brief] theorem terse_movePacket (s : Move) (b : Tile) : Terse (movePacket E s b) := by
  let c : Move ⟶ᵢ Col ⟶ᵢ Col ⟶ᵢ HZMod (masterN E) :=
    ★[u:=job E](fun s => Wire.chip u s b)
  have h : Terse (c s) := by
    apply terse_info (by brief)
    rw [info_array,info_array,info_zmod,master_cast]
    have : 0 ≤ (hcard Col : ℝˢ) := by standardize; positivity
    trop [col_card_bound]
  obtain ⟨t,tt,e⟩ := Brief.pullback (by brief) (f:=c) (by brief) h ⟨s,rfl⟩
  have p : movePacket E t b = movePacket E s b := by
    standardize with e; exact Wire.chip_sound _ _ _ _ e
  rw [← p]
  brief

end OAI.NumberTheory.RankCircuits.Crystal.Deck
