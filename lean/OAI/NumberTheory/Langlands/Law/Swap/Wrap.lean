module

public import OAI.NumberTheory.Langlands.Law.Swap.Bus
import OAI.NumberTheory.Langlands.Law.Swap.Syntax
import OAI.NumberTheory.Langlands.BiproConcrete
import OAI.NumberTheory.Langlands.Ctx.PositionLaws
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-! # Absorbing an array as a new scalar register -/

noncomputable section
namespace OAI.NumberTheory.Langlands.Law.Swap

open CategoryTheory.Langlands
open scoped Ac
open copies Port

variable {A : Ac.{0}} [Tensor A] {H X : A}
  {I J : Type} [Finite I] [Finite J]

def tap (j : J) (H : A) : Mor (Reg A J ⊗ₒ H) H :=
  bipro.proj (fun _ => tUnit A) j ▷ₐ H ≫ₐ (tLUnit H).hom

def tapAT (j : J) : AT (tRight (Reg A J)) (AF.id A) where
  app X := (tBraid ..).hom ≫ₐ tap j X
  natural f := by unfold tap; dsimp [tRight,AF.id]; strings

variable [Abel A] [TensorExact A]

theorem tap_epi (j : J) (X : A) : ((tapAT j).app X).Epic :=
  (tBraid ..).hom_epic.seq <|
    ((tRight_exact X).map_epic (bipro.proj_epic _ j)).seq (tLUnit _).hom_epic

theorem tap_array (U : Sb (copies I H)) (j : J) :
    (bipro.map (fun _ => tap j H)).push
      (((inr (Reg A J) H).array I).sub U) = U := by
  have e : (((tRight (Reg A J)).biproIso (fun _ : I => H)).trans
      (bipro.iso (fun _ => tBraid ..))).hom ≫ₐ bipro.map (fun _ => tap j H) =
      (tapAT j).app (copies I H) := by
    refine bipro.ext_in fun i => ?_
    refine Eq.trans ?_ ((tapAT j).natural (bipro.proj (fun _ => H) i))
    simp [tapAT]
  rw [inr, array_mk, sub_mk, ← Mor.seq_push, e, AT.push_sub _ _ (tap_epi j _)]
  simp

variable (a : Bus H X)

omit [Abel A] [TensorExact A] in
theorem tap_pin (i j) :
    tap j H ≫ₐ a.pin i ≫ₐ a.wrap.hom =
      (inl (Reg A a.cell) H).insert
        (bipro.proj _ j ≫ₐ bipro.incl (fun _ => tUnit A) i) := by
  rw [insert_inl, ← (unfoldReg _ _).hom_isIso.cancel_right]
  simp only [Bus.pin, Bus.wrap, IsoA.trans_hom, IsoA.symm_hom,
    Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid, IsoA.inv_hom_seq]
  refine bipro.ext_in fun k => ?_
  rw [Mor.seq_assoc, Mor.seq_assoc, unfoldReg_proj, ← Mor.seq_assoc _ (_ ▷ₐ H), ← wr_seq]
  by_cases e : i = k
  · subst k; simp [tap]
  · simp [bipro.incl_proj_ne _ e]
    rw [show (0 : Mor _ _) ▷ₐ H = _ from (tRight H).map_zero .., Mor.zero_seq]


variable [QLinear A]

theorem wrap_reads (S : Syntax (Reg A a.cell ⊗ₒ H)) [Nonempty a.cell]
    (units : ∀ i j, S.writes ((inl (Reg A a.cell) H).insert
      (bipro.proj _ i ≫ₐ bipro.incl (fun _ => tUnit A) j)))
    (U : Sb (copies I X))
    (h : (S.restrict (inr ..)).Sees (a.many I) U) :
    S.reads ((bipro.map (fun _ => a.wrap.hom)).push U) := by
  obtain ⟨j⟩ := ‹Nonempty a.cell›
  let g := (a.many I).iso
  let U' := g.hom.push U
  let V := ((inr (Reg A a.cell) H).array _).sub U'
  let f := bipro.map (fun _ => tap j H) ≫ₐ g.inv ≫ₐ bipro.map (fun _ => a.wrap.hom)
  have e : f.push V = (bipro.map (fun _ => a.wrap.hom)).push U := by
    unfold f V U'
    rw [Mor.seq_push, tap_array, ← Mor.seq_push, IsoA.hom_inv_seq]
  rw [← e]
  refine S.push f ?_ h
  rintro b ⟨c,i⟩
  unfold f
  rw [bipro.entry_map_seq, bipro.entry_seq_map]
  have z := a.many_pin c i
  change bipro.incl _ _ ≫ₐ g.inv = _ at z
  rw [bipro.entry, ← Mor.seq_assoc _ g.inv, z]
  by_cases p : c = b
  · subst c
    simpa [tap_pin] using units j i
  · simpa [bipro.incl_proj_ne_seq _ p] using S.zero


namespace Kit
open Ctx

variable {ι : Type} {obj : Bool → A} {op : ∀ s, ι → Mor (obj s) (obj s)}
  (K : Kit op) {T : Word} (b : Bus (K.obj T) X)

public theorem can_wrap [Nonempty b.cell] (U : Sb (copies I X))
    (h : ∀ S, K.Allows S → S.Sees (b.many I) U) :
    K.Can (T := (leaf (.scalar b.cell)).pair T)
      ((bipro.map (fun _ => b.wrap.hom)).push U) := by
  intro S hs
  apply wrap_reads
  · intro i j
    have t := hs.unit (.inl ..) i j
    unfold seat at t
    rw [Emb.port_inl] at t
    exact t
  · apply h
    have t := hs.restrict (.inr ..)
    unfold seat at t
    rw [Emb.port_inr] at t
    exact t

end Kit
end OAI.NumberTheory.Langlands.Law.Swap
