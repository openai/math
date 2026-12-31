module

public import OAI.NumberTheory.Langlands.Ctx.Part.Partition
public import OAI.NumberTheory.Langlands.Law.Load
import OAI.NumberTheory.Langlands.Ctx.PositionLaws

/-!
# Two-color interpretation of exchange

Partition a swap word by labels and load it through the
box-product diagram of tensor.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law.Swap

open CategoryTheory.Langlands

open scoped Ac
open Ctx

variable {A : Ac.{0}} [Tensor A]

/-- The tensor diagram. -/
abbrev boxTensor (A : Ac.{0}) [Tensor A] : AF (bx A A) A :=
  BoxAc.lift (tensorBi A)

namespace Kit
variable [Abel A] {ι : Type} {H : Bool → A} {op : ∀ s, ι → Mor (H s) (H s)}
  (K : Kit op) {L R T X : Word}

def color : Label → Bool
  | .target s => s
  | _ => false

variable (p : Part color L R T)

def tint : IsoA (boxTensor A (packet (K.obj L) (K.obj R))) (K.obj T) :=
  p.e.coh K.label

open Port

theorem red (d : Emb X L) (f : Mor (K.obj X) (K.obj X)) :
    (boxTensor A).Carries (K.tint p) (K.tint p)
      ((BoxAc.box A A).map ((K.seat d).insert f) (aid _))
      ((K.seat (d.trans p.red)).insert f) := by
  rw [seat, seat,Part.red,Emb.port_trans,Emb.port_trans,Emb.port_inl,Iso.port_emb,
    insert_trans,insert_trans,insert_inl,insert_ofIso]
  exact ((K.tint p).hom_inv_seq _).symm

theorem blue (d : Emb X R) (f : Mor (K.obj X) (K.obj X)) :
    (boxTensor A).Carries (K.tint p) (K.tint p)
      ((BoxAc.box A A).map (aid _) ((K.seat d).insert f))
      ((K.seat (d.trans p.blue)).insert f) := by
  rw [seat,seat,Part.blue,Emb.port_trans,Emb.port_trans,Emb.port_inr,Iso.port_emb,
    insert_trans,insert_trans,insert_inr,insert_ofIso]
  exact ((K.tint p).hom_inv_seq _).symm

section Seeds

variable [TensorExact A]

/-- Load an array cut on the red half. -/
private theorem seed_at {I : Type} [Finite I] {P Q T : A}
    (e : IsoA (boxTensor A (packet P Q)) T) (S : Sb (copies I P)) :
    ∃ V, Binder.Reads (boxTensor A) ((boxTensor A).biproFrame (fun _ => e)) V
      (((Port.mk (X := P) Q e).array I).sub S) := by
  let F := boxTensor A
  let B := (BoxAc.box A A).right Q
  change IsoA (F (B P)) T at e
  let f := B.map S.incl ≫ₐ (B.biproIso ..).hom
  let d := ((B.seq F).biproIso (fun _ : I => P)).trans (bipro.iso fun _ => e)
  have a : F.map f ≫ₐ (F.biproFrame (fun _ => e)).hom =
      (B.seq F).map S.incl ≫ₐ d.hom := by
    apply bipro.ext_in
    intro i
    rw [Mor.seq_assoc,← (F.carries_proj_bipro (fun _ => e) i).comm,
      ← Mor.seq_assoc,← F.map_seq]
    unfold f d
    simp only [Mor.seq_assoc,AF.biproIso_hom_proj,IsoA.trans_hom,bipro.iso_hom,bipro.map_proj,
      AF.biproIso_hom_proj_seq]
    rw [F.map_seq, Mor.seq_assoc]
    rfl
  erw [array_mk,sub_mk]
  refine ⟨Binder.image f, ?_⟩
  rw [Binder.Reads,Binder.image_cut]
  change (F.map f).range = (F.biproFrame _).hom.pull (d.hom.push ((B.seq F).map _).range)
  rw [← Mor.range_seq, ← a, Mor.range_seq, (F.biproFrame _).hom_monic.pull_push]

end Seeds

variable [QLinear A] [TensorExact A]

theorem read_color {I : Type} [Finite I] {J : Sb (copies I (K.obj T))} (h : K.Can J) :
    ∃ V, Binder.Reads (boxTensor A) ((boxTensor A).biproFrame (fun _ => K.tint p)) V J := by
  let F := boxTensor A
  have rat (q : ℚ) : ∃ u, F.Carries (K.tint p) (K.tint p) u (q • aid (K.obj T)) := by
    let B := (BoxAc.box A A).right (K.obj R)
    let G := B.seq F
    refine ⟨B.map (q • aid _), ?_⟩
    change G.map (q • aid (K.obj L)) ≫ₐ _ = _
    rw [G.map_qsmul,G.map_aid,Mor.qsmul_seq,Mor.seq_qsmul,Mor.aid_seq,Mor.seq_aid]
  apply h (loaded F _ rat)
  constructor
  · rintro (_|_) d i
    · obtain ⟨_,rfl⟩ := p.red_only d (fun _ => rfl)
      exact ⟨_,K.red ..⟩
    · obtain ⟨_,rfl⟩ := p.blue_only d (fun _ => rfl)
      exact ⟨_,K.blue ..⟩
  · intro _ _ d i j
    obtain ⟨_,rfl⟩ := p.red_only d (fun _ => rfl)
    exact ⟨_,K.red ..⟩
  · intro d _
    obtain ⟨l,r,w⟩ := p.split d
    have e := congrArg (fun z => Iso.coh z K.label) w
    simp only [Iso.coh_trans,Iso.coh_pair] at e
    exact ⟨(BoxAc.box A A).map (l.coh K.label).hom (r.coh K.label).hom, congrArg IsoA.hom e⟩
  · intro d i
    obtain ⟨_,rfl⟩ := p.red_only d (fun _ => rfl)
    rw [seat,Part.red,Emb.port_trans,Emb.port_trans,Emb.port_inl,Iso.port_emb,inl_ofIso,
      array_trans,sub_trans]
    exact seed_at (P := K.obj L) (K.tint p) _

end Kit
end OAI.NumberTheory.Langlands.Law.Swap

