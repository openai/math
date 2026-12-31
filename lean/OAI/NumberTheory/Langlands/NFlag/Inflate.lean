module

public import OAI.NumberTheory.Langlands.ArrayHead
public import OAI.NumberTheory.Langlands.NFlag.Close
public import OAI.NumberTheory.Langlands.NFlag.CrossAction
public import OAI.NumberTheory.Langlands.Port.Rect
public import OAI.NumberTheory.Langlands.TensorMeasured
import OAI.CategoryTheory.Langlands.TensorScaling

/-! # Inflate flags by a port -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.NFlag

open CategoryTheory.Langlands

open scoped Ac
open bipro

variable {A : Ac} [Abel A] {n : ℕ} {X Y Z : A}
  {I J K : Type*} [Finite I] [Finite J] [Finite K]

theorem close_along_iff {F : NFlag n (Sb X)} {G : NFlag n (Sb Y)} (e : IsoA X Y) (k) :
    Close (F.along e) G k ↔ Loss e.hom F G k ∧ Loss e.inv G F k := by
  simp only [Loss, Close, ge_along, Mor.sends_iff_push,
    e.push_eq_pull, Mor.push_le_iff]

theorem Close.head {x : I → A} {F G : NFlag n (Sb (bipro x))} {k}
    (h : Close F G k) (o : LinearOrder I) (i) :
    Close (F.head o i) (G.head o i) k :=
  h.map (f := fun U => Sb.head U o i) (fun _ _ l => Sb.head_mono o l i) (fun _ => rfl) (fun _ => rfl)

omit [Abel A] in
private theorem pack_equivar (e : K ≃ I × J) (a : IsoA X Y) :
    (bipro.iso (fun _ => bipro.iso (fun _ => a))).trans (copies.packProd Y e) =
      (copies.packProd X e).trans (bipro.iso (fun _ => a)) := by
  apply IsoA.ext
  refine ext_in fun k => ?_
  obtain ⟨⟨i,j⟩,rfl⟩ := e.symm.surjective k
  simp [copies.pack_project]
  rw [← Mor.seq_assoc (copies.packProd X e).hom, copies.pack_project, Mor.seq_assoc]

theorem tile_along (F : NFlag n (Sb (copies J X))) (e : K ≃ I × J) (a : IsoA X Y) :
    (F.along (bipro.iso (fun _ => a))).tile e =
      (F.tile e).along (bipro.iso (fun _ => a)) := by
  rw [tile, tile, along_seq, ← pack_equivar, ← along_seq, ← direct_along]

theorem group_along (F : NFlag n (Sb (copies K X))) (e : K ≃ I × J) (a : IsoA X Y) :
    (F.along (bipro.iso (fun _ => a))).group e =
      (F.group e).along (bipro.iso (fun _ => bipro.iso (fun _ => a))) := by
  rw [group, group, along_seq, along_seq]
  congr 1
  let d := copies.packProd Y e
  suffices ∀ b, (copies.packProd X e).trans b =
      (bipro.iso (fun _ => bipro.iso (fun _ => a))).trans d →
      b.trans d.symm =
        (copies.packProd X e).symm.trans (bipro.iso (fun _ => bipro.iso (fun _ => a))) from
    this _ (pack_equivar e a).symm
  intro b h
  replace h := congrArg (fun z => (copies.packProd X e).symm.trans (z.trans d.symm)) h
  simpa [← IsoA.trans_assoc, IsoA.trans_assoc _ d d.symm] using h

theorem switchRms_along [Measured A] (F : NFlag n (Sb (copies J X))) (a : IsoA X Y) :
    (F.along (bipro.iso (fun _ => a))).switchRms = F.switchRms := by
  simp [switchRms, replicate, other_eq_tile, tile_along]

variable [Tensor A]
section
variable [TensorExact A] (F : NFlag n (Sb X))

def inflate (p : Port X Y) : NFlag n (Sb Y) :=
  F.map p.sub p.sub_mono p.sub_top p.sub_bot

@[simp] theorem ge_inflate (p : Port X Y) (i) :
    (F.inflate p).ge i = p.sub (F.ge i) := rfl

theorem Close.inflate {F G : NFlag n (Sb X)} {k} (h : Close F G k) (p : Port X Y) :
    Close (F.inflate p) (G.inflate p) k :=
  h.map p.sub_mono (fun _ => rfl) (fun _ => rfl)

@[simp] theorem inflate_inl (P : A) :
    F.inflate (Port.inl X P) = F.transport (tRight P) := by
  ext i : 1; simp

theorem inflate_iso (e : IsoA X Y) :
    F.inflate (Port.ofIso e) = F.along e := by
  ext i : 1; simp [Port.sub_ofIso]

theorem inflate_trans (p : Port X Y) (q : Port Y Z) :
    F.inflate (p.trans q) = (F.inflate p).inflate q := by
  ext i : 1; simp [Port.sub_trans]

@[simp] theorem inflate_refl : F.inflate (Port.refl _) = F := by
  ext i : 1; simp

theorem inflate_mk (P : A) (e : IsoA (X ⊗ₒ P) Y) :
    F.inflate (Port.mk P e) = (F.transport (tRight P)).along e := by
  ext i : 1; simp [Port.sub_mk]

variable (G : NFlag n (Sb (copies K X)))

theorem inflate_array_mk (P : A) (e : IsoA (X ⊗ₒ P) Y) :
    G.inflate ((Port.mk P e).array K) =
      (G.array (tRight P)).along (bipro.iso (fun _ => e)) := by
  rw [Port.array_mk, inflate_mk, ← along_seq]; rfl

theorem inflate_head (p : Port X Y) (o : LinearOrder K) (i) :
    (G.inflate (p.array K)).head o i = (G.head o i).inflate p := by
  cases p
  rw [inflate_array_mk, inflate_mk, head_along_iso, head_array _ (tRight_exact _)]

theorem inflate_head_group (p : Port X Y) (e : K ≃ I × J) (o : LinearOrder I) (i) :
    ((G.inflate (p.array K)).group e).head o i =
      ((G.group e).head o i).inflate (p.array J) := by
  cases p
  rw [inflate_array_mk, inflate_array_mk, group_along, head_along_iso,
    head_group_array _ _ (tRight_exact _)]

theorem Loss.inflate {F G : NFlag n (Sb X)}
    {f : Mor X X} {k} (h : Loss f F G k) (p : Port X Y) :
    Loss (p.insert f) (F.inflate p) (G.inflate p) k := by
  intro i
  rw [Mor.sends_iff_push, ge_inflate, ge_inflate, ← p.sub_push]
  exact p.sub_mono (Mor.sends_iff_push.mp (h i))

theorem MatLoss.inflate [QLinear A] {G : NFlag n (Sb (copies K X))}
    {M : Matrix K K ℚ} {k} (h : G.MatLoss M k) (p : Port X Y) :
    (G.inflate (p.array K)).MatLoss M k := by
  unfold MatLoss
  have e : (p.array K).insert (scalar X M) = scalar Y M := by
    rw [Port.insert_array]
    apply bipro.ext
    intro j i; simp [map_rat_smul]
  rw [← e]
  exact Loss.inflate h _

end

theorem inflate_switch [Measured A] [TensorMeasured A] (G : NFlag n (Sb (copies K X)))
    (p : Port X Y) (hy : 0 < len A Y) :
    (G.inflate (p.array K)).switchRms = G.switchRms := by
  cases p with | mk P e =>
  rw [← (len A).iso e, len_tObj] at hy
  rw [inflate_array_mk, switchRms_along]
  exact switchRms_array _ (tRight_scales _) (pos_of_mul_pos_right hy ((len A).nonneg _))

end OAI.NumberTheory.Langlands.NFlag

